import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s26852 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369916461096) (lf 891813888537444408) (lf 57349)) (node (lf 22542605918217) (lf 864785696924631068) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929188018558074372242) (lf 1004423673115541524) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1056831) (lf 936856484028383244) (lf 1056831) (lf 1056831))) (node (node (lf 11275411588) (lf 1135020368882270286) (lf 990907380701823058) (lf 11275411588)) (node (lf 133602945163411) (lf 8043708250025619996712) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956382669815962) (lf 134153237889080) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 114359141892116) (lf 3391773) (lf 3391773))) (node (node (lf 5704458261) (lf 837765192095219728) (lf 5704458261) (lf 5704458261)) (node (lf 138001260109995) (lf 1135039059036438640) (lf 138001260109995) (lf 138001260109995)) (node (lf 2007269) (lf 16376332383) (lf 2007269) (lf 2007269)) (node (lf 3457359) (lf 909834881834975268) (lf 3457359) (lf 3457359))) (node (node (lf 990878240020267148) (lf 116559775957016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 113257751511118) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 972878683709046792) (lf 7718199347) (lf 7718199347)) (node (lf 89620666875920) (lf 97860561813552) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 1204363) (lf 119859855065178) (lf 990893080339775544) (lf 1204363)) (node (lf 102816082665643) (lf 819740902141902876) (lf 102816082665643) (lf 102816082665643)) (node (lf 117112149942421) (lf 14967046180) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023615) (lf 134149814714380) (lf 2023615) (lf 2023615))) (node (node (lf 15944059559941) (lf 131954482544752) (lf 15944059559941) (lf 15944059559941)) (node (lf 4093943829) (lf 9298239969427482083368) (lf 4093943829) (lf 4093943829)) (node (lf 139103053766869) (lf 122610043617348) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326245) (lf 990906277163663380) (lf 3326245) (lf 3326245))) (node (node (lf 3691175955) (lf 1080966172666970128) (lf 3691175955) (lf 3691175955)) (node (lf 8389107741) (lf 864786794020339758) (lf 8389107741) (lf 8389107741)) (node (lf 16108011748) (lf 936825697433911304) (lf 16108011748) (lf 16108011748)) (node (lf 3277149) (lf 13959528484) (lf 3277149) (lf 3277149))) (node (node (lf 1269911) (lf 837769590141796376) (lf 1269911) (lf 1269911)) (node (lf 13624713357) (lf 138546787582048) (lf 13624713357) (lf 13624713357)) (node (lf 134706416615636) (lf 8117477194329896861704) (lf 134706416615636) (lf 134706416615636)) (node (lf 13087014928) (lf 945863679390810160) (lf 13087014928) (lf 13087014928)))) (node (node (node (lf 9463472261) (lf 927848737836482614) (lf 14496399420) (lf 9463472261)) (node (lf 26941189349415) (lf 8855419025868775440412) (lf 26941189349415) (lf 26941189349415)) (node (lf 9003002017000365523092) (lf 134153237741606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249050817) (lf 765693303735009300) (lf 17249050817) (lf 17249050817))) (node (node (lf 13892706443) (lf 138546786795536) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 864793394579767354) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585337444088922204) (lf 134155385487430) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3522871) (lf 114360618139684) (lf 3522871) (lf 3522871))) (node (node (lf 3959660571) (lf 1135026961187029008) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231119008) (lf 9298239972726016966702) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68727060930667) (lf 747672307484622856) (lf 68727060930667) (lf 68727060930667)) (node (lf 3285391) (lf 801731997163995174) (lf 3285391) (lf 3285391))) (node (node (lf 4362346521) (lf 113256140750872) (lf 4362346521) (lf 4362346521)) (node (lf 114912858300615) (lf 134153237495816) (lf 114912858300615) (lf 114912858300615)) (node (lf 1693423836756623416) (lf 7231790286609372577804) (lf 1693423836756623416) (lf 1693423836756623416)) (node (lf 117658683621400) (lf 120960775323696) (lf 117658683621400) (lf 117658683621400)))) (node (node (node (lf 11208417415) (lf 1135009371618508858) (lf 972888583474593862) (lf 11208417415)) (node (lf 62125695688745) (lf 94569275260968) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777878) (lf 105015306321970) (lf 1777878) (lf 1777878)) (node (lf 3244301) (lf 7231925398996240449556) (lf 3244301) (lf 3244301))) (node (node (lf 5570453523) (lf 1080956277062172688) (lf 5570453523) (lf 5570453523)) (node (lf 8120639529) (lf 981901278542774356) (lf 8120639529) (lf 8120639529)) (node (lf 1876131) (lf 122610312151132) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 118759201587236) (lf 3293509) (lf 3293509))) (node (node (lf 51131384569877) (lf 1080949679992307736) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026937276495052932) (lf 102262635233338) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943823) (lf 8117315064743311228936) (lf 16040943823) (lf 16040943823)) (node (lf 3391869) (lf 945849385739485226) (lf 3391869) (lf 3391869))) (node (node (lf 88859811084653856798556166) (lf 131949449314328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033618231379) (lf 81370236092436) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846119099) (lf 1098971776962347020) (lf 16846119099) (lf 16846119099)) (node (lf 927848736091652124) (lf 118761215901746) (lf 927848736091652124) (lf 927848736091652124))))) (node (node (node (node (lf 155659) (lf 95669055676462) (lf 1098989372101443640) (lf 155659)) (node (lf 31339370061861) (lf 981879287236476956) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132995625029) (lf 105014500835364) (lf 51132995625029) (lf 51132995625029)) (node (lf 909407) (lf 972886380558991372) (lf 909407) (lf 909407))) (node (node (lf 2885804043) (lf 1080980471888609364) (lf 134155184242780) (lf 2885804043)) (node (lf 1089971177395601554) (lf 9298113868637915480104) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555816989) (lf 122609640030268) (lf 53332555816989) (lf 53332555816989)) (node (lf 3522845) (lf 81371108704276) (lf 3522845) (lf 3522845))) (node (node (lf 117108525670533) (lf 981880382318559248) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126004372998078618) (lf 819750796135940142) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6912794663) (lf 134155183317084) (lf 6912794663) (lf 6912794663)) (node (lf 3227987) (lf 107759387836452) (lf 3227987) (lf 3227987))) (node (node (lf 778273) (lf 131952938975256) (lf 778273) (lf 778273)) (node (lf 12175328513094792527882) (lf 1135023662652194900) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662515) (lf 990866690986704904) (lf 16443662515) (lf 16443662515)) (node (lf 11544059920) (lf 97863783039024) (lf 11544059920) (lf 11544059920)))) (node (node (node (lf 1597587) (lf 11544060024) (lf 114362363183164) (lf 1597587)) (node (lf 102816082649227) (lf 8043645193033766928412) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510599237781) (lf 16376127524) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105473) (lf 81367887282196) (lf 2105473) (lf 2105473))) (node (node (lf 1206980094371930116) (lf 92361661284368) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 30239992635415) (lf 954858790057574446) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766813) (lf 134153573490756) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162411) (lf 990910675210174484) (lf 3162411) (lf 3162411))) (node (node (lf 12282159239) (lf 105559559241744) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 7896161322331974303790) (lf 516143) (lf 516143)) (node (lf 16108011688) (lf 630578721870413832) (lf 16108011688) (lf 16108011688)) (node (lf 3440993) (lf 134154512121892) (lf 3440993) (lf 3440993))) (node (node (lf 1237135) (lf 1080963973643681816) (lf 1237135) (lf 1237135)) (node (lf 14832771213) (lf 828737104602660872) (lf 14832771213) (lf 14832771213)) (node (lf 8121147507) (lf 114358336978952) (lf 8121147507) (lf 8121147507)) (node (lf 13087211536) (lf 134153572483120) (lf 13087211536) (lf 13087211536)))) (node (node (node (lf 13221601413) (lf 1080971125167358006) (lf 8117477227315245695044) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 85769960816668) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104422856248573974) (lf 114360618573866) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3187075) (lf 1098971777499217940) (lf 3187075) (lf 3187075))) (node (node (lf 927837190347636870) (lf 819740897712504848) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3825655849) (lf 1135009372222488634) (lf 3825655849) (lf 3825655849)) (node (lf 1585337444088922144) (lf 122610043666506) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3522875) (lf 101158828245028) (lf 3522875) (lf 3522875))) (node (node (lf 10537361555) (lf 131949449314320) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 864791192066850870) (lf 565315) (lf 565315)) (node (lf 1639371844329750628) (lf 891787497707962376) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3482023) (lf 972878685722312742) (lf 3482023) (lf 3482023))) (node (node (lf 6510092321) (lf 116554675683352) (lf 6510092321) (lf 6510092321)) (node (lf 131405666967695) (lf 801717705861644300) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056315) (lf 1098959682334261260) (lf 2056315) (lf 2056315)) (node (lf 131952334995480) (lf 16375447600) (lf 131952334995480) (lf 131952334995480)))) (node (node (node (lf 1122313) (lf 963877535526600768) (lf 134154378854470) (lf 1122313)) (node (lf 35737416572945) (lf 783718700582027304) (lf 35737416572945) (lf 35737416572945)) (node (lf 51133398212635) (lf 114361155444786) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375377) (lf 828743699323617300) (lf 3375377) (lf 3375377))) (node (node (lf 14161191059) (lf 100067101294608) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023577) (lf 1135023665873649748) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 122610043732050) (lf 1892515) (lf 1892515)) (node (lf 3227975) (lf 882806686598234148) (lf 3227975) (lf 3227975))) (node (node (lf 85837127663781805736280084) (lf 783718697226534936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5302181895) (lf 963875881427320896) (lf 5302181895) (lf 5302181895)) (node (lf 16040714415) (lf 828737101985349640) (lf 16040714415) (lf 16040714415)) (node (lf 3539325) (lf 7453313361573549899818) (lf 3539325) (lf 3539325))) (node (node (lf 127005338443943) (lf 6420223628153316507676) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438002440724053245970) (lf 1004400583371014164) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 14020102025499227553884) (lf 990868890009862156) (lf 14020102025499227553884) (lf 14020102025499227553884)) (node (lf 1080971123422527516) (lf 1098999267303587890) (lf 1080971123422527516) (lf 1080971123422527516))))) (node (node (node (node (lf 1138821) (lf 107214867365946) (lf 134154378739768) (lf 1138821)) (node (lf 12416524455) (lf 1135001674567352348) (lf 12416524455) (lf 12416524455)) (node (lf 1531274456545771540) (lf 12818284580) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2105583) (lf 118761215590412) (lf 2105583) (lf 2105583))) (node (node (lf 10403029131) (lf 119859854442586) (lf 1098999269451071570) (lf 10403029131)) (node (lf 3825623077) (lf 981877084186689576) (lf 3825623077) (lf 3825623077)) (node (lf 68725987057749) (lf 7248535612) (lf 68725987057749) (lf 68725987057749)) (node (lf 3473695) (lf 882786898073387028) (lf 3473695) (lf 3473695))) (node (node (lf 116558232961156) (lf 1135002771930857488) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738222026781) (lf 7084387489496965791790) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892519) (lf 5460866824533992112136) (lf 1892519) (lf 1892519)) (node (lf 3359063) (lf 134153706717220) (lf 3359063) (lf 3359063))) (node (node (lf 188431) (lf 837765192095219736) (lf 188431) (lf 188431)) (node (lf 13893197963) (lf 1080981566367072342) (lf 13893197963) (lf 13893197963)) (node (lf 16846315699) (lf 7748515291257270468616) (lf 16846315699) (lf 16846315699)) (node (lf 102265520603152) (lf 114361557778480) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 2483101701) (lf 878301994572759086) (lf 118760543928380) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 9298023790048298139676) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134705007206597) (lf 860288695038050342) (lf 134705007206597) (lf 134705007206597)) (node (lf 8658067521) (lf 118757188206612) (lf 8658067521) (lf 8658067521))) (node (node (lf 11611119757) (lf 102258473893904) (lf 11611119757) (lf 11611119757)) (node (lf 101717107957927) (lf 95669055324206) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135028616763703452) (lf 945864779774967878) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3359023) (lf 134150351585300) (lf 3359023) (lf 3359023))) (node (node (lf 84626873552489231146975240) (lf 113256140750864) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564847) (lf 9298113871936450363438) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 666607514862911496) (lf 7315742763) (lf 7315742763)) (node (lf 3539297) (lf 120953527566372) (lf 3539297) (lf 3539297))) (node (node (lf 1826959) (lf 102261024309272) (lf 1826959) (lf 1826959)) (node (lf 120960239353996) (lf 945830694914506760) (lf 120960239353996) (lf 120960239353996)) (node (lf 7986667575) (lf 118756383490056) (lf 7986667575) (lf 7986667575)) (node (lf 13087637528) (lf 118760812396592) (lf 13087637528) (lf 13087637528)))) (node (node (node (lf 4764803079) (lf 878307492936286266) (lf 114362363510852) (lf 4764803079)) (node (lf 131403384971431) (lf 783720904437121064) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571270) (lf 107758515421232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293443) (lf 882786895388868628) (lf 3293443) (lf 3293443))) (node (node (lf 26940249612301) (lf 85768349646864) (lf 26940249612301) (lf 26940249612301)) (node (lf 66524816023607) (lf 981890283426496576) (lf 66524816023607) (lf 66524816023607)) (node (lf 827427) (lf 122609103372362) (lf 827427) (lf 827427)) (node (lf 3440961) (lf 13959036964) (lf 3440961) (lf 3440961))) (node (node (lf 14698111123) (lf 94568469200920) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 1080963973644025910) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 74774038741000) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 7453367402570055188518) (lf 3375481) (lf 3375481))) (node (node (lf 319523) (lf 1080981565829988376) (lf 319523) (lf 319523)) (node (lf 8781650092566125297862) (lf 945832893937762316) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980599027) (lf 118756651335692) (lf 16980599027) (lf 16980599027)) (node (lf 878294296783290396) (lf 118759201669170) (lf 878294296783290396) (lf 878294296783290396)))) (node (node (node (lf 2751602697) (lf 107215269593152) (lf 134154915725382) (lf 2751602697)) (node (lf 11215908654132681310224) (lf 7084369471799921393704) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 104576584825608357357961242) (lf 1004423675128807474) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522833) (lf 936849887495389204) (lf 3522833) (lf 3522833))) (node (node (lf 14161240211) (lf 116559775957008) (lf 14161240211) (lf 14161240211)) (node (lf 12886417590) (lf 119858310938714) (lf 12886417590) (lf 12886417590)) (node (lf 1990851) (lf 122609640243282) (lf 1990851) (lf 1990851)) (node (lf 3457353) (lf 118759604289572) (lf 3457353) (lf 3457353))) (node (node (lf 121506572230805) (lf 963862685005709336) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035945575865442498) (lf 105561170116672) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1657395039200723052) (lf 118756382998536) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3473791) (lf 8117477213021594533930) (lf 3473791) (lf 3473791))) (node (node (lf 6715398561535624495238) (lf 8043537106642709839900) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605092925651) (lf 122605479100436) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153060609606975708) (lf 828739301277106188) (lf 1153060609606975708) (lf 1153060609606975708)) (node (lf 94569275613224) (lf 7453367412465659838520) (lf 94569275613224) (lf 94569275613224))))) (node (node (node (node (lf 1138823) (lf 113262785298510) (lf 1098993770148020280) (lf 1138823)) (node (lf 1400875) (lf 8855220867485170778140) (lf 1400875) (lf 1400875)) (node (lf 134704738771155) (lf 108858027065380) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056431) (lf 1098993767195230220) (lf 2056431) (lf 2056431))) (node (node (lf 13624270987) (lf 131954482479200) (lf 16376332396) (lf 13624270987)) (node (lf 3422855189) (lf 1080956277062631464) (lf 3422855189) (lf 3422855189)) (node (lf 12839492374438441861204) (lf 909834883244310596) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3195173) (lf 972888580119150612) (lf 3195173) (lf 3195173))) (node (node (lf 1677910035) (lf 1080963973643681808) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860061) (lf 7822284274044454305838) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 630578717843881992) (lf 16577781927) (lf 16577781927)) (node (lf 3359067) (lf 111057922768932) (lf 3359067) (lf 3359067))) (node (node (lf 1319063) (lf 95663954444312) (lf 1319063) (lf 1319063)) (node (lf 14027415749) (lf 9298239996915272777818) (lf 14027415749) (lf 14027415749)) (node (lf 139104664461525) (lf 1098986070345285640) (lf 139104664461525) (lf 139104664461525)) (node (lf 116561319460880) (lf 14496006192) (lf 116561319460880) (lf 116561319460880)))) (node (node (node (lf 4630618117) (lf 1080971124630487086) (lf 120960238452796) (lf 4630618117)) (node (lf 11611226252) (lf 8855392004271011168284) (lf 11611226252) (lf 11611226252)) (node (lf 9003002018649834406084) (lf 118758396649510) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8657969249) (lf 6789149498030877360148) (lf 8657969249) (lf 8657969249))) (node (node (lf 5301739535) (lf 119852807421968) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 100067101638710) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 990900776048754758) (lf 778319) (lf 778319)) (node (lf 3244337) (lf 114360349671460) (lf 3244337) (lf 3244337))) (node (node (lf 10330428900450345598984) (lf 1135023662652096528) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 96718788228421268288176160) (lf 1080959575597514798) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16846250187) (lf 936830095480487944) (lf 16846250187) (lf 16846250187)) (node (lf 3244397) (lf 91263492030502) (lf 3244397) (lf 3244397))) (node (node (lf 2214830097) (lf 105559559241752) (lf 2214830097) (lf 2214830097)) (node (lf 61028197556295) (lf 990866691188293640) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781943) (lf 666609713080860684) (lf 16577781943) (lf 16577781943)) (node (lf 107214866432024) (lf 120960238452784) (lf 107214866432024) (lf 107214866432024)))) (node (node (node (lf 11208302727) (lf 981891933633462330) (lf 118760410021956) (lf 11208302727)) (node (lf 1071961176664227982) (lf 954857690277511208) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 122610311200816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 990873288056373268) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 94569274605584) (lf 1543675923) (lf 1543675923)) (node (lf 4362543145) (lf 1135012670757371968) (lf 4362543145) (lf 4362543145)) (node (lf 1892581) (lf 122609641062482) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 7248150564) (lf 3547567) (lf 3547567))) (node (node (lf 8043618171440365453450) (lf 954848888546885656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 8855301948771138011194) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 7231871349203642138632) (lf 16175194347) (lf 16175194347)) (node (lf 3506553) (lf 114360350244902) (lf 3506553) (lf 3506553))) (node (node (lf 1466531) (lf 1135026961187029016) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 1004423672578670604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315739) (lf 936839991353720844) (lf 16846315739) (lf 16846315739)) (node (lf 837759151358033948) (lf 882803390747803698) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 9195012228) (lf 963883583041880142) (lf 118760812675146) (lf 9195012228)) (node (lf 1466419) (lf 864783493874843688) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 909828286174543928) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490073) (lf 1098979474080727060) (lf 3490073) (lf 3490073))) (node (node (lf 1946329107) (lf 131952938975248) (lf 1946329107) (lf 1946329107)) (node (lf 94902964506261946789871642) (lf 131952938975328) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876069) (lf 122610312216668) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 13959135268) (lf 3293515) (lf 3293515))) (node (node (lf 720662262378037388) (lf 100067101294616) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489704943750) (lf 1135012667536113728) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140753663541456) (lf 828737102253850632) (lf 140753663541456) (lf 140753663541456)) (node (lf 2349006864) (lf 114360618680362) (lf 2349006864) (lf 2349006864))) (node (node (lf 8486322024707295297670) (lf 9297915703657241051164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 114359142178836) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754468896988) (lf 972878683977482252) (lf 140754468896988) (lf 140754468896988)) (node (lf 878307491728326696) (lf 1098986073566511160) (lf 878307491728326696) (lf 878307491728326696)))))) (node (node (node (node (node (lf 90117) (lf 92367030345768) (lf 1098987173078155320) (lf 90117)) (node (lf 31339370061863) (lf 927836091707932700) (lf 31339370061863) (lf 31339370061863)) (node (lf 8929206032956583854226) (lf 81371108990996) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1007735) (lf 972885281047347212) (lf 1007735) (lf 1007735))) (node (node (lf 1138699) (lf 963886881576763476) (lf 120960776274012) (lf 1138699)) (node (lf 133603213598867) (lf 954855486422417448) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810525) (lf 107758515421244) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 945837291111677972) (lf 3440925) (lf 3440925))) (node (node (lf 46731190509573) (lf 864786790262095888) (lf 46731190509573) (lf 46731190509573)) (node (lf 138001260044443) (lf 138550008840312) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876165) (lf 16376389848) (lf 1876165) (lf 1876165)) (node (lf 3490127) (lf 945863679390810148) (lf 3490127) (lf 3490127))) (node (node (lf 990879889489035404) (lf 117659287601176) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 50033081278475) (lf 1135020364117311566) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577896691) (lf 828737105475076104) (lf 16577896691) (lf 16577896691)) (node (lf 107212852920336) (lf 882803388063301680) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 1335435) (lf 11544060000) (lf 1098999267706241080) (lf 1335435)) (node (lf 96218878664843) (lf 7084387479601361141788) (lf 96218878664843) (lf 96218878664843)) (node (lf 134704470319253) (lf 120952655151140) (lf 134704470319253) (lf 134704470319253)) (node (lf 1958111) (lf 747678904554389524) (lf 1958111) (lf 1958111))) (node (node (lf 1206973497100812292) (lf 1135039060579942512) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1499191) (lf 1134999473396580392) (lf 1499191) (lf 1499191)) (node (lf 121510733455517) (lf 990899676537126980) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162407) (lf 134154378444820) (lf 3162407) (lf 3162407))) (node (node (lf 5838921751) (lf 102262634922000) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 9298023799943902789678) (lf 532543) (lf 532543)) (node (lf 131956832239784) (lf 7748263089678137262088) (lf 131956832239784) (lf 131956832239784)) (node (lf 3318163) (lf 16376266788) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 864791188308672536) (lf 1269903) (lf 1269903)) (node (lf 14832722061) (lf 666607518017028104) (lf 14832722061) (lf 14832722061)) (node (lf 1135041812513980628) (lf 1098989368880218120) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 131952334995472) (lf 118760409694256) (lf 131952334995472) (lf 131952334995472)))) (node (node (node (lf 10000343173) (lf 954870335600754742) (lf 16376332348) (lf 10000343173)) (node (lf 26941189349391) (lf 981870488727535644) (lf 26941189349391) (lf 26941189349391)) (node (lf 9003002018649834291348) (lf 134151559438374) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248952513) (lf 6789167512429386874900) (lf 17248952513) (lf 17248952513))) (node (node (lf 11745222791) (lf 756690501989793808) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 102266124894266) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348640) (lf 114362766057546) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3359035) (lf 118758664650788) (lf 3359035) (lf 3359035))) (node (node (lf 6107144219) (lf 131948912312336) (lf 6107144219) (lf 6107144219)) (node (lf 140750441922720) (lf 1135002771931463726) (lf 140750441922720) (lf 140750441922720)) (node (lf 68727060930661) (lf 74770012209160) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408241) (lf 1098976176753754150) (lf 3408241) (lf 3408241))) (node (node (lf 6509830169) (lf 113257751363608) (lf 6509830169) (lf 6509830169)) (node (lf 131405666967755) (lf 134149546172424) (lf 131405666967755) (lf 131405666967755)) (node (lf 206716307161144) (lf 936830095748923404) (lf 206716307161144) (lf 206716307161144)) (node (lf 117660831105048) (lf 14496399408) (lf 117660831105048) (lf 117660831105048)))) (node (node (node (lf 13355901063) (lf 1135014320964337722) (lf 118761216065606) (lf 13355901063)) (node (lf 35737416622097) (lf 1135001675372658728) (lf 35737416622097) (lf 35737416622097)) (node (lf 1777876) (lf 122607492366386) (lf 1777876) (lf 1777876)) (node (lf 3260685) (lf 936846588960456724) (lf 3260685) (lf 3260685))) (node (node (lf 10134659219) (lf 92367030124560) (lf 10134659219) (lf 10134659219)) (node (lf 8120639513) (lf 116559776055380) (lf 8120639513) (lf 8120639513)) (node (lf 1925351) (lf 13959528543) (lf 1925351) (lf 1925351)) (node (lf 3342661) (lf 97863783039012) (lf 3342661) (lf 3342661))) (node (node (lf 51131384569869) (lf 85769960259608) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 927847084408291392) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 747672312182259720) (lf 16040943791) (lf 16040943791)) (node (lf 3416479) (lf 990885382684278826) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120682653817520134) (lf 1135039055815114776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 63228026183699) (lf 747678908379611156) (lf 63228026183699) (lf 63228026183699)) (node (lf 9298289549712696230074) (lf 828739301008605196) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 963877533110681628) (lf 134154378690610) (lf 963877533110681628) (lf 963877533110681628))))) (node (node (node (node (lf 548875) (lf 100067102187574) (lf 118761215950904) (lf 548875)) (node (lf 26940786647049) (lf 94568469757980) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995624981) (lf 105015306240036) (lf 51132995624981) (lf 51132995624981)) (node (lf 115457138689183988937637950) (lf 891789699281633292) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5033385995) (lf 981902379597906006) (lf 16376266860) (lf 5033385995)) (node (lf 1089973376418857106) (lf 8043744278822639026216) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718605909) (lf 14497079356) (lf 68725718605909) (lf 68725718605909)) (node (lf 3359007) (lf 134150351192084) (lf 3359007) (lf 3359007))) (node (node (lf 85771907383428) (lf 95663954444304) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126004372998013082) (lf 8855256906177794457646) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1958119) (lf 134155385667676) (lf 1958119) (lf 1958119)) (node (lf 3277139) (lf 134153572483108) (lf 3277139) (lf 3277139))) (node (node (lf 221207) (lf 11543707672) (lf 221207) (lf 221207)) (node (lf 12175328519691862294538) (lf 981902372954128470) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 134149545885704) (lf 16577880275) (lf 16577880275)) (node (lf 13087637520) (lf 134152364376112) (lf 13087637520) (lf 13087637520)))) (node (node (node (lf 7158066364012550996100) (lf 13087637624) (lf 118760409694268) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 864776896805077020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134704738771141) (lf 16375341092) (lf 134704738771141) (lf 134704738771141)) (node (lf 8658067577) (lf 882786895388770324) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537246859) (lf 11542921232) (lf 10537246859) (lf 10537246859)) (node (lf 93694038668630720082395158) (lf 981880387821846574) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980353237) (lf 134153572704324) (lf 16980353237) (lf 16980353237)) (node (lf 3195179) (lf 118757188796436) (lf 3195179) (lf 3195179))) (node (node (lf 14429642887) (lf 1080969471201902608) (lf 14429642887) (lf 14429642887)) (node (lf 1581247) (lf 954858784957300782) (lf 1581247) (lf 1581247)) (node (lf 16107995304) (lf 1098955284019249160) (lf 16107995304) (lf 16107995304)) (node (lf 3473761) (lf 120960775323684) (lf 3473761) (lf 3473761))) (node (node (lf 1564823) (lf 100063611633688) (lf 1564823) (lf 1564823)) (node (lf 14832672909) (lf 882780300131205128) (lf 14832672909) (lf 14832672909)) (node (lf 8121147495) (lf 134154378346504) (lf 8121147495) (lf 8121147495)) (node (lf 138551552344080) (lf 114362497417264) (lf 138551552344080) (lf 138551552344080)))) (node (node (node (lf 13221666949) (lf 107214598504502) (lf 909834884116725828) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 1134992876326617116) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311441748167) (lf 122610043404330) (lf 119311441748167) (lf 119311441748167)) (node (lf 3219847) (lf 801722100888240148) (lf 3219847) (lf 3219847))) (node (node (lf 26939175854093) (lf 864776894657298448) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655833) (lf 927847087897952320) (lf 3825655833) (lf 3825655833)) (node (lf 843877) (lf 990902975072010314) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 4026925092) (lf 3350935) (lf 3350935))) (node (node (lf 12550643867) (lf 1135039055815114768) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 927841585239539766) (lf 581699) (lf 581699)) (node (lf 1639378441600868458) (lf 114358336389128) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3506545) (lf 8117396146029278461990) (lf 3506545) (lf 3506545))) (node (node (lf 12953329821) (lf 1080980466318344216) (lf 12953329821) (lf 12953329821)) (node (lf 131405532717255) (lf 882782499154460684) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389615707) (lf 76969035464716) (lf 8389615707) (lf 8389615707)) (node (lf 131954482479128) (lf 936849889508655154) (lf 131954482479128) (lf 131954482479128)))) (node (node (node (lf 13745036271623) (lf 981891934036115520) (lf 972892981521170502) (lf 13745036271623)) (node (lf 62126769446953) (lf 8855220874082240544808) (lf 62126769446953) (lf 62126769446953)) (node (lf 50033349713947) (lf 118760075051058) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440913) (lf 7231952420594004721684) (lf 3440913) (lf 3440913))) (node (node (lf 12013723795) (lf 102266124582928) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 117659287683158) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 990907373118521426) (lf 1990891) (lf 1990891)) (node (lf 3260743) (lf 891813885987192868) (lf 3260743) (lf 3260743))) (node (node (lf 85837127663781805736280076) (lf 819747494782369816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 981890278326222912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8855513644349823500462) (lf 74770817613832) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359103) (lf 134151827587114) (lf 3359103) (lf 3359103))) (node (node (lf 100616656707719) (lf 7084306414808068325404) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438020455122562727954) (lf 860288693830090772) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 14020102025499227422780) (lf 76973062094860) (lf 14020102025499227422780) (lf 14020102025499227422780)) (node (lf 107212853674012) (lf 134152364851250) (lf 107212853674012) (lf 107212853674012))))) (node (node (node (node (lf 1204357) (lf 105564660326464) (lf 972892980581646392) (lf 1204357)) (node (lf 11342766217) (lf 6715398554930970476572) (lf 11342766217) (lf 11342766217)) (node (lf 1531274456545656852) (lf 14965768228) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 2105567) (lf 990906276626792460) (lf 2105567) (lf 2105567))) (node (node (lf 11476770955) (lf 1080983768276009050) (lf 134154512334930) (lf 11476770955)) (node (lf 3825623061) (lf 8855419032465845207080) (lf 3825623061) (lf 3825623061)) (node (lf 53332555767837) (lf 16376127548) (lf 53332555767837) (lf 53332555767837)) (node (lf 3490079) (lf 1098986071150592020) (lf 3490079) (lf 3490079))) (node (node (lf 954848892909928580) (lf 864791188308672528) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723839311931) (lf 837765194645454894) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 630578717038575624) (lf 16040911047) (lf 16040911047)) (node (lf 3424599) (lf 114362765885476) (lf 3424599) (lf 3424599))) (node (node (lf 778255) (lf 864786790262095896) (lf 778255) (lf 778255)) (node (lf 15772377291) (lf 1080983764853325914) (lf 15772377291) (lf 15772377291)) (node (lf 16309182643) (lf 972885280778911752) (lf 16309182643) (lf 16309182643)) (node (lf 107214866432016) (lf 118759604289584) (lf 107214866432016) (lf 107214866432016)))) (node (node (node (lf 4630585349) (lf 878307492130979886) (lf 118760812396604) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 927827291588378652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330671253) (lf 882796792805621798) (lf 121510330671253) (lf 121510330671253)) (node (lf 8658034801) (lf 990873288056274964) (lf 8658034801) (lf 8658034801))) (node (node (lf 774704907278172292) (lf 105557411430416) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669491) (lf 1135002775152721966) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 118760544919622) (lf 794719) (lf 794719)) (node (lf 3506479) (lf 91262686642212) (lf 3506479) (lf 3506479))) (node (node (lf 10330320810210796666888) (lf 981901273039798288) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581121) (lf 8855401021365870575662) (lf 1581121) (lf 1581121)) (node (lf 7181262891) (lf 6789068426640514777096) (lf 7181262891) (lf 7181262891)) (node (lf 3162467) (lf 134155183292452) (lf 3162467) (lf 3162467))) (node (node (lf 8191210140627507527822) (lf 927847081589604376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120959836651660) (lf 118760074706952) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577880279) (lf 134154915217416) (lf 16577880279) (lf 16577880279)) (node (lf 107214061027352) (lf 990902974870536240) (lf 107214061027352) (lf 107214061027352)))) (node (node (node (lf 4765048839) (lf 927848738104918074) (lf 134154378838084) (lf 4765048839)) (node (lf 855780147877691534) (lf 819749701456150568) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191327264458147414166) (lf 111057050353712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3318163) (lf 114359141793812) (lf 3318163) (lf 3318163))) (node (node (lf 10035172900632860393480) (lf 1080949679992307728) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772715033) (lf 105564659777600) (lf 31339772715033) (lf 31339772715033)) (node (lf 876647) (lf 134153975357514) (lf 876647) (lf 876647)) (node (lf 3473729) (lf 115454224236580) (lf 3473729) (lf 3473729))) (node (node (lf 12550627467) (lf 783712100156669976) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 100063611977782) (lf 1630403) (lf 1630403)) (node (lf 7584211023) (lf 134149545689096) (lf 7584211023) (lf 7584211023)) (node (lf 3424633) (lf 1098986072358551590) (lf 3424633) (lf 3424633))) (node (node (lf 352291) (lf 117655797940248) (lf 352291) (lf 352291)) (node (lf 8191291231262545068174) (lf 118756651819020) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980599019) (lf 990868890009763852) (lf 16980599019) (lf 16980599019)) (node (lf 94568940011548) (lf 134152364458034) (lf 94568940011548) (lf 94568940011548)))) (node (node (node (lf 2751668233) (lf 1135012670153392192) (lf 118761216098378) (lf 2751668233)) (node (lf 11216124835161333678120) (lf 819747499211669544) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 121510733439179) (lf 134155385323570) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375385) (lf 972878684514353172) (lf 3375385) (lf 3375385))) (node (node (lf 14161436819) (lf 117659287601168) (lf 14161436819) (lf 14161436819)) (node (lf 12416630952) (lf 1080983768879988826) (lf 12416630952) (lf 12416630952)) (node (lf 1990819) (lf 134154513014866) (lf 1990819) (lf 1990819)) (node (lf 3162443) (lf 134152767078436) (lf 3162443) (lf 3162443))) (node (node (lf 88521223348365) (lf 1080956277062172696) (lf 88521223348365) (lf 88521223348365)) (node (lf 963883583311200390) (lf 1135012667535917120) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1657395039200722992) (lf 134149545787400) (lf 1657395039200722992) (lf 1657395039200722992)) (node (lf 3506559) (lf 1098989371161919530) (lf 3506559) (lf 3506559))) (node (node (lf 8486322024707362447522) (lf 756690505747988508) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 118211795902611) (lf 882786897200971796) (lf 118211795902611) (lf 118211795902611)) (node (lf 140754468946164) (lf 7231952416195958210572) (lf 140754468946164) (lf 140754468946164)) (node (lf 107213927809064) (lf 936856486981173304) (lf 107213927809064) (lf 107213927809064))))) (node (node (node (node (lf 1204359) (lf 116561320181844) (lf 990910677626093624) (lf 1204359)) (node (lf 10994736881380318601250) (lf 783712105122873372) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311307530389) (lf 111057050353700) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056415) (lf 990910674673303564) (lf 2056415) (lf 2056415))) (node (node (lf 13624500363) (lf 13087211616) (lf 134155183423580) (lf 13624500363)) (node (lf 4094107685) (lf 92367030583336) (lf 4094107685) (lf 4094107685)) (node (lf 12839366271999406669852) (lf 114362363404356) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3227941) (lf 8117477200926966628372) (lf 3227941) (lf 3227941))) (node (node (lf 1677910023) (lf 100063611633680) (lf 1677910023) (lf 1677910023)) (node (lf 4362575901) (lf 7896071250339426730030) (lf 4362575901) (lf 4362575901)) (node (lf 15503777959) (lf 6789032397843495747592) (lf 15503777959) (lf 15503777959)) (node (lf 3391835) (lf 134153975185444) (lf 3391835) (lf 3391835))) (node (node (lf 1319055) (lf 1080959575597105176) (lf 1319055) (lf 1319055)) (node (lf 14832771275) (lf 1135026961187274842) (lf 14832771275) (lf 14832771275)) (node (lf 1135041812513980628) (lf 1098987169856929800) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 117660831105040) (lf 120952453562416) (lf 117660831105040) (lf 117660831105040)))) (node (node (node (lf 2483200005) (lf 107214061633582) (lf 16376266812) (lf 2483200005)) (node (lf 11611226252) (lf 954848890963263516) (lf 11611226252) (lf 11611226252)) (node (lf 8117540287063797563540) (lf 122610043371558) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8657969217) (lf 747678906030800916) (lf 8657969217) (lf 8657969217))) (node (node (lf 3154239499) (lf 6442647568) (lf 3154239499) (lf 3154239499)) (node (lf 7010591510958326464662) (lf 1080963977670688822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 1004423676470984774) (lf 1827035) (lf 1827035)) (node (lf 3326257) (lf 118758396182564) (lf 3326257) (lf 3326257))) (node (node (lf 10330428900450345582600) (lf 1080981565829988368) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 96718788228421268019740704) (lf 95665565466670) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846250155) (lf 972858892499451912) (lf 16846250155) (lf 16846250155)) (node (lf 3260781) (lf 882796790993518630) (lf 3260781) (lf 3260781))) (node (node (lf 4362346525) (lf 1080969471201902616) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339946054) (lf 1004423672310235144) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577650871) (lf 666609713886167052) (lf 16577650871) (lf 16577650871)) (node (lf 107215269134360) (lf 16376266800) (lf 107215269134360) (lf 107215269134360)))) (node (node (node (lf 13355786375) (lf 107214866743354) (lf 134154915708996) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 963864889532268584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564376788) (lf 7248535600) (lf 14564376788) (lf 14564376788)) (node (lf 3293449) (lf 81371108605972) (lf 3293449) (lf 3293449))) (node (node (lf 1812111379) (lf 783718697226534928) (lf 1812111379) (lf 1812111379)) (node (lf 4362543129) (lf 113261241172046) (lf 4362543129) (lf 4362543129)) (node (lf 1925349) (lf 14497218655) (lf 1925349) (lf 1925349)) (node (lf 3178821) (lf 16374956068) (lf 3178821) (lf 3178821))) (node (node (lf 1286173) (lf 963856087935844376) (lf 1286173) (lf 1286173)) (node (lf 6778691653) (lf 9298023806540972556346) (lf 6778691653) (lf 6778691653)) (node (lf 16175194343) (lf 936839991085285384) (lf 16175194343) (lf 16175194343)) (node (lf 3539321) (lf 134154378592294) (lf 3539321) (lf 3539321))) (node (node (lf 10773348921001831055364) (lf 131948912312344) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16174948559) (lf 76973062479884) (lf 16174948559) (lf 16174948559)) (node (lf 16846315707) (lf 1098969577939058700) (lf 16846315707) (lf 16846315707)) (node (lf 878304192388087836) (lf 1098986073163857970) (lf 878304192388087836) (lf 878304192388087836)))) (node (node (node (lf 92368171745412) (lf 981897981551394894) (lf 134154915758154) (lf 92368171745412)) (node (lf 3959873587) (lf 8855301938875533361192) (lf 3959873587) (lf 3959873587)) (node (lf 8191345281055680184474) (lf 118760075100216) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522841) (lf 882786895388966932) (lf 3522841) (lf 3522841))) (node (node (lf 1946361877) (lf 11543707664) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550665770) (lf 11543707744) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315693637) (lf 14496399455) (lf 7315693637) (lf 7315693637)) (node (lf 3342667) (lf 14496006180) (lf 3342667) (lf 3342667))) (node (node (lf 8117288054694580748428) (lf 102266124582936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4765294601) (lf 954876377143345230) (lf 4765294601) (lf 4765294601)) (node (lf 1990771) (lf 7231952413996934955016) (lf 1990771) (lf 1990771)) (node (lf 10938941456) (lf 134154378625066) (lf 10938941456) (lf 10938941456))) (node (node (lf 1384489) (lf 783720903631814684) (lf 1384489) (lf 1384489)) (node (lf 120410953375891) (lf 945837291984273428) (lf 120410953375891) (lf 120410953375891)) (node (lf 1056887) (lf 1098979473543856140) (lf 1056887) (lf 1056887)) (node (lf 927848736896958504) (lf 936857586492817464) (lf 927848736896958504) (lf 927848736896958504)))))) (node (node (node (node (node (lf 155653) (lf 107213658980392) (lf 936859785516105784) (lf 155653)) (node (lf 26940786663433) (lf 954857689472204828) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206034056095482002) (lf 134153237594132) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1007711) (lf 882782500026875916) (lf 1007711) (lf 1007711))) (node (node (lf 2885787659) (lf 981901280086278228) (lf 14497218668) (lf 2885787659)) (node (lf 837769598262853778) (lf 8855392010868080934952) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555817045) (lf 111057050353724) (lf 53332555817045) (lf 53332555817045)) (node (lf 3473693) (lf 118757188403220) (lf 3473693) (lf 3473693))) (node (node (lf 5704491029) (lf 954858784151683088) (lf 5704491029) (lf 5704491029)) (node (lf 855786745484361882) (lf 7084369475098456277038) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443547845) (lf 120953527591004) (lf 16443547845) (lf 16443547845)) (node (lf 3162451) (lf 118760409694244) (lf 3162451) (lf 3162451))) (node (node (lf 270359) (lf 119858310889496) (lf 270359) (lf 270359)) (node (lf 12175328519692063694914) (lf 981901273442500692) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846332147) (lf 1098979473275420680) (lf 16846332147) (lf 16846332147)) (node (lf 92369915805712) (lf 114361155076144) (lf 92369915805712) (lf 92369915805712)))) (node (node (node (lf 1597579) (lf 13087637600) (lf 134152767504440) (lf 1597579)) (node (lf 102815948431499) (lf 9297996768450533867548) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510599237829) (lf 122610311200804) (lf 121510599237829) (lf 121510599237829)) (node (lf 1958079) (lf 81367081975828) (lf 1958079) (lf 1958079))) (node (node (lf 1206980094371930122) (lf 138551552344184) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339772796967) (lf 819750801236213806) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 1004423676336767044) (lf 16980353243) (lf 16980353243)) (node (lf 3211559) (lf 945837292856688660) (lf 3211559) (lf 3211559))) (node (node (lf 12282159251) (lf 954868679756480528) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 7822347324439237607470) (lf 516155) (lf 516155)) (node (lf 131956832239784) (lf 972854494452875272) (lf 131956832239784) (lf 131956832239784)) (node (lf 3375457) (lf 990907372917112868) (lf 3375457) (lf 3375457))) (node (node (lf 1564827) (lf 954863182198259736) (lf 1564827) (lf 1564827)) (node (lf 14832771269) (lf 74773166325768) (lf 14832771269) (lf 14832771269)) (node (lf 138554908639444) (lf 118761215557640) (lf 138554908639444) (lf 138554908639444)) (node (lf 131954482479120) (lf 990899676335603760) (lf 131954482479120) (lf 131954482479120)))) (node (node (node (lf 13221568645) (lf 981891933365026870) (lf 134155183292476) (lf 13221568645)) (node (lf 25841409253391) (lf 9298140883638609985564) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 134155385225254) (lf 1761367) (lf 1761367)) (node (lf 141304157569216) (lf 765693304540315668) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 13892706439) (lf 94568469200912) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 1080966176693944378) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 945866978798223434) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3440955) (lf 990885382684229668) (lf 3440955) (lf 3440955))) (node (node (lf 6107389979) (lf 8053850128) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231119008) (lf 837769592691966006) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13429788193594314408036) (lf 828737101985251336) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3441009) (lf 828753594928267302) (lf 3441009) (lf 3441009))) (node (node (lf 4362346513) (lf 963886874261880856) (lf 4362346513) (lf 4362346513)) (node (lf 131405666967751) (lf 666609717040283660) (lf 131405666967751) (lf 131405666967751)) (node (lf 1693423836756623416) (lf 972858892767887372) (lf 1693423836756623416) (lf 1693423836756623416)) (node (lf 119859854393368) (lf 16376332336) (lf 119859854393368) (lf 119859854393368)))) (node (node (node (lf 13356032135) (lf 927848738507571264) (lf 990906280519106630) (lf 13356032135)) (node (lf 62126769446959) (lf 7084333443002902364200) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 882810542271004722) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 972875385979420692) (lf 3293453) (lf 3293453))) (node (node (lf 10403094675) (lf 1134999473395925008) (lf 10403094675) (lf 10403094675)) (node (lf 35737953443865) (lf 1080980470345105492) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990887) (lf 16376266847) (lf 1990887) (lf 1990887)) (node (lf 3162439) (lf 134152364376100) (lf 3162439) (lf 3162439))) (node (node (lf 85835946946058649289785356) (lf 1134992876326060056) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5839118407) (lf 8855392024062220468288) (lf 5839118407) (lf 5839118407)) (node (lf 16040911055) (lf 936842190108573704) (lf 16040911055) (lf 16040911055)) (node (lf 3441021) (lf 134151827488810) (lf 3441021) (lf 3441021))) (node (node (lf 100617059377319) (lf 138546787581976) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438020456222141603906) (lf 860285395295158292) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2072701) (lf 76969840869388) (lf 2072701) (lf 2072701)) (node (lf 107212853477404) (lf 945853785531105330) (lf 107212853477404) (lf 107212853477404))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214598930486) (lf 990906279579582520) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 1080958479038808092) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734814781461) (lf 122607492284452) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105595) (lf 8117477196528920117260) (lf 2105595) (lf 2105595))) (node (node (lf 5033517067) (lf 117660831187030) (lf 990910679370924114) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 963862685677174824) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 14967046204) (lf 51133398294557) (lf 51133398294557)) (node (lf 3408159) (lf 972885281584218132) (lf 3408159) (lf 3408159))) (node (node (lf 954848892909928580) (lf 1080959575597105168) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 819750797746552878) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023655) (lf 16375447647) (lf 2023655) (lf 2023655)) (node (lf 3391829) (lf 118760543928356) (lf 3391829) (lf 3391829))) (node (node (lf 221199) (lf 138550008840216) (lf 221199) (lf 221199)) (node (lf 14698537163) (lf 1080981565830070358) (lf 14698537163) (lf 14698537163)) (node (lf 16577880243) (lf 7453367386077380771848) (lf 16577880243) (lf 16577880243)) (node (lf 107214061027344) (lf 101159096746032) (lf 107214061027344) (lf 107214061027344)))) (node (node (node (lf 872488965) (lf 138550009159804) (lf 990899676335603772) (lf 872488965)) (node (lf 8633913991695816810658) (lf 8855301932278463594524) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 119311307415701) (lf 16376389668) (lf 119311307415701) (lf 119311307415701)) (node (lf 8658067569) (lf 114359141695508) (lf 8658067569) (lf 8658067569))) (node (node (lf 11610988683) (lf 95660598820880) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407855638) (lf 95669055127598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832803997) (lf 134155385471044) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 134154915315732) (lf 3260715) (lf 3260715))) (node (node (lf 14429905047) (lf 105561169854480) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 8855392014166615818286) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 666607514057605128) (lf 1925227) (lf 1925227)) (node (lf 3490145) (lf 14496399396) (lf 3490145) (lf 3490145))) (node (node (lf 1826967) (lf 1135007169977434136) (lf 1826967) (lf 1826967)) (node (lf 120960239354052) (lf 909801897895477256) (lf 120960239354052) (lf 120960239354052)) (node (lf 8121147479) (lf 1098993766926794760) (lf 8121147479) (lf 8121147479)) (node (lf 107212852920344) (lf 118760543928368) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 1105927) (lf 1135014320695902262) (lf 1098989372906750020) (lf 1105927)) (node (lf 91277957943849737030778894) (lf 9298239962830412316700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415315) (lf 1004423674591936554) (lf 135804250415315) (lf 135804250415315)) (node (lf 3227907) (lf 828743699055116308) (lf 3227907) (lf 3227907))) (node (node (lf 26939175854089) (lf 954848888546885648) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639543) (lf 954868685662224448) (lf 8120639543) (lf 8120639543)) (node (lf 876645) (lf 1004423676739420234) (lf 876645) (lf 876645)) (node (lf 3375425) (lf 107756703318052) (lf 3375425) (lf 3375425))) (node (node (lf 14698127515) (lf 138546787581968) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 963870382258569270) (lf 614467) (lf 614467)) (node (lf 1639378441399517284) (lf 118756382900232) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3539313) (lf 1098979475288686630) (lf 3539313) (lf 3539313))) (node (node (lf 12886220956) (lf 116556286296088) (lf 12886220956) (lf 12886220956)) (node (lf 113813078204559) (lf 909804096918732812) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389615675) (lf 882782497342259212) (lf 8389615675) (lf 8389615675)) (node (lf 13087211544) (lf 1098979476093993010) (lf 13087211544) (lf 13087211544)))) (node (node (node (lf 22541666230281) (lf 107215269396544) (lf 990910678565617734) (lf 22541666230281)) (node (lf 62125695639569) (lf 783718702192640040) (lf 62125695639569) (lf 62125695639569)) (node (lf 67626072629275) (lf 118759201955890) (lf 67626072629275) (lf 67626072629275)) (node (lf 3457297) (lf 7305739396888977145876) (lf 3457297) (lf 3457297))) (node (node (lf 14161207443) (lf 105564659515408) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719529) (lf 1080981569856733270) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925315) (lf 1004423677276291154) (lf 1925315) (lf 1925315)) (node (lf 3342663) (lf 909828284765110308) (lf 3342663) (lf 3342663))) (node (node (lf 85837127663781805736230924) (lf 864783491727163416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023109831) (lf 9298140903429819285568) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974385) (lf 882780298319101960) (lf 1974385) (lf 1974385)) (node (lf 3383707) (lf 936856486041649194) (lf 3383707) (lf 3383707))) (node (node (lf 100617059360903) (lf 7822176177757792567324) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222074355730) (lf 105013293056020) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139105067245789) (lf 134149814222860) (lf 139105067245789) (lf 139105067245789)) (node (lf 1134996726765027356) (lf 114361557811256) (lf 1134996726765027356) (lf 1134996726765027356))))) (node (node (node (node (lf 1335429) (lf 107215270019136) (lf 8117513249515194957880) (lf 1335429)) (node (lf 12416524425) (lf 7084333436405832597532) (lf 12416524425) (lf 12416524425)) (node (lf 121510599237843) (lf 107764957872164) (lf 121510599237843) (lf 121510599237843)) (node (lf 2105535) (lf 114358605414412) (lf 2105535) (lf 2105535))) (node (node (lf 13624254603) (lf 119859854639194) (lf 120960775454812) (lf 13624254603)) (node (lf 4094058533) (lf 981877085797302312) (lf 4094058533) (lf 4094058533)) (node (lf 68725987057693) (lf 16376389692) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522847) (lf 8117459186528457113620) (lf 3522847) (lf 3522847))) (node (node (lf 116558702747780) (lf 963870381587218448) (lf 116558702747780) (lf 116558702747780)) (node (lf 4094124061) (lf 8855274920576303972398) (lf 4094124061) (lf 4094124061)) (node (lf 16040911015) (lf 6124949611188743929864) (lf 16040911015) (lf 16040911015)) (node (lf 3473751) (lf 118760812396580) (lf 3473751) (lf 3473751))) (node (node (lf 86441664369572614215221262) (lf 954858784151683096) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14698504331) (lf 119854821277786) (lf 14698504331) (lf 14698504331)) (node (lf 9224480056519836713138) (lf 8117450172732132589576) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 107215269134352) (lf 134152767078448) (lf 107215269134352) (lf 107215269134352)))) (node (node (node (lf 1409392645) (lf 963877534318641198) (lf 134153975185468) (lf 1409392645)) (node (lf 1417386) (lf 8043735265026314502172) (lf 1417386) (lf 1417386)) (node (lf 134705007206549) (lf 114360350138406) (lf 134705007206549) (lf 134705007206549)) (node (lf 8658034785) (lf 81371108507668) (lf 8658034785) (lf 8658034785))) (node (node (lf 1171471) (lf 116553869885456) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 864791195556511798) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 118760544133190) (lf 778331) (lf 778331)) (node (lf 3178801) (lf 828753594659684388) (lf 3178801) (lf 3178801))) (node (node (lf 10330428900450345598996) (lf 116554675683344) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222010417) (lf 981880382721572910) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040943819) (lf 666607515668217864) (lf 16040943819) (lf 16040943819)) (node (lf 3260771) (lf 16375447588) (lf 3260771) (lf 3260771))) (node (node (lf 1318945) (lf 954868679756480536) (lf 1318945) (lf 1318945)) (node (lf 120960239304844) (lf 118756383383560) (lf 120960239304844) (lf 120960239304844)) (node (lf 16577880247) (lf 1098999264485015560) (lf 16577880247) (lf 16577880247)) (node (lf 100066497314840) (lf 134153975185456) (lf 100066497314840) (lf 100066497314840)))) (node (node (node (lf 9597689991) (lf 954870335869190202) (lf 1098993770953326660) (lf 9597689991)) (node (lf 1071961176664260774) (lf 864785697729937448) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571222) (lf 13959422000) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326211) (lf 945837291111579668) (lf 3326211) (lf 3326211))) (node (node (lf 10035244966473436872716) (lf 85769960259600) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 66524279136297) (lf 1080969475228827712) (lf 66524279136297) (lf 66524279136297)) (node (lf 942187) (lf 134155385520202) (lf 942187) (lf 942187)) (node (lf 3506497) (lf 14495907876) (lf 3506497) (lf 3506497))) (node (node (lf 14698111115) (lf 819740897712504856) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 1135007169977778230) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 747672308155727880) (lf 7584210991) (lf 7584210991)) (node (lf 3449251) (lf 8117477210822571278374) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 1135024762163740696) (lf 1368227) (lf 1368227)) (node (lf 8781650092566125297806) (lf 122610043158540) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980599003) (lf 76973061996556) (lf 16980599003) (lf 16980599003)) (node (lf 107213927710748) (lf 972885283597484082) (lf 107213927710748) (lf 107213927710748)))) (node (node (node (lf 79790579942186610048679940) (lf 1135014321366990912) (lf 134154378887242) (lf 79790579942186610048679940)) (node (lf 11216124826914795094032) (lf 8855274917277769089064) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138003407855819) (lf 882810542673657912) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408153) (lf 8117396136133673811988) (lf 3408153) (lf 3408153))) (node (node (lf 1220629) (lf 119858310889488) (lf 1220629) (lf 1220629)) (node (lf 12886417576) (lf 119858311135322) (lf 12886417576) (lf 12886417576)) (node (lf 1597603) (lf 134154512228434) (lf 1597603) (lf 1597603)) (node (lf 3244363) (lf 107756703416356) (lf 3244363) (lf 3244363))) (node (node (lf 121506840682645) (lf 92367030124568) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035941177349128326) (lf 1080969471739166784) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194321) (lf 972875385174114312) (lf 16175194321) (lf 16175194321)) (node (lf 3539327) (lf 118761215836202) (lf 3539327) (lf 3539327))) (node (node (lf 8486285992611741450374) (lf 8855193845887406506012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605361361107) (lf 891794096455729172) (lf 133605361361107) (lf 133605361361107)) (node (lf 140754468946140) (lf 7305739392490930634764) (lf 140754468946140) (lf 140754468946140)) (node (lf 878301994170105896) (lf 972885284000137272) (lf 878301994170105896) (lf 878301994170105896))))) (node (node (node (node (lf 1335431) (lf 117660831809622) (lf 118759604715576) (lf 1335431)) (node (lf 10994736874783047434250) (lf 9297942725255005323292) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134705007206611) (lf 13959421988) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023663) (lf 118756651925516) (lf 2023663) (lf 2023663))) (node (node (lf 1155085) (lf 138551552344160) (lf 1155085) (lf 1155085)) (node (lf 4094107669) (lf 1134999473396383784) (lf 4094107669) (lf 4094107669)) (node (lf 12839492374438441861148) (lf 945863680263340100) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3260709) (lf 1098989369685524500) (lf 3260709) (lf 3260709))) (node (node (lf 3691192343) (lf 1135007169977434128) (lf 3691192343) (lf 3691192343)) (node (lf 8389140541) (lf 864786792409727022) (lf 8389140541) (lf 8389140541)) (node (lf 16175128745) (lf 630578718649188360) (lf 16175128745) (lf 16175128745)) (node (lf 3178845) (lf 14497218596) (lf 3178845) (lf 3178845))) (node (node (lf 1564833) (lf 95665565057048) (lf 1564833) (lf 1564833)) (node (lf 14027415693) (lf 131949449314400) (lf 14027415693) (lf 14027415693)) (node (lf 138554908754148) (lf 936859782294880264) (lf 138554908754148) (lf 138554908754148)) (node (lf 119859854393360) (lf 16375054384) (lf 119859854393360) (lf 119859854393360)))) (node (node (node (lf 4630683653) (lf 878304194132918326) (lf 134154512121916) (lf 4630683653)) (node (lf 1417356) (lf 9298113862040845713436) (lf 1417356) (lf 1417356)) (node (lf 9003002018649834406036) (lf 1004423674323501094) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8657838145) (lf 8117315071340380995604) (lf 8657838145) (lf 8657838145))) (node (node (lf 5301985295) (lf 131948911722512) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 100067101835318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 134153707708486) (lf 1827031) (lf 1827031)) (node (lf 3359031) (lf 990883183660941348) (lf 3359031) (lf 3359031))) (node (node (lf 1269787) (lf 117655797940240) (lf 1269787) (lf 1269787)) (node (lf 106115624272032) (lf 1135002771931267118) (lf 106115624272032) (lf 106115624272032)) (node (lf 15772246187) (lf 8117233999950018412552) (lf 15772246187) (lf 15772246187)) (node (lf 3309933) (lf 114360349753382) (lf 3309933) (lf 3309933))) (node (node (lf 6509830173) (lf 105561169854488) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339945998) (lf 74774039224328) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 206716776947830) (lf 6789068428839538032652) (lf 206716776947830) (lf 206716776947830)) (node (lf 113260637044760) (lf 990907372917112880) (lf 113260637044760) (lf 113260637044760)))) (node (node (node (lf 11208351879) (lf 1080966176089964602) (lf 1098999268511547460) (lf 11208351879)) (node (lf 35737416622121) (lf 94569275064360) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564376788) (lf 16375341104) (lf 14564376788) (lf 14564376788)) (node (lf 3178765) (lf 134150351093780) (lf 3178765) (lf 3178765))) (node (node (lf 3422724115) (lf 864783491727163408) (lf 3422724115) (lf 3422724115)) (node (lf 8120705081) (lf 1080977171810222158) (lf 8120705081) (lf 8120705081)) (node (lf 1990885) (lf 14967046352) (lf 1990885) (lf 1990885)) (node (lf 3227973) (lf 882803388063301668) (lf 3227973) (lf 3227973))) (node (node (lf 33537050976269) (lf 981870486713761816) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565910645915652) (lf 981886981401952314) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194319) (lf 7748380183268449107976) (lf 16175194319) (lf 16175194319)) (node (lf 3187075) (lf 1098993768940060710) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 8053850136) (lf 1368103) (lf 1368103)) (node (lf 16107839694) (lf 134149814607884) (lf 16107839694) (lf 16107839694)) (node (lf 16846250203) (lf 765688905688498188) (lf 16846250203) (lf 16846250203)) (node (lf 864780749122306076) (lf 1098987172675502130) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 92368171745412) (lf 113262784675918) (lf 1098999268914200650) (lf 92368171745412)) (node (lf 102816619585683) (lf 864783495485456424) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 122610043519032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244315) (lf 891794094777925652) (lf 3244315) (lf 3244315))) (node (node (lf 46731190542357) (lf 138550008840208) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 138550008840288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 14967046252) (lf 7315693605) (lf 7315693605)) (node (lf 3359055) (lf 7248248868) (lf 3359055) (lf 3359055))) (node (node (lf 990879889489084564) (lf 105564659515416) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 22012280840) (lf 963883576398102606) (lf 22012280840) (lf 22012280840)) (node (lf 7986896979) (lf 7453313342881852227592) (lf 7986896979) (lf 7986896979)) (node (lf 4496490512) (lf 1098993769208496170) (lf 4496490512) (lf 4496490512))) (node (node (lf 26940786663461) (lf 819749700650844188) (lf 26940786663461) (lf 26940786663461)) (node (lf 8929206034056162730178) (lf 122610043224084) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1056879) (lf 118756651532300) (lf 1056879) (lf 1056879)) (node (lf 963877533915988008) (lf 972886383511781432) (lf 963877533915988008) (lf 963877533915988008)))))) (node (node (node (node (node (lf 90119) (lf 1135014319756378152) (lf 972888582535069752) (lf 90119)) (node (lf 31338833174537) (lf 963864888726962204) (lf 31338833174537) (lf 31338833174537)) (node (lf 1744981) (lf 134155385077780) (lf 1744981) (lf 1744981)) (node (lf 974959) (lf 936857583540027404) (lf 974959) (lf 974959))) (node (node (lf 5033271307) (lf 116561319559252) (lf 16376332496) (lf 5033271307)) (node (lf 1089973376620322978) (lf 954855488033030184) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057755) (lf 13959422012) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490077) (lf 990873288056471572) (lf 3490077) (lf 3490077))) (node (node (lf 117108525670547) (lf 963865983540641808) (lf 117108525670547) (lf 117108525670547)) (node (lf 1126004372998078634) (lf 7822239238048180518958) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892455) (lf 122610311331932) (lf 1892455) (lf 1892455)) (node (lf 3195219) (lf 990899676335603748) (lf 3195219) (lf 3195219))) (node (node (lf 270351) (lf 11543511064) (lf 270351) (lf 270351)) (node (lf 12175256455500754599946) (lf 9298140914424935563348) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662547) (lf 118756383096840) (lf 16443662547) (lf 16443662547)) (node (lf 107213658325008) (lf 118759201587248) (lf 107213658325008) (lf 107213658325008)))) (node (node (node (lf 1335443) (lf 131954482970736) (lf 909834881834975292) (lf 1335443)) (node (lf 129205167038635) (lf 7822284264148849655836) (lf 129205167038635) (lf 129205167038635)) (node (lf 134705007239381) (lf 7248535588) (lf 134705007239381) (lf 134705007239381)) (node (lf 9445859000902036996286) (lf 828743699055018004) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1206980094170578948) (lf 85763786211344) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 65424767508519) (lf 864786797510000686) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832853149) (lf 107759388057668) (lf 14832853149) (lf 14832853149)) (node (lf 3326247) (lf 1098993767732101140) (lf 3326247) (lf 3326247))) (node (node (lf 14429642899) (lf 963875879145439248) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 927837188803641390) (lf 516151) (lf 516151)) (node (lf 15436906664) (lf 8117197971152999383048) (lf 15436906664) (lf 15436906664)) (node (lf 3408225) (lf 115455969345572) (lf 3408225) (lf 3408225))) (node (node (lf 1826971) (lf 100062001020952) (lf 1826971) (lf 1826971)) (node (lf 14027366541) (lf 747672311309844488) (lf 14027366541) (lf 14027366541)) (node (lf 2023543) (lf 990906276358357000) (lf 2023543) (lf 2023543)) (node (lf 10939727888) (lf 107759387836464) (lf 10939727888) (lf 10939727888)))) (node (node (node (lf 10000375941) (lf 107214598307894) (lf 972888583340376132) (lf 10000375941)) (node (lf 61026049810471) (lf 1080949679992864796) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 882798991828877354) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162371) (lf 972870987932844052) (lf 3162371) (lf 3162371))) (node (node (lf 13892968591) (lf 783712100156669968) (lf 13892968591) (lf 13892968591)) (node (lf 4362543159) (lf 102266125090874) (lf 4362543159) (lf 4362543159)) (node (lf 12987084341976450695200) (lf 118760812568650) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3506491) (lf 97859890708516) (lf 3506491) (lf 3506491))) (node (node (lf 85232590957988797898440714) (lf 138546787385360) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1597507) (lf 8855301946572114755638) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314408036) (lf 882780298319003656) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457393) (lf 936849888703348774) (lf 3457393) (lf 3457393))) (node (node (lf 6509830161) (lf 981901273039798296) (lf 6509830161) (lf 6509830161)) (node (lf 114912858267791) (lf 76972189581324) (lf 114912858267791) (lf 114912858267791)) (node (lf 206716776947768) (lf 8117234002149041668108) (lf 206716776947768) (lf 206716776947768)) (node (lf 13087014936) (lf 134155183292464) (lf 13087014936) (lf 13087014936)))) (node (node (node (lf 7305658333200028598407) (lf 954870336271843392) (lf 114362497728582) (lf 7305658333200028598407)) (node (lf 62125695688721) (lf 7822203205952626606120) (lf 62125695688721) (lf 62125695688721)) (node (lf 51133398278219) (lf 891810589130145842) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326221) (lf 1098976175545794580) (lf 3326221) (lf 3326221))) (node (node (lf 12013707411) (lf 95669054717968) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 116559776251988) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892547) (lf 118761349439570) (lf 1892547) (lf 1892547)) (node (lf 3211591) (lf 101159096746020) (lf 3211591) (lf 3211591))) (node (node (lf 85837127537679366701088780) (lf 94569274605592) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 6912860231) (lf 8855401031261475225664) (lf 6912860231) (lf 6912860231)) (node (lf 16040911023) (lf 765686710691774472) (lf 16040911023) (lf 16040911023)) (node (lf 3506557) (lf 801734196187250730) (lf 3506557) (lf 3506557))) (node (node (lf 96218610196615) (lf 774711505353768988) (lf 96218610196615) (lf 96218610196615)) (node (lf 102157552558725185994768402) (lf 801722103908155412) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68726792364093) (lf 118756651433996) (lf 68726792364093) (lf 68726792364093)) (node (lf 1080953531236483100) (lf 134154915561522) (lf 1080953531236483100) (lf 1080953531236483100))))) (node (node (node (node (lf 1106053) (lf 102266125443130) (lf 114361558204472) (lf 1106053)) (node (lf 31339370061833) (lf 94568469954588) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132995510293) (lf 105015708942372) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105591) (lf 1098989369148653580) (lf 2105591) (lf 2105591))) (node (node (lf 9597722763) (lf 117660831383638) (lf 134154915823698) (lf 9597722763)) (node (lf 4094107699) (lf 9298122875837170237480) (lf 4094107699) (lf 4094107699)) (node (lf 68725718605853) (lf 120952655151164) (lf 68725718605853) (lf 68725718605853)) (node (lf 3440927) (lf 8117450179329202356244) (lf 3440927) (lf 3440927))) (node (node (lf 116558702747794) (lf 95665565057040) (lf 116558702747794) (lf 116558702747794)) (node (lf 4362575931) (lf 9297978763947629002798) (lf 4362575931) (lf 4362575931)) (node (lf 1892551) (lf 16376389740) (lf 1892551) (lf 1892551)) (node (lf 3424597) (lf 990900775847247908) (lf 3424597) (lf 3424597))) (node (node (lf 778267) (lf 819750793317302296) (lf 778267) (lf 778267)) (node (lf 15772278987) (lf 117655798022230) (lf 15772278987) (lf 15772278987)) (node (lf 16846315731) (lf 936856483759947784) (lf 16846315731) (lf 16846315731)) (node (lf 107214597963792) (lf 882806686598234160) (lf 107214597963792) (lf 107214597963792)))) (node (node (node (lf 1409359877) (lf 138551552737404) (lf 134153572483132) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 864776898415689756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134704738771093) (lf 860285396503117862) (lf 134704738771093) (lf 134704738771093)) (node (lf 8658067553) (lf 945837291111481364) (lf 8658067553) (lf 8658067553))) (node (node (lf 11610988677) (lf 100059182202896) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407757334) (lf 1080959579624177710) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353181) (lf 114362497622086) (lf 16980353181) (lf 16980353181)) (node (lf 3309867) (lf 1098999265290321940) (lf 3309867) (lf 3309867))) (node (node (lf 31337759285257) (lf 1135012667535654928) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564855) (lf 954858786567913518) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 6124985639985762959368) (lf 7315742795) (lf 7315742795)) (node (lf 3514795) (lf 16376332324) (lf 3514795) (lf 3514795))) (node (node (lf 1564815) (lf 954865381221548056) (lf 1564815) (lf 1564815)) (node (lf 114362766885004) (lf 114358336872456) (lf 114362766885004) (lf 114362766885004)) (node (lf 8121147447) (lf 990910674404868104) (lf 8121147447) (lf 8121147447)) (node (lf 11544059928) (lf 134153706717232) (lf 11544059928) (lf 11544059928)))) (node (node (node (lf 2617319431) (lf 864793393975787578) (lf 118761216049220) (lf 2617319431)) (node (lf 96218744414351) (lf 1134992876326813724) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415303) (lf 134155385258026) (lf 135804250415303) (lf 135804250415303)) (node (lf 3285391) (lf 81367887380500) (lf 3285391) (lf 3285391))) (node (node (lf 26939175837705) (lf 981870486713761808) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737953558553) (lf 963875884916981824) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 111057922941002) (lf 942181) (lf 942181)) (node (lf 3408193) (lf 111055640854564) (lf 3408193) (lf 3408193))) (node (node (lf 12550627475) (lf 756690501989793816) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 981884780768084022) (lf 680003) (lf 680003)) (node (lf 1639378441600868452) (lf 990866690986508296) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3252619) (lf 134151559151654) (lf 3252619) (lf 3252619))) (node (node (lf 303139) (lf 1135023662652096536) (lf 303139) (lf 303139)) (node (lf 131405532684431) (lf 114358605307916) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255135803) (lf 114358604824588) (lf 8255135803) (lf 8255135803)) (node (lf 138551552344088) (lf 882803388063383602) (lf 138551552344088) (lf 138551552344088)))) (node (node (node (lf 1677860873) (lf 1080971125838446656) (lf 118760544239686) (lf 1677860873)) (node (lf 62126769446929) (lf 9297942731852075089960) (lf 62126769446929) (lf 62126769446929)) (node (lf 104576584825608357357961290) (lf 122610043469874) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490065) (lf 7453313349478921994260) (lf 3490065) (lf 3490065))) (node (node (lf 12013756563) (lf 113261241024528) (lf 12013756563) (lf 12013756563)) (node (lf 105565532897448) (lf 117659287879766) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925283) (lf 115455969452114) (lf 1925283) (lf 1925283)) (node (lf 3424585) (lf 114361557778468) (lf 3424585) (lf 3424585))) (node (node (lf 86322065875085) (lf 954855485616750616) (lf 86322065875085) (lf 86322065875085)) (node (lf 118211393151111) (lf 1080969471202164800) (lf 118211393151111) (lf 118211393151111)) (node (lf 70926084186161) (lf 114358336487432) (lf 70926084186161) (lf 70926084186161)) (node (lf 3441023) (lf 936857585553293354) (lf 3441023) (lf 3441023))) (node (node (lf 127005875364007) (lf 7895963154052764991516) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410953392339) (lf 81370236289044) (lf 120410953392339) (lf 120410953392339)) (node (lf 141304224719069) (lf 1098976175008923660) (lf 141304224719069) (lf 141304224719069)) (node (lf 1135014318951071772) (lf 134152767111224) (lf 1135014318951071772) (lf 1135014318951071772))))) (node (node (node (node (lf 1597573) (lf 113261241720910) (lf 945857084065988664) (lf 1597573)) (node (lf 101166412513416) (lf 783712103512260636) (lf 101166412513416) (lf 101166412513416)) (node (lf 119311307530437) (lf 107758515421220) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056439) (lf 134154378379276) (lf 2056439) (lf 2056439))) (node (node (lf 11476787339) (lf 1135026965952036954) (lf 134155184308316) (lf 11476787339)) (node (lf 4094058517) (lf 9298140890235679752232) (lf 4094058517) (lf 4094058517)) (node (lf 68725718556701) (lf 891820484734795844) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178789) (lf 1098987170662236180) (lf 3178789) (lf 3178789))) (node (node (lf 1237015) (lf 100062001020944) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 837765196256067630) (lf 8389107771) (lf 8389107771)) (node (lf 16577781959) (lf 6272523563778688778248) (lf 16577781959) (lf 16577781959)) (node (lf 3490135) (lf 990902974870536228) (lf 3490135) (lf 3490135))) (node (node (lf 1319067) (lf 981880382318559256) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 1135026961187078234) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104664576213) (lf 882780301003620360) (lf 139104664576213) (lf 139104664576213)) (node (lf 113262784528400) (lf 107756703416368) (lf 113262784528400) (lf 113262784528400)))) (node (node (node (lf 2483134469) (lf 107214061436974) (lf 14497218620) (lf 2483134469)) (node (lf 11611226252) (lf 954848889352650780) (lf 11611226252) (lf 11611226252)) (node (lf 134704470204565) (lf 945847187588923430) (lf 134704470204565) (lf 134704470204565)) (node (lf 8658034753) (lf 134150350995476) (lf 8658034753) (lf 8658034753))) (node (node (lf 3154255887) (lf 117653515730960) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 954863188104085558) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 122610043633734) (lf 778327) (lf 778327)) (node (lf 3211569) (lf 882796790993436708) (lf 3211569) (lf 3211569))) (node (node (lf 10330428896601853558792) (lf 1080980466318344208) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 96718788228421268288241696) (lf 981880384332185646) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943787) (lf 7231790284410349322248) (lf 16040943787) (lf 16040943787)) (node (lf 3178861) (lf 828753594659766310) (lf 3178861) (lf 3178861))) (node (node (lf 2214830105) (lf 963875879145439256) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 122610043125768) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 134149546278920) (lf 16577781975) (lf 16577781975)) (node (lf 107214597963800) (lf 14497218608) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 10134560903) (lf 963877535123947578) (lf 990910678431400004) (lf 10134560903)) (node (lf 1071961176664260750) (lf 927836092513239080) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061472918) (lf 14967046192) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 118757188304916) (lf 3350935) (lf 3350935))) (node (node (lf 10035244966473436872712) (lf 1134992876326060048) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 66524279136281) (lf 105564659974208) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 115462680338514) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 120952453464100) (lf 3522881) (lf 3522881))) (node (node (lf 14698373275) (lf 864776894657298456) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 1080963974181027894) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 6789149491433807593480) (lf 7449731119) (lf 7449731119)) (node (lf 3473785) (lf 118761215803430) (lf 3473785) (lf 3473785))) (node (node (lf 1400995) (lf 119853210615832) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125265038) (lf 990868890211549196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980598971) (lf 134149814124556) (lf 16980598971) (lf 16980598971)) (node (lf 878301993364799516) (lf 8117450195821876772914) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 92368171745412) (lf 954876383787122766) (lf 1098993771355979850) (lf 92368171745412)) (node (lf 11216124835161333628944) (lf 837761897721184296) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 138003407855771) (lf 882806688410271800) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424537) (lf 828743702544842772) (lf 3424537) (lf 3424537))) (node (node (lf 1677893651) (lf 11543511056) (lf 1677893651) (lf 1677893651)) (node (lf 67623924949035) (lf 1135026964408533082) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 120960775348316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260747) (lf 108856349261860) (lf 3260747) (lf 3260747))) (node (node (lf 121506572181645) (lf 95669054717976) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035945575395639430) (lf 9298239982621621616704) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17248952529) (lf 1098976174740488200) (lf 17248952529) (lf 17248952529)) (node (lf 107215269134371) (lf 990906278640058410) (lf 107215269134371) (lf 107215269134371))) (node (node (lf 8486322021408760414342) (lf 756690507358601244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410819158163) (lf 909808494965243924) (lf 120410819158163) (lf 120410819158163)) (node (lf 139105000128732) (lf 936849886958518284) (lf 139105000128732) (lf 139105000128732)) (node (lf 878304193193394216) (lf 882806689282687032) (lf 878304193193394216) (lf 878304193193394216))))) (node (node (node (node (lf 1597575) (lf 119858311487578) (lf 134154915610680) (lf 1597575)) (node (lf 10994736881380117200906) (lf 819740900531290140) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134704470319301) (lf 14497079332) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023647) (lf 134154915250188) (lf 2023647) (lf 2023647))) (node (node (lf 15944059559947) (lf 131952335061104) (lf 15944059559947) (lf 15944059559947)) (node (lf 3825508373) (lf 1080956277599633448) (lf 3825508373) (lf 3825508373)) (node (lf 14832853205) (lf 118760409915460) (lf 14832853205) (lf 14832853205)) (node (lf 3309861) (lf 118761215655956) (lf 3309861) (lf 3309861))) (node (node (lf 5838675991) (lf 864793387331960848) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311901) (lf 8855301942174068244526) (lf 68723839311901) (lf 68723839311901)) (node (lf 16175112361) (lf 7231754255613330292744) (lf 16175112361) (lf 16175112361)) (node (lf 3244381) (lf 120960238452772) (lf 3244381) (lf 3244381))) (node (node (lf 1826977) (lf 1135002771930857496) (lf 1826977) (lf 1826977)) (node (lf 14832722117) (lf 1135039055815114848) (lf 14832722117) (lf 14832722117)) (node (lf 138554908754132) (lf 972888579313844232) (lf 138554908754132) (lf 138554908754132)) (node (lf 10939531280) (lf 114362363183152) (lf 10939531280) (lf 10939531280)))) (node (node (node (lf 4630814725) (lf 878307492667850806) (lf 120960775323708) (lf 4630814725)) (node (lf 1433647) (lf 981870487116922908) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 91266713640998) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249050865) (lf 1098969578475929620) (lf 17249050865) (lf 17249050865))) (node (node (lf 11745222795) (lf 8053260304) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 1135007173199233078) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 134153706922054) (lf 1827023) (lf 1827023)) (node (lf 3424567) (lf 93461709930532) (lf 3424567) (lf 3424567))) (node (node (lf 1946378259) (lf 119853210615824) (lf 1946378259) (lf 1946378259)) (node (lf 140750441922744) (lf 1080959576134516782) (lf 140750441922744) (lf 140750441922744)) (node (lf 1126030764498567338) (lf 1098959682065825800) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3342701) (lf 118758396264486) (lf 3342701) (lf 3342701))) (node (node (lf 2214797329) (lf 1135012667535654936) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339913230) (lf 134149545910280) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1693423836756623416) (lf 666609714691473420) (lf 1693423836756623416) (lf 1693423836756623416)) (node (lf 113262784528408) (lf 134154512121904) (lf 113262784528408) (lf 113262784528408)))) (node (node (node (lf 13355835527) (lf 107214866939962) (lf 134153572810820) (lf 13355835527)) (node (lf 26941189333009) (lf 1080958479844114472) (lf 26941189333009) (lf 26941189333009)) (node (lf 14564376788) (lf 860288695843356722) (lf 14564376788) (lf 14564376788)) (node (lf 3195149) (lf 801722101559345172) (lf 3195149) (lf 3195149))) (node (node (lf 5570207763) (lf 92365419511824) (lf 5570207763) (lf 5570207763)) (node (lf 3825541145) (lf 113261241368654) (lf 3825541145) (lf 3825541145)) (node (lf 1876163) (lf 120960238477404) (lf 1876163) (lf 1876163)) (node (lf 3260741) (lf 114361155076132) (lf 3260741) (lf 3260741))) (node (node (lf 51129237020685) (lf 85768349646872) (lf 51129237020685) (lf 51129237020685)) (node (lf 14295801989) (lf 1080966172667281466) (lf 14295801989) (lf 14295801989)) (node (lf 16175194287) (lf 972868788104249352) (lf 16175194287) (lf 16175194287)) (node (lf 3219847) (lf 93462515286058) (lf 3219847) (lf 3219847))) (node (node (lf 88858040197222780681601030) (lf 138546787385368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 105013292859412) (lf 1728595) (lf 1728595)) (node (lf 16846250171) (lf 972870987395973132) (lf 16846250171) (lf 16846250171)) (node (lf 878307490923020316) (lf 1098989371698790450) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 11275411590) (lf 113262784872526) (lf 118761350365266) (lf 11275411590)) (node (lf 133603213631667) (lf 9298023796645367906344) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 990893079467360312) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375389) (lf 909808493555843092) (lf 3375389) (lf 3375389))) (node (node (lf 1677893637) (lf 819750793317302288) (lf 1677893637) (lf 1677893637)) (node (lf 94905178124558541550600218) (lf 131952939040880) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6778560549) (lf 16376332479) (lf 6778560549) (lf 6778560549)) (node (lf 3440975) (lf 16375054372) (lf 3440975) (lf 3440975))) (node (node (lf 990879889489084556) (lf 113261241024536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 22012264456) (lf 981897974907617358) (lf 22012264456) (lf 22012264456)) (node (lf 8255332435) (lf 936849886690082824) (lf 8255332435) (lf 8255332435)) (node (lf 13086425104) (lf 134154915495978) (lf 13086425104) (lf 13086425104))) (node (node (lf 31338833174565) (lf 837764099160358940) (lf 31338833174565) (lf 31338833174565)) (node (lf 8043744303020015894674) (lf 990873288258060308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1056863) (lf 134149814321164) (lf 1056863) (lf 1056863)) (node (lf 92367030124579) (lf 8117459206319666413624) (lf 92367030124579) (lf 92367030124579)))))))
set_option maxRecDepth 524288 in
private def p26852 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x71c88f51098c7a442288ac5932229441e192910687eb12ec1fa50cd8662433285fc503217d0956198825484b70cc412d43d9897e0f62115c1d7045508be0eb822e845b075c1164479897611e21cbc355072d16960ec85a487a712fc1e943d1897e0f421ebc4bf07ad0af619782bc85830cbc16042c3865e0b0a1fec35707f90c36196830c860b0cb418241f783aa07da0f9c1d503e507e60ea81f88463075c118428583b20a12144c1d9051110161ab840487ff0d5c1ff437786a60dda22cc4bd08b1115e25e845688ab12f422a42bb865e0aea15fc32f057d2d261968b48851b0764146428783b20a1a145c1d9051508ce0eb823286f30d4c1bc437586a60dd21b8c35306e10dce1a9837288070d5c2014451897a1142229c4bd08a50cfe195833e867b0cac19e44818976120223ec4bb08f911ee25d847a88ff12ec23f515d86a646028a9c35722a544fe0eb913e89eb13d48ae518b8396448a872c4bd21c944060ec9100a1d70cbc87542b583aa0ad28c4c7630ec217aa8c3c5010b3919de09a85158e52095e3aa867683e307c40fb851504ad1a363468194a30b13942ce47178e5e1c5a35fc7550d7d460e0e58342a303019428d8378a2ff030c05f802aa2fb139c00f81f4a2f712cc31e84c49bd339647cd815d1bd110061ab8400a2f305040b451778c6a124c68e9175837a1cc40b486898db21a228b9c1450b9e0f8423843078bae0c1a717ce2f1e0638ac2058f06899312cc2644361808a0d828b8c5110a4d45be2ad855909ed45b62598635098a45ae2de8d3d8e521d4e3aa87529a3b12cc0de84930989344668e8d3d02c2058c6884d3d9a7a05746934d898a22148a68ecd351a3a057c6c450919d5e41742069090a2d3183c30b85f08803164c20051678c7e17ca8b2ce8b207a103481751639f5239742068fbe880303cc2004805900a1f3403687a8a2c318fc882851909ed457e1aa853d09ed4576273801f03ed0c261968308a2b703a42015159802e007c03b5157803601da8aac4bd08bd454e25d84bd07f9146628c85150c4d45461108306a29f099c590514d86ae03a4200514b8bae0c22717d14b1c5e1024719514b881e103479251058c7e44121a0c641068145261ab84008cb71c8c32d514786a6143c1ba514583aa14440f9424b816e092a185c32d0615450e19685d7061545060a5817ea27f14f404d8230a27b18ac2f542598662096289dc32b03960cf289cc255226f159c2b184f6843f074c042821ea26b18b42f55133807244c627d835c8dc31c8c370512f89c613942f150b38a3642ca896c10502d144ae32085f4a25318e42aa91278e5644963a487470ae509262aa832904ce02dc12451238c820d0a890c631066d447e2598639098d4476046821ca23709841358902a2333c2c27e905e9d6f082c1028eb6a22f3b341008f3aa22b03cc20242ad864e0ab2884c3232211444e015812505020afa888c4bd216e00ac0a481b28d631db4358510f8966131c0b3910d8e4e1a063b186808ba3174c2e884f69e7b3b4479e82011add07d60ea81f4a1670754859434586560d12254c5d5095217d21eac4bf018e0f521fac5d907ea11f2885c6d50e5b1cbc396510983920cea883c5cf028a0bf22efc32d0bbe44162ac8626a20712ec19685e10c4d44062c980f30511060e2c185a0830306040cb81828cb31d7c32c50ff8abe15e287ec501203d43ee2eb8626a1f318fc2f850f78e721a6a87ac52f0a9143ce2988548a1e302cc0b78173036543be36e87398e9e1ce2876c7370a9143ae2dd812d057d1bce379875d0db543a6379875d0d2d439e00c801100f143962dd812d08a9438e0de8195098a1a2c3b68724a1c31bcc3ae865ca1bf057c05450dd823e16b486dc13921b3171486bc6790e5e1d6286ac42f021d434e1ed90d18aba15e2867c19b0332096430e82c0a19b157c12c454f864e04742d782af0b8a1af43b68750822b175423e410f822a004c0874081812602ca03fc081001e01fa15ac51104220ad403081f68a97153c266854aa197431c08550c98a5e1532863c0e501c606ca1eac56907a942be19882568bf312fc2b483d88bef17dc30685f88e17076485746a7897e0f5232bc6570d4d1b963ae86f28c93192437246a98eba1aa2373c0b30042042a327c64f0e15192e32586e6a18b1bd43a787088ca7194c35750c38a9a4306379875d0e6d1be628085031e15094e19882528ca7194c37c46a58d4a1d7c35550bf885a42f2351c75d0d4542f61a88360a17703a420d8112a1731cac336c7490cd942de093812b00550496094812500550d0e1958342a16b02dc13180d6a16701940fb4b4983960d0a19cc3230671169607382888b3f169426e859e94e329c416e82c705b229ca538ca7116920b2453e4a71859a0b8453850b1a16242cc17182cd134542ce8588b49059626f2858c2dd058e0b6c4d550139fea102480950af81ce162414441db839e076a855d0a921563bfc1488fd2a15342a4147829b1dc942b67ca829b1db520e630a860d02960c223c6c78d10de1e5413388328f1b1e3441c82630f4942ae7f790a99de60a547e650a784ca09bc48050a585b60b743e6478d84ca09bc3c650a380ba01840d950a184ca09bc487509f808e044a689cd13213e00b40188db8a13f344c69680371a21344e01780350076344a84ec1c9066d) (q (ReplayFast.packedGroup 6 0x259292bc1c3027149562d685c0a4a7047492740ed81e203b40d95251808a01f2927c6352387070c8e1524d891e0e2a925c2110a4d49260e0831d0c620b6c19b524782960c2a922c64321a547ce03791f2a48748d4855433983920ce28d2c14b229514ae2c485a08a5314a426c852a81ab42e406a51438296450a347c0c303da0962341c68f01a904c60e391a4819b010405940cb82820c940dc80cd02ca032c067867d04ae04c2066c6830cfe095c32a80cd0261489e2b49226a48301bc09c523f81f606dc0b446c78d8e05a291ec04300f148ee1de92398e021caa8a0c0b1228148de13d91069bff3e746ff80cf1b1548d60738284a46704b422b523184ce2ac2917c26d14c11cd615686c10e692c9e05c80b7164d48b612c81e703da0bca915d17f04b148a61ab835508f5489e0638258a44b02c411e52238272064406b5221a31a487e8c48726a43b010c03c921b8036042a89cd13902c947268e486fea43311fc0d186a696bb17342e58b5ca41b0bb41a2860f0c22483290bc68902d51b1e34386c6a3834704069521584ae19f2903c267240d02060238080a427011c05944c7892a131a908c06d2209088e11190aea41f12540de90b50e4e1d0431785eaa41b079412c81a90581482628d806506ed46ce08e9208a22f0ea411e46af818e445a328c6510d5d03e607c91b2a41715a41ee520985964712903c5550ae548162809200a3cb0cb48f252038086438c01551ed837a03f48f68d1ca40310dc85e518f8392463a3b4c0e7022108ae117822b0a7a1da213ec22504f947fe3898728a3fb03f40b3471b8e361c9a8fdc6870da947e605c80d4a3ef12b42cf51d58c7e43fa8e8d1d504420d0c0cb819b23a146ae30c91aaa3eb066c1a1427d84fa00aa8a1c22122850bfe0a0831905fd47ce08e8138a3e305340bf468f8cda1a3a887c071221d05260a4810702f947be26491ed8a2a04ea8f5c60f0c2e17d28f4c6670e7d479e2d98626a3cb176c184858d8b1a189a8f1c1cb23c3190c1a151df8072029a8eec0b10471476e02d8078a3b314ec11951d78dde0df28eac2210c1a184418581a32355474e1108234a253099c89451d1a356473e30c830a85ff173417f46cf8e821b3a8e6c6f10e55472e31f90d2a3931c4c22451c780de035a8cfc14d233d47160e3806f2387132428a81388ac7094c12c85630461470612b866aa37f46ec19c51bd824a0b028ddc6d523731cb426451b7817a0efa8dac5e1090146ce09f8168a3630d942d88123089145ce2a99172a35f004c14451ad8bb6053c141830ca3570884857476982ae11fa346c6810d191a263448768a35305142e782fea34f086411b51a581ae19b439584c8a34714440fa51a18aa60ef28cfc38d08fd467687b854ca3370e341ea51998e9615ca8cbc1570bc211fa8cac66f0da90ce631e8338a32716642f85191a21a05aa359c72d0d65463e31e8339221646328b9c0b90779447688e8572a2c3140429351518baa11fa89cc6810ce9447688e84c8a26319e436a512186ca0df288ec72d0e95433e86780d6a237157c85751178ad242ba889c5030a1e149a887c0d7219e15ca882d0b901ad43c6214810ea1c7015402b81b2a1bf065439950cf8ce21d3285ac62f213b12548c64eb78abe0952364c6c90e611dd6079859305151dce0ea91608ee3011c878476f865e444a3b6c4b321c507c60ea81f08ed70cc489c4763837a443a3b0ceb7222d131631a84c48ebf00d486f454f85ae153a3aec4b522e5174e2e9910484970ca41254755866245423a7c26d22351d2619191208e5f0d2489847238a664472381c6430af106760ce90ce86770c8c19d421b83a6086a10ec1d304390abe0e290b483c70c9c15741d183a2078a0f0c1d103c1077e0e881de87130d341c442ab864e0aaa17dc32505f50936194824c8db30c8c84e433786460cda1aec34906b90fa61a783e886d70d2c1b543e5869e0f921f6c34f07d90f9e1a783e6877b12e41de446f896a11ba345c6d90d151b5e36c86d68d931b6436446c18db21b0233dc6d90cf519c636c8670832b1cbc0ca46878e5e1a1a365c72f0e0519be397866e8cf31cbc33c400d8d96003235dc6cb0d751a8636586a08ccf1b2c33346518e461942332c7230cc91d1e3a487468e031d2438046f18e921bc2387c7550e1d1c4e3aa87128ddf1d5437747418ec61d8238dc7630e351c363b1870c8d271db434946558eda195238cc76d0e311c463b687108dfb1db437e46c38eda1b0a35ec76d0d791c863a08720828f1d3c0a3471f8e9e1c7a37ac74f0de91ae63a786b88cc31d3c33046b78ebe1ada348c75d0d21191e3ae86468e0b1d74382460b8ee2182a39ac7750c151cce3b9860a8d2b1dbc30546938ed6182a26bc73509ad1a4639984d6832b1a4c0ca468f8d220652345c695032919f634781948cab1a2c0ca41478cfa051a006c65500191946328800c8c9b193400646478c8e0032263c1bd0966131c39387630ec217342f542f9864a0be217ec32505f90bfe19282fe88e312d42384447896e111a224c4b708910eee25c83ba877f12e41df4387869a0e1a1c5c34d07150e161a6838487d70d3c1f5518d89661312260c4b30981130e25984c2a2f707248bd4307865a0c1a1b0c35106c1045625d811486830cac1a0515f83ae457a8a5c32d2295456e1ab915aa303) (ReplayFast.packedGroup 6 0x4a1a85ac1bd21692186253919e86930d24899472383a61c8a36cc63d0db1213e211915a8fdb213c99e886106221fb299ec313063e1f62427c84f10e60c643ee533b84be1fc299cc0850a62087299bc043022148ce2dd9232a66b14048b853338a16143431353318b5e0ab2965c22125954cbe049808f215d4cb68c69239077d4cae0a6847ca0d741b4835846720c1495e022807885a701cc1699256a653139c26f8520a64f018c1b9417b834206640bd5325842a01fa991c51306e94c8602f81b2a63f07ac160531d9f6e3b866d280cf1c2139967708e65052a38c2770c2a1052e3b8298dcea305323f8a92dc58d051528ee92d812d0832115a3e1c48923191f063e087c309ed289e4b18101147526d6513810501f626d2513c9570202289a6bacd4d1aea0a546c35319837e070c4a245618ac213da06ac267016e03548c05301871214bc1db93010a914c5e0498230a62b050c66a475d8eba1c6c2615313837a05a266ac1bd02d5313e66a92eb189d4c4662592eb19914c3e2c4859ca59b4b3451b530da61a30341508c62a61b0a6414b8c12a57f119c95f8c08a617024c1175309885e4552983c05924a14c16058810ea26302c484f4cf1826a44c419b4cd199a2119c6784b99949a2e642448b9ea607039c08543e38c8e0f8c34853018ada0f7297fc01321794bf63398138a5f702e409852d5897a12ec96a52f9897a118297bcc3d22ba32ea5f6c46717d94bd62c492f381ce0a2a34ac7530d294bc60e1863525df4b0c8c652ed8cee4632379c6f30e5d454e297846707092e2620f9152947b12ec51e8b8709122e22975c4bb097e4ba604d853d072d4b9e2c4828aa5cb006405952dd84de4b72971c4bd09764452970c03f18e9496616182f093b3496497089d7092a2762970c489091e277a96fd12723194b7631d8553038a4496892833aa5b718e489391808cc3198432652d9830a1322892d1250da501f602c807ca5af09040f052d581d21012969c4bd09764b428a9c58722a54b4607483fea22b0d5c88a52cf8ea61712966ca3d146b121c51a52cb8bc2055c18552c98a5e4a9627d92a4a58f34f48c652c58966124426292c39a7a170292cc95d24b2257a87dc63f21f54b0602981e08e6b16bc39a52bf89aa0faa95ec5d508f14ac62f2854aa55b033c94fc08701454a6e0a684808713021c2978388843f14c410f5295856207da861c5d70be542fe2dd925a9a3f021c29790c3071133ce01b80311a3d32ce0fe81da990300fc27f835c98c318dc19b8c11981617025f6c0e10b020faa5f2c28f05de2f94630829917d92f9614782ef052a0a845f24c0f8a621532605c6d70eb50a3e177828f251a303a147cc0b051e304262fc50f253d30a635181e085df0bbc196832f251e30a2177c27905de13fc95642ef98be32cc94d929505de103485f8cf285df0bbc196832f053e3202952c35d21de1522177c32f06560bbc01f81fb18e94a6e85f8c0498eb31d40ed4c81a51e320285fc32d065e4a3a659c32d065e48d2168c2d105d2263a654c32d06624aaa63ad29b0d3d317e13c92ac9813021c233838a97d743dc2a44bdf84ce09bc4c94bb398120cbc198914504222ecc5f58c0f257a2f7a5f5cbb318120cbc198914504224ac463a8beb0532317a63ac29f257d31962c39148982b140421590bc978315e42904bb3865e3024198851103f2003c5d990bf19fe006c007843702212ece5d98c09065e0cc48a28211182a31d4654870b052231925d9cc09065e0cc428881f90036003c8a2821319662f04088842f176532f6217846299674a94659837b197932ce19783310a2207e400d800f254a0dec659842f02214afe14892b117c94af614992b1181519f635f867ca57729441318a54a573047c92a90d7a1ae04d295bc26f04ce2c6295ac4eb0b394ace2c380e908464522958c32d065e0cc4143828509ca4abe00d81f8a55b0cb41978ca9251e3192955c09304654aa604280a2a54f14f404d8232a54b0cbc19892a38a3601940fc52a1810e4a6294fc44b0a67016c1bb408d811a14cc1c5529d810e029a22ec44b08b94a6e370835ca5331a7c33280a6a52f161c2cd5295865a0cbc079859305194a4e02590bea52313f42a44c2f96ea0b5c5a34c09985e3022947c589050d310604280a69863198434d4c2f988230bc148928d186148160259204a51b0cbc19582f0a517140c85e52898a021682943c44b22994a162878376a50703a408852818a0a10ac1b04c41865a0cbc1438589188149fe21b927d809642f293dc50506c149e62818360a2b7161c8ad4749863a1d2293bc3250b9a1a4a93ac1d703aa09522c6c5910b19088e015917f044549ce2d685bca4e3463469e85c6a477121c2e5862f037a42d4190921e8133026404783ae8e2b071c05c923b09911c4605c87150e221c0439283bf0bfa498a937c1570bc211f2910c62f244149b60e1806f23dd46568ca833aa4d705042e682fca4d316e416152678c5e121c8c652658c7a498a8fcc1c723f1498e0e384c88d8b1afc3624a89892a2a22076c0ed00551b060f186c10e611a163a38684a4c3123c2468b88a32306f40a1848923224632929c2d724a5078e16b811d0b5e078a92fc16102c6371292ec5ad24aa1d643968717099206142234a0994122bdc2448a109413121c24a8a08a4b704b422c5259890e))) (q (q (ReplayFast.packedGroup 6 0x30a434b460ba66e16a600d807884370da41b381e081b700c401b8d2881134db42b483dd01b5002e35484b90e46087410d800b01120c942e683bd0e02182c2d485ab0d21036e06d84f903f6140c67981db0d2e1a8c280936d047e3d6498b82171eb62b2c6d54f5983b61a5c35493391c2d036e9b685690aa24df431985710e961b2c28183dd01b52b2e9b6823f009e077c15182f087772b2c13788ee81b74d4c70a83af06c623bc1c083ba800314a437c8f6f1eb2036c199809d03f613e44c488f9037e01bc0008aaf016e2be457f8d678c6a4f8a6b1c98900de06fc16282ed157604748e081388d3319b4069400191f202742a8823f0ad209cc56e86b50d761adc05c86a90d461cfc34c80d303b619a400086fd077e0ef41b3872303c243d46b382511ac53d6630890e72306033206dcf590ade184406d9377067e3db616282ed2751036e9058f5909b6036c985850126ee3dec2b791af05da4e847b688ab11ce09042a751af8c220cfa7b6d3a71b55036e26e84db0ad2140c8dc9317042e036c8d793c71ed94c5e2b4825103ce4c8c7b651b98c2208648dc91f504a546e63088211067d3d662a88f5924164ddc31985710e961cb47bc88ab272623da7bcc26724c62ab27acc4db262e4c2c9bb8633237208446d48f591ef24e9c12088e6a37318442a88345036a36a42b893a70e9646e447b531789ba136c2b4850327ca085c06d9353278e46be8d79316a7cb15a40f3932326a74d4c6d453df8c3218442fa5353a0a20dec8334f6f9ede4f7c56a88f904c62abc2b48add11f202e40e28069013a4d4a9efcf6f0a524db410a93dea7c7071c26493e1a172034a7a3cf471ff64b0628492c0a7bf010426e86190c3a01e4873801b00aa079c09480cd0ac6052c14483089edf3dbc56a88f904c62abc47c809d27bb15a456e8ad5131202e40e2806f26a7034c336872b24ca2be27b7cf6f24164db27b7c5012712186430885f326a636ac81d806f063a23b27b6cf6d1ede0dec6b253db8d6e1a640ed53d786360cda954c63927ad30c601b8c3125514f6601b80a5186330c40ed53d7a69a13229eacdb120b20dec83753d39a7e0a646bb53d187c2423a874d0e9071516fe89e86030b7d4f3e01d81daa79b0d8c22b53cb8c6a47ba9e4c0fb23dd04ee2e387590cf204de09d8185026d45de0829176a74b062c0b4416d892a42d4886816ca6af4e9452f88f904be2aba99fd35714be4cfc47c44c78c5e131a9e3c4db09b215ac9e2c3750186094a9e1d0e707ba15a411753c188c6118420a8458a77f4efc17182cd115d4efe48d82cb117d4ef61718a9ea7774eec17182cd13514eee5ab82cb13c14ee617189929a83083c1018d40a76f015c22c539187e600aa86cc4a50be107d603281f4828f35341028eba81ff16bc86c91f281b702fc9c8408b8b5e4b12035c62b017212e40df85c10eb21d4433c86cb032a49dc349813502720ef406d808b0b9603ec07f806b028e19329dac1c30b5e4e5a9d9caff24a62aec10982c0a76318ac2e050df8b5e047486f53af95762bfc08e88f900de493c57c4dcf9b9e033c6a553ad8c6a4e4e0e184c8a5cb003c97242c7a7262af41638ad69dd73ba47758d44a7571b2c3ac53a5a74a098413688e6a7534e842d785c50eb219e49d4826723e625da9d4c8ab11ee070c9b953a784ce01bc4bb50efa1de1cba352c6a503c14e9646c826714a14e1e0379386a74722ac1338976a7432a9413388e8a73f475c37f535fa6be354a9cecd4d1e0a0dec786539b80ca451a775c37b1dd547368e684c8a73300bc6a353978c6a4dca9bfc1c126fd4e561719388a7270b3416e8ab481d703ac0d953918126094a9c7c0fb271b19dc264538b86ca11229c4c97d04de22aa9c3c07311b148be91788faa70b07249bf538385c626229c0d17b22161b629bfc63d23761b629becad726f709bc47d537985ba23ea9bbd23111f5385670a80cf1b514dd601080b2a6df12ac2f8536da6da099c13288eca6db2a9c13788e68df3184437c833f26da2b549b783350a023bca9b7c611067e2b542808ac915fd4db630886f9067e4dbc9b65373a58613229b8c1e505814dbe2808ef31e460cd4476826724162a9a9b6c5011dfd4dae171897c8df3140437c5369820228129b3c665253d4d962138462a6c7101c23146f98df214a29b0d35b09911be679186f9042a354c1ee83c526bf0dec788535d8b5e17129adc729015316bc96740a58152000c052535980b6451a77bc37b1ded4d5e9ab88ed04d623629abc26d04de29529aacd3d09914d4e56c935184de23f29a7c2eb12f946be30c86110686460c1768197016646bc18447458ea61d129a6c72b0e8e15c29a5c31d16014d261318aae95930b747f74ac195820c741878ac895832b0418b8ad8a68f2b5c16d898aa68b047c8e1534380b60dd29a0c039259101f6020807ca67f09a456a533d820a1d8a94ac4dd09b20ac494a801b0519088e93a8222a3df070c8f7522d818648b23b7c4f10edd1d76242875ca58b18ac96251f3837e47ca263c317098d4cee99d87888f8706f43e140d5838e035298ac48926294cd601b81daa1f70cb487d531f80720d72864c4fb219149862449260a32712ac8c944c589661312943c6350a9d49ae1099334a33f190c1a2412982524c7a51dc5bb147533ce01f8cf2a2b70c6493551338836) (ReplayFast.packedGroup 6 0x44b2976c1c30202124497645158a2a4632a07c5970be150360e1811d0c6603ec33cc67902694bbe0e185af0c661254977540b808e042a9fccae314164fe455c53f7823a4fdaa04c4ad0301501e0ea81d9057916fe19085bea80b06dc8c687290e4e095c34093a5a74a04d22dfc4950b7e4632291c50b0a451b1e8ad831902821b1aa01c50b0a4150062b68528a7ff1ca49d0c7530b854dde2b393770c2215b49ab936d274638042b293a105da0cfa2b2c2d7276915862b28560a7fb118c87253f78b5e4fda099c51502650b3e1678abea7f70c8450053f9823a16bc0db93f68247048c9c54cf1838233c29fbc10121ad063630c8551031a04f40a183bd130a0e041fc8480a71f18e408e81c305964e3a9fac35706a6207485f880ca7e719740534cf181f60c6c67853f184fe0b0a9f7c45508a204ac1ba53ed86ae0d4c22853eb83b20d5c2c984f68acf157c2b380010a41483647d93b511d111b625986190aa225fc4bc88ab13060c9c09185af038e02e426487150e521c941c087130d261954223846d027a0f7c2408984833b0bb490681e503394fa63d787b109ed4f9e414882b09ed2096411882509ed4f9613f83088cef070c07e86771a394f762e7814508e14f4e27e81daa7970fc42314f5b817216c22fdcf5b130204144a845c7a16e115a2e1c5c70bf6170a9e3c78b0f1213da917d22f15fd4f0e47d826315614aee95d88f6a78303240d953b38c6a4eca828d05114b94ece2df84c09edf3dbc4f345bf8e521c9c3a987410b7d3db67b68a6299ab33542614f7584823dd29d7c0fb141e4ea69da89fca74f04044f642d3823a0b4a9cac1c3271b04748e445b1824616c29c3c5cb02861a262f5868902d14dfe25683b49b530ba49bf45b186ca16c46d4534988c24d242315383863a4e028e1c11d0c5e470a9b5c2dd26d54df61848ac2a6d30c749c25361882e11629a6c1bd26c14d261f790bea63718d4936531792ee098c4be52bb95a6098c55650698cc2029a000c0010a3e41a286bd0d70b8105b607d816ca41718d4264473585c62bf43158adb15862ae425c85cd04f6047439a51c98cee130a8dcc493037e0b8c31a8763019e47b23b1c0fb05c618d43b1938ca0d300042af906922eb45d48dc88ed04ba239a8dcc8d922eb4aec134825f154d44e609682c2a21b18ac09d5069a0d2478c00050698002157c8348f7b1ede0b7c07d93871ef24f2c8285069800201fc4b393870aea14046d5506781f60c8485a84950e521c9c12b86810266062c989416d864205b2828c8f704be2ab27bdc8ab04be25da7bcca6111f6097c5584f6f918a097c4fd4f6d91fa097c5594a3981f6040451c4f5b81f64da27acd17523193d1e31a8a9e9a5305046944ab7956e4ed45714e15a6363c8a66ad10d19a9382e9e98d529c0f03ec09a43d380b60f4a700c8f704ce2ab234ac5cb0d2919e633c875926b9289e07d8a269bb318bc248918c9b5347241df40eb829e03ac1844d9d85d20b3c5ab4d97892a0c7c9c04449823e11223b1c18b0ec5363e08e93309acb11fc23c8151229111261b285ad0891358e31c84c89a5306dc89c81349a434db447c934915a930a601f835c959716bc16b85c4955f485409a474b88c60fbc23046f986364e022a3c37b20e10eee222846081b714241b5408982ae053c201400b8c6a436a000c6f90a52000400585690112184430e88f9155e098c56a898900de036c1b3834515f206649d9436793120b1417693ae81b7022447c86110ad22abc1318ad5131201bc05b83b703f613e430e80db0a02140c6798aff03b61a5c34f86e50dc20d9c1e283c307760d1457c81990c6a0ecc9f193c10712367a1ddc98900de358c1c48da286cf4c744c4806f08c6101c3978d8e81b7262403781fb09f2036c69481db0d3e1b842818d97263e4d8c6d8400b87ba002a126c12d0581002e37c85290002022457f85030a022b7426d84d90ad608fc0fd84f9001608541099343049a4cd434b869b0d461ae47a3827304e30ba44c4424da70637da005c6f90a52000404488f9017208fc0fd81cf09f2154470a8cf303b61a5c34d86b90e7209cc31b800b262e085c565824c801714c40058546849b358c9ee40bba316167a044c089017608548d740bb8776022405d856926ee184419f856f1ed902ee1ee84f903f6140c67981db0d361ae434b86e50d520eec2b7861101120ccc26d85510e960edc2b4937706ce0e247b68217068a07740da8c2904e223dc26487250d62076c34f86651862028c05d824c9853099c9d393391aca36741c8822e86cf3484700837b06ce381a3a5c501066607ec26d84d90ad608fc138874b1597033c6d5474b8a02385a1ddc5030a02184404484db0aa20eec10a8213068a066c84593c307ba094c1e19377159618cc9a643bb8a061844044855107760f742b483c326ee18cc2b8874b0e5a3db4565c633068a3de40da83b311ee0f2e24184c2877713e42818cf303f6076c34d86b901120ccc26d84d91b523854828827106f608fc833856b06cf0f2c1d7421b86f6382a044d36d0ad20eec11f808903f613e426c93430a02140c10a821326fa0d9c99a86970d462b2c10d936d0ad20f747ad4acba6da15a41ee906886cf4db42b483bb047e2b2c1b4836718520784351869703b64e5401f8df298530f746ec4acba6da15a41ee8e068e03)) (q (ReplayFast.packedGroup 6 0x18749f6850b0c4a188c2b5852109c242dc2e3845506de0f3c07640eb842a03aa513d40f021d14de074843884ff0bc430886250c461864999861d03ae14dc049943509ee09fc6ce81a124b11e366c380cf1bf913e66d29433201503ae07580010aba50b42ba846120c60d4428f86190c2208f411a804903ae024c1d5916f286a17d427c91e1067e065c0cc819b04220c240338283005513e6a16846120c60d442a8861d16c6402c10882f1024a4fc2075d43101d6118484340eba85e03ac1ee83c507860edc23081fb280613e49ea939d19e6076c34b86e50f1a289c1c48d2506f63822513cd9f06f641823c6d0470712380a075d40301d6184419f82ed00020d0c0cb80ad046a367488083dd07860ea430c847f058a06d489583a7078a13742d284610876167c836878d1472289c5b4938b24c22cd25b4d3ff1ac51e3669d85471d1903ae3c681cd000202b405783dd078a0f242308b69058a08d4075821703ae00ac030943728052da63c681cd000202b405783dd078a0f24230823501d650e40eb802b28560bc259ac93f1726099c59a49b393ba0b744dc46ff8c6a0b744d98993136e02f437f4b6385c60b6c5b18b7116422da49768b7893a705fc21481788b6326ac4ce89c30b62274a363c27b0d8d4f4e01b93d28b7f42dc2df5449948e2e7c9d78b50a88f118c87e51cda39a0df219bc637066d03ae31286190c4608d40759434a88b3f8c14a8f22a887162414442d184ca0b42a20c6350c6e2dbaa1fc265038206ec4a94d9d8c320c24a1a4c2f9b3a30baa1ec0610a3150ee0e481bd0386255aa1cd0fd280541b682b8daf06f641b292cc21124b150de033942b042242c487e54358a6e08ca831cda5209e0dec8315433825e3a7aa18c501280550be2819402a85b144c1b85429a8522782a15c01d0032003c0f5812500cd50a64de82651339509e30e845928064ca427090b6a6470194991542593b650944dc4b6d946212245b6542584ca2662a11c61d27de115c9f5932300ca496410b476f82521dba2e3d3ed0b8d5086852887105c61eea512c30f06360c74512541f88c216fe30e84590b7e0d5c8b7541d807e4b22a0dc9b9036e28aa9fcc58927f115ae31286190c461844999940309b615aa9d0c5af169947ee9d086d095930c74564416583760c6c90691fb02c94e2e51b8a3f1496122c8484a4d949a099418d831d1439293618d831d1499146631286190c46184428c46ff8b5a1bfa96cc6190c22459c21385f48dff0d941df86ff0dfa1c4c39292d927155066048808f0365505e02f83748a3314640fc5415937e50444ab54138876110c2c3859ca81f10e4074810aa7f34fac21f4a21949e28848e18a48a7ef127c23c53e585c650429ebc0fd092e18bca0253cb8c3218442f991e10b12065c8a553c7a7fe13129e1c493239119ce33991f2a75f03ec0db862b0cf14ea608b82c2a707055c9c153a5893e49ba3a2c7450b854e36393818b0d02059a9c1c49f07e94dde8c587ac8b7f16fc22c536fa41616b4961535789061102976c1c30c5e48e275cc61d025243ac096932327d611626adcd5b04163ae291cc365099248e48db45b1817a16c2091c5af024548360dd93d68b2b0fe42ca4d5f8416357a8d7c49127051be616e86f8a0a303ec18d81b720a20cda554cacd1552098c47850518da21b5412b8687274919e608e86789ef31cc436b9248903b0d5c1a990bf103927fe18d830f13fd3dbe2cb86190c224dba7b6c62f25d9304631780fb092a5012557c11f155d2ade71b81fd1c7d16fe9e584568acf0ba460892488003159c000873526d6159c2df8a05a62e22aa39ad3c315ad16fe2b392bb026b070c9ff920a8003159c30880011ef223ec19f8611058a0bb48c1898b157a047457d937715fe12cc0e385590ace4ebc50780cb158e18441a181970269032e18a80ca826b283c4c58afb275e2af408e861906120c2c880822f0136120457a8489239100062b3800111ee41448d78567155a0ca49bb8af90aba261c308855105da04d48c58b490e6904d61768ab90b5e261c162937715f2157456d84b90ace2ab405b8329037e282c07d8987023a18643088343032e16fc33981348b7f1af432a8ab70559000600091ae88db18d49ae4001800218448c14001940a16fc000418d832e0d0a000c63509664ddc2b380010c3218444c488ab12ee1ebc3d88951282615740e380b722de0bb44bf846d07e2063439290b5231a2634241940e831b0ca42a8861d0dfa46dc0c683630caa045c22c45bf858a159c2df8f6f05da4ea22dfc1c3058a18d42df8f6d26ae0bb4906937d81f649b29abc2c50ace4d5c179855b0ab203ec0e180010c3247840cb937d280a463418a87290e4e095c3408137026a062c0b380cf11d64f949e3537d8c324d6e241912a9edb0b142b38f6d05da4ed455f4a058c22460c3088a05067d419e06790668d13125c34451b9821e118c7394a05a82a0bb41628a0511f6262c5738afb141e2af40e380fb09264e32502d41505da0b142b38619140a23dc556898714162ae40df80b7065203ec9fc811d0bfe04d433986bd0caa4cc409e8ab7828209e49be4a05858a18d455b8951140a27f40e193f6956f18d41628ab7130225e49ad8d1c956f0b1455b91b9241950562b393570002156c29354139ef6259aa08c62b037a16fa896c141062a) (ReplayFast.packedGroup 6 0x35c479f82011da93eb67d68fa306f635c2836d0bf08c116fe2c985bea0cf00ec69b4fab89f644626fbc37b1f55257e4af8df69edf18e48934eb988c64d842304e1585ae19e26fbd43b28352b165628a0c9b3b187428993ef285935960a18489262534a631d833a99e316b49d04c61a3764422617c1b723f9302e0e4863d237d2b161888ac497bf10a4231495fa87607040dd895e96f3118c1f984608d9303cc21f42ffa16a1b2417f4b7786f6380a5b8d33103160bf24e1c4ab0a5523264e1826f11912dbe25085f096d312449104b67a3f649225b2c45910d12d1e60593b0964f37dc0678d7e80d70b8c2d6811f00d528c60e18a30960b0b8c09a4a4d8eea42fa0e8c05303a128c6833816c94530b8c2e14a278c564272510d3ff1a3915ae16b93ae81d70004075823c82cb05942b549e5862a0c5c51849e185423a8a49bd2b7126e2d924e1c8c904c62d0249bc26316591b1e07d86c6924b249449b8265120926ee2438a289367072426445b1944e24ba0b2c16504de16c2493c1c309864e348e44923895644aa13fd3e1231903ae30880eb067e09fa48cc63526dd1ef613288c68dff039c058940a8b7f03cc20145599b0a0dec7fc427f81d6187413f81290aa216fc2ba855d0ab224643da84610f7a402c17186ff13652466075827f0b7e15642ba8919123b247449682e31165247616d82dd117d2466230900a8b7f027448a83cf0b7e03b43cfc2e3166516fe07583cf0a16148448a800101da0b8c0e1879f08c616fc5b4892a8b7f18643088da90162464c526416582ca2d1a168c5870832168213fc27f0aea42c407585bf201509fe85880eb0a1609fc16884629227099c50a48c996ee099c59140db80a6036a3dec9bb13c11ed602080788ab3142c28f85590aba3ae23cfd0fd0a410b461e780ed122a027459982d08b7f1184285851f0aba1e7c10b90e700824d0c03c801f003a16fa3cfc55d03aa4c8ca1e941e85a3142c0008915079e0b44290456b922615ac48c42d18c3218440589193124d09fe48a80ed0a4243f461782d105ae244c0b2c267160903ae162821501d6059428f827f05da1e7c30891830aba15d4285809d08c6118496c87b50f7a232450f89a716aa03ec037910c91932ccc4aa941113591ef600085af163616bc3089183013a15443de899913be270405b93b10eb21b2c1df836316dd1ef60df806f0f7a47cc05b91c08f6b157459386110002460c2ac8551068608d45b781b503ae4aac1a9836306ea45bc00d938328161ed44f289c313b22774317932c8f6b01bc51080fb1a711e7e16286112306027430c846312461e7c45788c9122e070ca08876326b624723cfc61123061ed43cf8f6f16cd1ed69da87b4924722fc98c88d50f5225143d3892302da45bc9e5894c9637071c9cb479f8f3e1e848b7427f82ca03ac000823504fe0d4c58d427f8a3e09fa58dc55908c2147c285861d16352dbe308861d046a0d0c04981970332367459ad10108b12c6e178812d217e4fac92c492781da249c58d892b1196244c977892e8b63098c585456b84ca23fa0b2c001016205921e4c36f00cd0596285852109c250c4994856b01d6084410a82c5013a059459a82ed16c6118c23083c90b622dc4a2482670f7b285c58493af167916c659987bc879316c4000806f015a02bc6d590b707920f140339391284d2cd61628915079e03b4599c63500de47140c893e282cb0b140b282ed16662d8c59a8b67928e22ec48b93af11a12cd65998b350f792d8e30c86110be52cd60e1863526e616bc464941112392cce2d8894911aa25149c7891a82cb0f3c48a82c50c32184407684632326059458d88cb282224ba58dca2704ca365c46940eb800202c40754a27922209944a549bb80de369249dc1bb16f10596481890d118e18ec07d8cf103160592493c903121a231c47f8911287e16bc18f8c609247246c46a8923023a03ec18a8d28920f26ec4938906879f0f3c49d49bb944e099c1318b66879f26ec13783ce944f2c6c1378b3292772d8c4a14927924e099449d49e1937a098c4ce49bb96de098c59c4915922a26ec5ba8263167d26ee850914e922b2cd44a447bd8c6a1ed40e384c90e521d4c9ae89a904ce263a3dac635114e4d3445745b193c2267413388be81db03b45ef88b304ca22b21e7c2671639048e2d6891481db26ec45e8263133503ae0758215058a142c000861d079e0bb4513851f0aea157405680af01da418c85e812327de171c20f8d6482470eac00080af217a0e842ae85750aa216c484383510aea142c30c841f0b8611e43ac871702463dbc4ec9082824715742ac916f0f821ef409187b49acb009c0ec940b1c2903b62ae80ed06e1289e28580010ad650bca18852109ba138405680af210e18741e285c7144d2dc64cc89db04ce22ea513c6190c220e741d483c50be2289c221906d1aca27621e7c2150a162dc428f85590aba0f3c285821516e215d42ae837120c60d4428f800104fe08d25bcc31b18c12dc6a1880eb058a186430885f3284a50a4a0a8a4d27092d8e485826512512cd6850892c81db184411a834301262cd2075c0eb0002184407680ad16c60bb459a834296c7142c10a851f0ab215741e7c2f1025a508a076c0eb00020f3c17680ad015e03b459ac61d032e066422a8235220236721e7c0eb0002073405680af01db)))) (q (q (q (ReplayFast.packedGroup 6 0x4ce2386ca2513ca288a369c32d065e33fc369928f18d51b4e6458295183d0bf625e91e685f7139426e8526855709ec39487250d7e1b0c17e82fb0316086415581dd04a91b461f793a485f3050417c43f7825a16ec87582c303ca0bd20a8c15107ee11ea345c6330da21b4c3a987470b8b4a2c2e245e9864e047434545438a8617a2209d18d08261c343934959939a260467c89591aaa273c3208b73139627244e386351a160b148f08199134a25bc45a81b9231a1ca43778919138a2724231807116360df42d393cc96e735544e78641134a25bc67c8959116a06e4319826d13920cfc16289c716e6463430392c2938f120c24489c70baa17d26aac9c9134a25bc45a8cf912b2125403f846300e236bc6d283a50a520e6c1d48d930ada36c46cf93411a49342e321833e935f175c89549a5939226bc17689a50b5e0b1458d88b4935f50fc4e788b519f225642cf83211a1626bc8e88995067e3e7432182671395342e67c8959062a27242e6920e99f333e44e645a389b213942d14cf9930222d40e591e11396462c4e78cf923a226bc685896f04da167c18b8f9c9a1706744d28d07862e2dc267cc1cb23c2272c4ca8ccd139133b60ff82011ad133866aa8f36999b099c2aa86391977449ca074ca5a03239e262cc4e909c21482626c4e309b6148261ec3c126b1309606780a2980313f45f593d297b34d9c34f4bbb804200440854b6b8382071445d46a596d636ec0b08de481bb074c042864680fb309406e807d194a0e9c67044cb897a12fca3a407d80fa1a945dd407d89fe00fc06e84bf19c20e741ee8ccd0ada3164683852f0a921cfc35081db196607ec03e8c3c81bb037465284cb09fe12fc67083dd0ada32945ec8d0707660d2497586dd189a1ce487940dd81ba2eec60081fb008a316403d81fd00b230f2600c0dd177630046528d0b250233e2638c213260d30065ec803709fe076c34f86e106ba132e203846319f103766858bd9006e073c62c820b019e132c65d834b0a0233b466680870d4a32940518c710cba191c06e927f180133b69758c4d186213f468344cb841631c401b84bd097e457461e8ced199a4bac6268241099533b604380cf006e028c332869f256e341a638c4bd097e013c02892f68d4b12f425f837b28ea32ea06ec0df01ba31c49718cec89970214a0a84cd09960876352821ca82b076c380869709a61aa410e47018e02076a5b8c2cd04f616bc2e68b710ea24ec25b8c6bd0d862dc2885d40f22165052a3ac50f06e1323e2c3841f0b35320e0aa947497df323c641840f17dd485e90b85eaa8fb140429046cf8bd61b3c19b547b89ba4dba90cc38d24314cae2c28587265551e60ab85e1061114ce2878532a8ef14042cd547582a200aa1fcc5d907f213dc1c9847887f30fe42d993eea7ef0e4c9fb40ff85ae03fa8dac157236917662ec85dd09ed51ce2ae86a6a8e312d425b84b3171551be25c84b709660e345be546d8d424f4aa35d4030a42143c1eb54698aba500aa33c50d0b6613daa32c63f0af1518e02291da8843012c21090bca8c31c8424d545f809242f2a2ec15b27b11516297945121821512a0bc3cd282d0e1e25c84b5070d516e0fd807ea8b305dc878545780b61ed2a2ac0930055514e04780950d4d514625c84b5289f14bc1c24387810e0e1aa26c15f0935512e25a84b701be0f9aa24c3870dca1c72a20c4af0bed50fe320833ea87b14bc1c54cb389fe32ca851d0a303f150e62db8456a853157c866942904a950de27184db0a4d50d600c80bf03ee4332a19c06d1c15162e2c7858b0c4d50ae2d986270b1e1162a14c0bf046103de07b8074a84f451c287941700ca43329edd3db04e5509628881f6a84716142c18626a43f08448b84c7d8c5e12442e6921f098131ee63e8c7b0365507e19d81910da2095c9205195838a4652a0dd29f21c20e228cad19501ad50561378d28a48306fc920540f8c72498a9f8c63324c61ca439587530e8e16f4945c6070ae529ae831893780924a2a132c26514d623841318a7a924b24dc49253ed8a2e189a9b9d3330a41400e9b985288a8f416c2a38db28ab3156480153e186f63ea2132d3e104de099446d53e194ca099c46e53cba41209642b4942ca79349d4015917f00b209629e1ca7d11c609bc54f47458e8a4e429dbc35506a20eca9d0c05f06e54e463198572a71f1404290938d89ca4a229c5c35506a20eb29b9c2170a2214829b7c4e50a414d862878520a6bb1394a0b534d881e3e82996c07b00aa016c1eb4f5b8aa63d6a991c37106ee017c3534fbd9f4a3ef42068e58a63318d49e45313895617da88ec63322394bbe058818098c3072463052ed8c3218342bc52df8a3a147c2e852d9842214a295bc20b27a52dce31c81bd25bd2dae0af81631c9d28ae5158b73091e2daa523cb93173e123c52351b78c6651026c7c2d71b1d146e2ab91b6849b16ec12641f58a3607d21f1c34f07c5496602d93b69edf3dbc6b151c9807a4b228e2c45908c104ce0e18132a2af004c8ab471f86ba126438f86dc9f3f3e7c71b51c1807a00fc71651bf8e7e152a7b4c52f0a623da28ddca5512ce0ba45304a5394a629744b3925314c1453e0de80fd278544360e191c8958b2b1456a4f4d841a08047a650a183ae08d26aac20d1aa940667fc840d20313e7e2068f289bef3e7c6fb8d6ea13b) (ReplayFast.packedGroup 6 0x7da35fc6bf110a222442a8843028618e4192876c8d7f03f4493467f837221f442d87c7110e12e405c83250282172434691fc8b930d4c1ab811d023e120642390bf111907de3e0872508b2169c34941e386a60d5c429887d10f61efc43b875d01fa21e49ca90bf108106363d0801f09ce0d4c1ab81e30f0606f40c687a50f1612043d5943f058a47840cd90cd042207dc85f879b12321ea2240d1d1098e1e4a0c6c7a90c72120c0f18783037a51fc3cb918d0e5a154c25c835306ae19fc3c98325031a1ccc2d785ad0f1e42fc3cd418d86aa0d5c2e485cd0b9e1eac3ce8641031a120233fd1d10f15078ea3f87970972120c1aa835703c61e3c19387a90c6a16bc8f187a50aa619dc39286930b924a6c3ce85cb095e1eaa33bc6350981078e3d4835306ae42fc3cd85ad0c6a06743c382e125861302065c12101964ca432191830f52078c3bf819d0f0e0bac1a98357217e1e6c08f87a10c6a00a41a880170f0619dc3cc810b08c210ea0f1c78f03c61ea4994918b0d6a1e0c3ce87a10c6a47840cd877f219a077436087c283c71e3c3d493290f421eac8f191e10f0606d40cd877f144e433439481dd0d7e078a065c1210cfe032a3b1c763113618e445047638c6618d444c467fa3c651fc1ee938a8683072c1a042ff9146218c4408897114a1f3c42685530c660c940a284b90172173c0df90de82d70844a1440cb8242009400b93b701661f84065811589be139c29340cb833a06e48e8809d28fe04540658853107a02e417f88630d6a05ac244885885ff12cc85a87310ff21ee442c81430bd105ae3dc876310bd032e8e8802909e2067414681b9098e0c540658489262a19fc34086c30e4e48dc8c686351095032e259816b019621320b5c6b5287e21143e282c5276a225208ac19d0372474404e885b108e045444e82ff02d619fc361827b22b50456014835506ae1ad4a0588910f8e03ec18a81148fc31f840ce87d71ecb1f943f585650f591f86a3f87e101724edc04e835306ae1f443f281c700e21eb4069866b04ae1bbc169912116d31f5c85f87e28ff30d541ab922908f2065c30683428fb7009427686190bae08c485746b586aa0d5c95e467d8972032e13d87ef0052005c3e7810b023a03ec16580cb1c9518a613d867c86fb19040c6914a85ff47440ce82ff0fb61f5c68387ea85ff125442d88471a0e226a139c35306ae16bc2d6883f217e21a2090c86d06aa0d44090879507660274a3f88650172520c6b38870843750544354121824212bc43a886d0f2a071c253886b0b9612b44338b69290a0ea4a438814827f02c440a412189061e5489a886d038e1f7c09090ff23aa18a443a948b2319048624188150fbe1e5443683a904360484067827310ea469c09f427389e200a426f8351002e0d5c25581130b42458c433413f89e2137c2f282ff10a208842ce8f64824344d44368795038e51fc43287df07961cac33687290dde095c24183a90436028404f856d01721ddc11f834706a60d5c06b87f903f609cc43886b50c6a0df4890836910d2191c85f813f107e0c9c090876c8ff321b43fc947f10ca0d4c1ab912110d242fc41f82d30f75086e3ef947f10ca1e5489a886d038e02e410d87f900e2034c336872b0985086ea3f8865038e15b405c823f06aa0d5c0fd88710c6a4f8c8c687270e561a0433691f904e61aec39f821b2912152a10dc35106a6086c702533d820a1a2289ac79510da071c89a87df291a4cf443a90b529171c9c340849506a20d541ab948b075d4cf6437863906a20d541d683af09061294255809d10d6219c0a1933ca91b51fc1ee548b813a52260b58851236a21ac1909314a26b071c437881506a20d54058913509060eca89ac0b10c720d441aa918d0e4e1d041d984af094e21d443585cb226a521e18b823904422142a42c81501620d441aa83aea90701bc3dd547f8ad251faa40c8510b9646d4435471186ca1c448d8547f86a60d5406383d8a8ab02c41d943d18aba0f42a0ac14d24514b9e1ed83d090870d4c1ab811d023e210a2fcc0c70bf1220e41c91829087210c85f8882822b39fc74384671d0503be973877501de045293fd1bb24fd4f3626a8548a7870f6c9cd53c1a0223c8c14d903aa74b273c71b82971dc911d6313847508054e7e86993588807162c201537b85ba4e129a0d3411531146e9cf851a95872b0c6838ab89eb306f42448f58a683237c1338a68a5ef50649e052b592d2099c4545139a2720d0a947c29b20854a2e51c810512c149fe52e8a5513ce365c531520b89b64ad28f3c8d304c628628ebc4a502292dd61658b0c84d74f0c5ba826d04d624b25bac94904d22dd28aecad726f62bfa5adc32116b54516536826711c5449e2dd82f2a1871904861511f83ae016c1a9804128a91d3e3a79127223d44e60cd8258a24f097c12e892aa23f24341348b1ea167157c0754f37847a024c11a4de583ea42cc35790eb22b911c60a184709aab358c8eb872899ff071c9054cf999f2236403988aa99f301c40378966991716ec89c4c6b9f160a6472e46ab8d561adc13a4c1f87824e6a5b9c1f7228a01748574a4d87820dd24e7c9cf14470a641508fd2939f3a2c14a8e66939b079412c467d823a19f46c7416b82820c640b549c98aba0dbc1eb49c7949a43aa238c1bd0912447c38d8470938b085480549a58482)) (q (ReplayFast.packedGroup 6 0xc8c194800b106d0a9e43e947f106d0a3636591a084e7217c8da88948437069c31341ff83fe08241018eba83ff3b540ff8f3e83ef052c18241d1896e12d41f6418d822a007c00b807882d313fc970413985423ab208ac35106aa04e482384e720b214bc26f85210ada04540fd8d931e0a059e01884fd17d6076a0a3c29f1d1904e61a9835109e2059c1aa8d9f0272137c27381471b65059e1a9837b09e20d54830803306a2137c2739071028f14842d0856d080e4b249ea413f886a0eca09cc033007e3532090c14703fa357a081c4ff03b5036628481d081af416c756840d211d035685f888e801b21b4090887501b21ad443580d7013a002c006886f10661e5406a8489027e1f7a06cc0d7013a00344378795001620cc24180d510d9003600680d7847a2052006c795031a04e4433856d013a0ea40b48865024221d443684a510d612d425787df028606e424180d7001620cc05b83290eee0d1c1a8835307961c94393872b0dfa1954340866d077e0ef40b380d306d20e0c06c810300d200348df9352831b04e4433812110ea035c00588330f2a02dc194835106a60d541ab86b5276e0eb4435886d07b612d40e3848510ca04fc3ef84c302861c9437e865523d60efc08b836516c904e609088750c7e1e5425586b5276e21ac04e886d038e04fc3ef8143091233542fa85d7062a2142090c121027105ae1ed8168824321b409087df0906121c10d413982421f7c0b581210fbe04fc436862f0f2a071c8c6872904ae1cc4392818d0dfa21b43ca81c7001620cc05b862f096604843ef81390652007c1a884e7002e0d4c1aa835701ae129c1d7869310d60f6c43283bd247221a485f81f9107e1eec03c91f30bd201bc153846b1ab90636436862f0f2a071c8c687250d62002c419886f0492469c40a416b827e4eda0b4c35306aa0f42090c12110d904e61aa83570b9a5202090c0d710e218ac139800b10660ca41aa8357096606f424a918d0e4a1cb439992772901035e005883306a60d542a885550aae21bc973886481971a0491f406b8d0244b2005c1210196035c005806b02720a8c0c6848328fe0d541ab816923a244ec8c59183058a1834308929b05fe05ac450889b10be2d748c08317055505ae68387b9276a216a0b4c4f1054600a4144918b105e20ac6838883102104e60c6806b0fd21f9431c87e523661eb2035d1e31ec9002e06b812101960634241800b00d61eb489d87b123a2478c3e381c702d204e44244169838e460439387410272213441e884b0b9a0c5c89e4139858a13c426f84ed09ce0d4c1ab90bf0f8224643e6406ba6ee002e005806b23161faa035c00b031a06fc241835306ae01ac85f819d23161f8c3e882e3023e01b409c82570e5213143f2406ba3161f5a005c18d28fe13c426f800b02d21674417806b033a2032035d159101a01ac03687f280d70d4c1aa8bbf1b46366c6a981cf068e206440e83b900d505a6415800ba3a2120c0c68169033a0d4c1ab90bf037e05ac42b87f710be047c2d6806d05be002c42d416b89e2137c8e8848302d216740ce915902d6229440283171b1505ae27884df005247441458483031a05a42ce8017033a45641a98357217e05ac3f782b7100e072c0bb8171022201b44e98d7482d70b8c24183170b9a18ac89e87650ea605ac92a87e282d73bfc6ff8177139d05a63eb884d107a072c18b833d108e0b149d9884a81af0484065818d090613c4014801702b606e40b580d723a207dc146828b02160adc193883d062e03ec0a085cd02d21a1c3b3913d10950c9e27881b928fe137c1a98357217e06748ac859d064e01b440287fb0fee1ff417184b901720c940a080fb155d0c9e00b815b0052042c278828b1c150ade27884df109a06748ac88070b3a50ca146c1f701ae47440c6947f005213c4151828d02b60adc440867d10c50ade0dc8483056e214c25c80b906420b2c169814310b2127c42d93d710a90b4e08e83270d1a48fa15bc1b909061b1a0fbc0d723a2063424181f70f6e06748ac87b902821f3c18c85cd0372056c278802909be005c145810b0f9a16743158e0b242e033c13fcc6b1db507de8e887cf0f720c645b887cc81af06340dc947f09e2137c27684e7103220bc25c80b901ae06744068825216a1cc40fb85e90f6107de1aa83570286050441091b51021035e0c6882f090613c426f84ed09ce09fc15b88250fe651fc40c80b9037242d4395866d03ee035a15bc18d0fe651fc40c80b9097206e427884df09da139c06788250c5e42d4394873104ae45649f482b7041247b440d849f1042050c2f4880d268a207215bc3531a920d9416993f484ff1fcca3f8819017220bc0dc84f109be13b427388250c5e09fc0fbc06d0f61078e3e291b50f7105ae09080cb03c606340b5943f058a51fc27884df09da139c41281f7033a20349f393b527d107de27384ed09be13c441288270372120c3f9826d09e2137c27684e71032209c9f487f3017248448c0416b9a1613c401484ed03ee0674144837d02d507de32083430abe0cc40cd819f0fb6433431382b709e9078e0908641287e0d0c0cd81e3219a084408a41e3824219041a18199287e0b148e880cb031a06e4241947f09e2137c27684e706a60d5c11e809d094a12ac33f84b303c602e435f87c50f9625643dc875d0b9e18e42a99181064a) (ReplayFast.packedGroup 6 0x504259802726760af440583538c5220a2013c7d30262009c0eb80151ebe37740b1815d1ec63904255810c862707640eb8131060e0d5c85088130f120e0c1318f5e83ef123c91f4131826207640eb81f7214220b41a98313063e0c140a587d283ef07dc1a9c35709e613840ea81d70b3a3e747a782411ed50d1e1ab81d903aa075c7b38f8104823d020fbc131102607dc098887306a60c843ee43138626204a169c5a7275107de1a887ec82af02c43ec413d80723102098c13d02620af4850880a827b1384279859d03b2009c0eb8015027a4e9408581f7244a0ef209ec48d09c213cc2ce813d06ae055c1338f9c82af076401381d7002a12043d38b710f220d1c0fb810a827b12843d18357016e07640eb84a10f92227c0df8d0710ba055c0fb830511261f9c09e84b5091e0c8416944a183b2009c00a91e302164e941a3448da14220b215ec1d903aa0bb415e82bb0c1e06641a24131a14204c21b4c1cb23e104c6098836900e21fc21b4c3690f0904c6234882d0c5e0d5c99d83570f1202dc098448183b2075c18b83210f2207dc3c04469a142208a03bc01d03aa00547658f3900ee08046b543bf901e0c543e943bd905a0c5c40743bb8c2247d21abc357066349d40eb81d50c32188c3088eb7066213849b943b99dbe3bbc1498e2c86270c4c40743838fa60c44407436980e201cc3bd4357a14220221aac0fb00da04da1a9c1d903ae07da1a8c1d723b90d1e0ec82d5939e3bfa0abc15705a9035606a9264864f112c9044323a47a439c02b80550ee10c36246849709262e5a17fc6a51bd10b560ec81d70bc20c32132c74f04c90ade31d9124855f18f463042ab842614920c6d1ff236105ae6768ce081ab42e4157406b83863852012c5d722cd007e31980fe802f047416b921523e5003603587268017002c231818c8017007c44d8351003e00942558355001a0ecc04e87a902d621fc2fe80d5001620ec05b83290f9a06fc17f8895096a0d4c1ab8017217e01bc42580d3023a19a433686550dfa1cac1de8469098505ae006816b0ec5003600f882b004a12ac06a800d003e0bfc44a835106aa248c2eb83b310be027405887eb062a464206ac01f0f521f3401282ff112a13c426f84ed09ce0c8c15b82ab27ce226c31e832710fe02e493182d51076450c06a87ea864f007c44d863d0f9a1ea40df947f1076132416ac01f0f52098c44d83330e621b5ca109108856f007c44d833328424e12155c01f061e217a06ac1430912035208ac0fb1ac9007e00f811505560adc9d687290ea60d4c1ab90bf0c6a2b2c037878e856f009400f835306ae045485f93290556494c0b5878f0c6a0d441aa884109560ecc05c809d27c50aae00f835306ae045485f877f09021edc1668b1a854f0b5458d411586d213b427382b709be13c43e0801f004a0d441ab8069275a1ca412b8461095610ec07a82e3026d007e15b8025111a1f1c1a98357217e211c16b811d05fe22443d081bf0ce61e8415384b505561af432a83272662051413c91a510b5005e00f801702290c9e3f282ab0f42050c1538654822b118403c811485ff128435a42b787760632139c2e3259d009601288a5031a1f3c23082e306a60d5c85f884d276a22720f1c31d05ba1b62012c1e3004a1f343e3848127621d64396862b28221eb41df87c50053121c260402583c60d1c27884df0b3a0d441ab8273004a0034193862b0706070c01483bf095a110407a82b7090e49c2014c62b00520d4400b835702160bfc22093b109064b1a1c1c2730fca0d1c1398025001a0c9c31581e306520efc27a8555070606241dc88910d2a4ec227ac1cb23c222621c1c025001a0d1c13983270c56078c27884df0b3a12b41a88357088203d41dc85c921ad0c9e3f581cb23c20e0c450889b077e22540e18487231a44a43d4402584e600940f184f109be167418e85670bd21faa139c1e309e2137c2ce8273001a18c427a427389e2137c2ce80170052056c08581e30642304407d8347047e09cc8be889b1cf2005c014815b021603ec0db82f3054618ac72e92b9156e0c9a139c321182203ec73c82ed11364ebc42341e386aa0d5c162942103c61f3489d889b0fd618bc0e18321092a03ec8c687270d02359418c827283c70b1417187c722761eb4190920f0b9a172c0f14347868e429400587b305c620ea1a3c4f109be16741a387cd1076002c31885ce8bd30efc44a889b090e4e021a3c02509e2137c2ce83470ace4da43e34567863a18ac1a883550ace13d40e0860305fe1b3c2419454868f002c41b800b0f6606342308445276a0d1a2e7d2490daa1cb427a87eb077e226c44a848722f513d60148351002e0d5c0ad905102164d5a240c4f109be13b4273835306ae16b42d787c1217e1eda012c4f109be13b427380250f624f9c3ea93e5104900961df802509e2137c2ce835506ae208481e903508ce12b48224025863a003401284ed001608bc19083170faa2044923860d169111ae2ab9238879709b488743bf894650521dcc35306ae16b42d78480870718b431588a0854f02e405b82a683c70d541ab81e286330c648bc40d5837a463439884b306a60d5c3b685e9023e0354425436988c204521a3c35306ae20c485f8834864f0d4c1ab87fd217e1fd217fc35306ae16b42d78b68856f0d4c1ab92b90cf2222c85f88448557))) (q (q (ReplayFast.packedGroup 6 0x71c03891cc8edb183c30e850d17811dae27685c68197032c393422987de4fda0a9c22902a6473c85747678a06149a3b2c06100ba06ca3b1c16f03651d767578ea708123a4a3a4d437046105e60e5814b02f119f62cd867d0b07160c2c285750aee189a33ed36f0b3501f603e867c8bc301f42f044f580fa13d2289c07d0a250c8e03e83228e6701f497b447580fa11d2201c07d08051bf603e942a8db301f492d46cf80fa50622c5c07d0b151b3603e94228d8f01f485146c180fa4cca35fc07d21f5163603e858c890301f424046b180fa4792352c07d21c5174e03e85d2877f01f41df45df80fa177a348c07d2195194603e90c68c4f01f431341b380fa06ca30fc0fd1c29184e03e816f219513c603e85e106e912f6004800501451266390849880b3016410991a2887315b46c4434ba1ee43d20a1c1431eb1067e4c48565157501f625e8439033e01f4280834b181a270c33c434b897a067c03e834b084e10d464682a117f90d2e2808439069614ac1508c6f26122fa20e9c08503a6013c278443988720a54352443984f24c3421c45a181da0404492443984f210e2278c651134912fe007921a887310e425f8c1288732fc49848c8c869716842c48c62835b10a499b41a78dca1c1495f419fa5f210e4309819f06960d1430f81ad058242c40d341b1816234820d3c1a7036206b40cf8c7a887310e428884f1042614840fd856d19fa2edc61081670a5e14c498844f1887245c2265c20b02cd10e62808438897f325414a8c7286970d2c25d84bda5f2340a21cc4f109061374281843889771444280924a86971a941a592f909e2101c61d8ca109fe30a401f86e30d421a440ed434b8696073c278842b086e2e242658c3b17fa33a465b805300760d3c06f84bb19924bac1d08c4b17aa02140af90688977132c65b84670d2212ec10a8bb718ae33741d38bd50b9e33f225dc4bd097612fc540836515151a460fe8c568d1b121c4f8434b897a12fc1a5947519810d2e34686a50d620d2c0e784f1080e120c6228d0f195a14247d58c290db64be421c857b0d2214bc2988c4e8d6313c4681842d180d1a9625e846118411a3607a86a525c61a32352c0f509e2120c25e846108791a5635081028c37235c467848711a113c68aa84f10a0214ac352810f0d2a2ff2278c6130c36120c2f886a50d6213c451e46b189760c3435884850916292a358c4bb061a29142488a3e89e31a9425d84f1146a28da278c4bb092a123c5c241c9839216b427846a58906067c0d384bb02fe02c435286b10d6a2ba42438ae08d6b12442428af68d63069c241819f02fe02c435884bd09762bac57883e115c51ac63528483033e069c0be92d302fe02c46448cd90d620e7466885e715f91ac625d8af08d5724cc24889408d4b120c30d86130be91a56637829918411a366038c73053230b221cc44325aa10e2343c2e316cd1a0e23485788cff27146d2467d8656190c2c5456784c609a453441278ace049c22946798a024c3a339c5d521b118a632e8c4083ef050c0fb462399160bc21bccc8b06f117f6133855525b517a631784c88bc3018c99045d9813614f411745d1818a00aa044c5870112452a2e7c0cf00622f6495b4353802a4c3c1a985c98c7e17d22b3c451246616cc14445618d564ce22abcf051a9a00cc79692c91e29149693783a32369144e1a385d30a4113de0df806f219e4e42155c511055513d628993ec89e30b745a387488017002c91543f980160fe2277c00b0bb113b6005946689cf002c64144e180164f2226fc00b25bd12a600591bc84fb002c13e44a180161582111c00b0445123600591368903002c9014469801645ba1dfc00b0ee50ef6005876a8707002c888435380161742092c00b02490d4600590b68057002c0154347801613da19cc4ad22810c4e18b9236861f43d4826421b834a086a11dc4dd04750a9e2d782a6860f07f467642f78baa2dba169c1c922150af601f8cb282db13cc0b64103807e040a154c63d1365092e06289c8848f190c87f424583922daa121c00b047e0d5c8bf423b89ca4fe2103c48f270d0756171940c81530b34054419585ba24ea0b6c5b50edd055e16d905082630c846084117836e05b203bc63524b9009e18789e4804705ac7598ec9040e350a00acc5902ae01dc013813106ae0ca40ec81d5095e0d440ca846923d612d40a28789016e071c1898015013a008c40b855723f21a0c33481170d621b0c161824b220e0aa4405402398b2472c09840158262009c2578c590c7e12a42fb84e1004613bc00a818104760e5c1ed9201076908ee0138131095e060427080150bee48041d9407782ae0c3c03b4195826218fc01383510952207a03bc19500ed055e0ec81d702620c1c407802702b607640eb8131060e055c11d41958262462c0134077804e0d444094027a142009c0ec81d702620c1c1ab81d50486203c3e98823028206f416983471e720bdc123824504f6202c0ca8813057a01dc3f842d383b2075c0988307077d06562598357065207640ea863d06721b54366819505a61a4a121c357004e090c0ec81d702620c1c40787d3104605040de84b30f120c4e0ec81d702620c1c40783570652098c99d8813057a202c1a987ae804f07640eb8131060e0d5c1948023002a0c4c320834321421e2405981b50f5e203c3e98823016e) (ReplayFast.packedGroup 6 0x1f0482a4843841235c2420cd7f04163bba41fc46116f242fa254d407095120f67fa8d8106f63ff241dd0b120151fc64ee89b10fe2277a41bcee71f1a082c6bc4283802a0a0c1854835a53e47a487a456184821582408ce65102120ce59e8b091676341c58948318b3211a2141c22705060c22013c02716b520be1a8845480cf0d442258066905b137c313482ba6d64d1a414d39b0a1e09341b842fd85fa189a413d1fb03c5205e40b93fb15b10c1e0b58ec91a8a081475a416b82d60c1c10582091aad20964128f928fcb1f946b081fd1a9d1e3e090909c83ff07fc3c748259b02082c778482383760cea410c6351441207e3669288903b1754313481b855e2bea40cc6370c622c0a40bc31d0636284229fc6170a7d0b9640b8ad705ca262a40bc2e7269d205699381f524d20dc2409c48b15e120467428fd105323bea407ca8913d92036249849113f1166e366859a901700f46dc42d985be0b6417089bc90131d846b64807890a2912402c42b0b3d1ff6645846080f701ec05347fb809642f421983b080f7444c03d43038606189a3fcd39b19151fde4b682dd12e91fd62308f988fe700648a3422da86a08b23f8cd07134d1fbe01e8e248fdb16ec23047a38f463a8a03ec32b00fa1b3422042b583520ad412c47eb8b6a0b0a3f4c63522d6498a3f3c1cb233d1f3e3e782e316e91f3e3e7899c8fcb082c1028ebc8fc718d43158b9e8fc3040408289528fbf13fc7d58f348fbb1404366859c8fb70b344aa443f8d9a162c21f47d99a4a2ddc70447bf973212542438a408bbf0cb431385df0f7d1f5e31081ab08ad14fe29f84ec8fab3fdc6c1837b20011f4624a89ba8f9f0b344c747b988c21ee423147cd8b1645223e5ca392516272a3e4d2af05111f1e2da862689c3006427047c580de2382093d101024d1f06207875c8f7f176c1a344e1801e138217ec2fd0b6e0d1a3ddcfd905323a423bdc77b1e5d1ee622684408f6f101c231840301ad1aae3558485090e24e22cac1c3116513be27785948b7312ac1d945b58b7216d41a345398a72189a099c13327251ece0678dd68f630f6c1ba47afa1d611823d6c4df0be9032668d8df306f637d204bc09701911eae12684608f3b10941d8479796f24712270c01b09c11e460d1819b02f90fee1fd84b08a4b024c29e913f0a4a0e5a283d22707b913a60539227087b084c03f428385060d1a202cd0b0a410f4e073802a86a7179c7ce422b80aa0f4a0b6c16d02020414453416d916a03ec46640d189de11da053c4e9014e0b146858c7109d201143c880d101ea31c4053879d00fe13a400a851d058a49e428180450a0e0e941cc857521ce01e485880570036093409482bb02da118430b83470a7e08ac20283530879141e63880a7058a140c02290e70f4e42c2274c3dd0a061484286850709d2138ca17807f03f61e7463880d10f2e49e2273c4e708f91e5e02290e700f21e5c026801b210a3edc7ab8f1d001613f401d822f1eea1c022a6c54d08c111e627784788f4b0a7c797479d814e034411e83a70f4a1e723d3c015024a0b043d387a98c1e18742bc47a5847a0e9c05387a501a11e9e3b6805700f11e9693c842b0f470a7c791479d853e3c723cbc045082e118492c80788edb0b0428685208ecf179c845456f9216097449440a7a64a4d6405381fb24a2015c3b38461014e31c43c7454d8eda1162053cc71014e0e642a6901087eb4ba48af926f07ea4a9c29081a3219915360228c150732402a1f1c15f09fa4f62053c0d124f2101c9ac80450a9a15bc60a841f20160e9c8038ef11bf2021c01d80a7202e408406f815f034e4fca053c0870076073c27e852f27a61a5c34f86e50cca50f4053815f1ffe3d2c80a80530a120f8a2b7cef320224024811803b074e37ec812808727a6057c94c454d88620e9480840d1808a49e403f821501a2153473c8c151ce515362168437203d081e37286a1287a000c0ed40d18f4a1e8c93c879d086e10b43cb807f03f6426421b842d0536034401b87a681a314bc27e81db0d2e1a7c34d86e50f4e199439c808718024a7c2a6943d014e15bc06882068f4f387c1d390868f4b49e43ce8437085a41ec1cc90868f4749e43ce8437085a3cba3cec79700fe084c0fd9359008a1e741d383a507321e8c71b8c151c611e8e3d18e9d182a3a623d1c7a31b9230546e247a38f4613f43d287a08f47021c01b81db0d2e1a7c34d86a30dca199439c8799014e1e9c29790f5287a1534133848f0f451e9e75887a5982a3aaa3d1ce95258238f23d0c4fd1d610fae26a852d07d611941cb479d9d3e1e7493c44cd88ce13342678c09218a0f92004c6e50e0a50f400483e68f3b10ac751479b86a2114a3ccc037253d1e5e93c80450f2e1e642168fc48f3339743cbcc15086e395a3cac52f18011e4e29790e88f23433402a80788f1f3e4c77881fd1e911d9e93c85030ece149c20b850d08b11e2e953926f25d11e262c6828888ef14e41cb421b88ee086a3c3c5e70a951e168068fed0bce403a23fc4ef08fd1e0e76a8e5705323e1a3c0c775232e44523bfc2a11cb91dee75682991fcd11ee23d829f0522398a23dce7105323f2a1cac39508f5148e74f8f1d05323f8203dc5030a460114996839907b2031403d45238aba148a3b3d4390ecd1dde0168c248ee7361c1bd90308ee303041ee476f8c6a)) (q (ReplayFast.packedGroup 6 0x2c02157c2af15f104265818abf0aca2bf2083c109020e00aa49cc939092a12245cd4b2793f6099c5064af78f9e4eec13393be95c328045058a0d05a6231255bc00104aa3482557c8f715f209bc5694a8b91ee09bc57c48678386219a254c1e5049907b634781ed0c3a12a248fc267123d2a2654488891dfe0a7471b4a899fde212e4258ef291130a7c14d8e8a8273410c09c8f2e8b2722243ba44a18b2603cc250491384de244a250c0c109421a9a128c1e704a124d60f382228d571aac49a4a8381d21e6a540c41b20d916a600985a88b1f163c2284a7381820f5a196c5af023a436a142c32d0509278681481691df1252e91a930303960ce2464cfaf27c235ca21fc6d3087d205664588148b6323242d8411182220602357c6af1295030e9e580c3018e0dca121c3bd235a090a1b7c36f08c5252e4f0939b09b24f121ddc1731295094e12983bb04a9296610281fd1a95294e0b081631b8514de29b844286f312fc9798378947b203440742438486094a128c251044524d651e8934927324e45d04a4b81521ca251bc26d146d29160de84c894832a8c54d849513ed28f64a3848b127d28e67dc8e13019e369a51bca1904be27d22e0c6350b8128d6136825f167105fe7de840b2699044608880e502fd289e019803d1a59228608488a0944b0a5c4328ec693c31abc9cd83bd26ba094a3f5d20b0fd60bc2386c243215d009e3868a25004d0dbe230841b06de11622e8c9e10881030606085d09443274c9798175a88a40ea0b8c17502e206ca2c8c2a11d250b0e91a85a50b22491a092c1250585279679989e51e1527c62c5914c8fc7425c3f1905a901f203c54142fd8c1e0bf24f6ca4b091628fa17ec6170c3a0bf24efc9df208927962048f2893c3440416a49df9e660a547f449dda0863f9c14a8f2e93a740ec4f08f2293974ee459047858f0a0b2c1718abc910f125c4f944f589ea006400d888693933e346bc80cf1be1271631a93550c6a16f22f0c42f251113c62f081b309e2030401547ad8c7e1eb24e1d0ef0a9526f600993749377039c36c47ad802a1eb2499c4df21f111d622684749137109c49942cf931a0b3c56c43078602226a095c12b060d26ce29784ca92db01bc4b64303842e0c0a492c06f1acd0c0e685830314e209342308924935701bc4ec496b9a2a090468b478592f20b344c543c99b26033c7014303860608f44b54303842e0c0a183c0c507910c0e3c2943712d626ac231840708c215d42bb8d0b0ada02c41ed839d015a073418383031af6360c6be941d1a890c0e2b68235195226cc3ea850f284e113c2788303046526ce4d98ee9113a3fc24d9c4fb00660d7496486e30d2a3bb23c2d00b0ada118c203900f1fe635fc019872f25921b74802873907461e142a5431f91ba230c18f88e4936322ac47d88f70aca23a22b0c0cf0ac125ae4d58461049a085c183896a9357085c49249a780724a92298c531254925ae67c8a5292b34de4476494b820e05bc2f0802a927706e445d4867838e06f445342c98592219a49cc48f172922a629e809b01a20bf2346c4950d1916662cb8599068d228e45188a892671b34a3b49278a0645c2492c83d119f342c16c48a585c62a1a41ec87d21fa149c287883d20160e9c11e47738ee640aa451c96d04c625a2107ca7d04c629b2104c209041e352a450c1070445227e281927c913b14bc0b3489b8a76178a43dc87b203d04fe21b813e9133143c1ec488387b64c72421d0ad1f3920964128843104a083c441489788ce02320b5ced11ade08347c8402380460c1c0b58d40912b2c9c7c848938d820d1a160c5b5058122462b488908f634b943d84891818e096a447c51116e522362818d889117004485e4889a32e16fa443c1590bc1221624f921883830704694486790ce25d4166896a90cf0b8c43348839ae2083476a48819e9a3bca43fc48f127d21f642e8cf91b01210e4218d4c90bb217416f82e1131521ee9478f2e90f349bc880947885930b7c17082c8867734a419d91b71739201e1868491100d21d643a8e8c90ef0a647e748759e0a0a647ea42af855e2b5227ac4f506ed21ce7cf8f0a90e33c2c14a8fda85ab4e9416a44f5a25e13d2437c5d5124521b626c9184908b4cfc86691748ebb4244422875c90d739442048e5490d316243c142c9859226aa433c2df059629ca432c2a105323e0242eca6105c6259a40ed2b512e514e6320881c8a6b14d429c47f781f604da239c47307fd145609b81c30a290b6616c87f705b60b8c53e46c981ce1b223ebc03f10b91f1e3eb82fc865f0cbc3e348639c360574754485f8d5e44fc2fc480b8072202a42ec037007637023f1c409211d1c8e3f1872284c32174130826d122121764a5825f16811f8e3f1826104da243a3f1cb3f04be2522391d145153d123624682588ca716d4254461f9dba38ac14b8ef4811b1c8c329808c8bbb06dc30f44eb8c563852044c41d0111002e93a800a847713ac11d43bd86620ef21cac6330fc508a62ee822882ab05541ca4153817e054a42dc6351a392166190933c90af00dc9ed485585be4ef22a1c6330a85214e18b8c7c84fb076413e485188324a5a426cacd14b209a4478484b854239e2172c2e523750a0e04992ab0056053e0a782829093394476682991f051e8e3d19010908f050491f42bf857e501c09248458816) (ReplayFast.packedGroup 6 0x1b4a409ccbd0da51ad635a881315f928aea1885010b0e11a2144d15705110b0e0a582c306091f463e88a2a978303ec9d34755a3561d5217ec2fd08a12efe000800a974314440114b278a0a10aca2f488d84222232565c50f28f9196621584628c8f14a48b88302839f029ca3491db002a010c2d48a72800f001c7f140f7869a00ec0e780870f32197432f86470cb203da003c0071f151c06287913309ba1482097c4fd06960af2003cfeb1dca04bc7a18b271fb60af434d873903fa2b2c1ce839b1bde3fa45d0854b16fa134c00381631fa5001e15e869f0cca00fc27f81fd014a477c13380070e012b2e772812f1e862c9c7ed82bd0d361ce47ef90c915960ea47f48ba18bce3f4a565cee5025e3d0c15e869b0e7213fc7ef90f50d3e199434b86e50d4607f46f78acb0b9e0e241338d77076e4b049ac8fdc964f04bc7a18ee503fa0e9c1cc83a51bde3fac7ef8fe915c34f4c27e852f010e27ec34b8b7d0dca4932097cf8b15c237bc21e812f1aed2b2e6f78acb1dc92b867f58ae11fb60e9c7f14ae195c208448554ae195c23b9401f84fd1f16082c0ed869b0a521ce42b690f51fbe0e747f1412f825e3faa565c7991fbd04be0678ee5041600c427e85cf256e4f647ef869f0d36056c32d86650dc21ae4051800700ea04bc7e68211164e08fc13a856d25b104be7728031025e399c08784070e5e2b2c7ed4b2783ea3f741bd8fdb07323f8a570c07f1aed2b2e44f842d1fcd1a9625f8055001e06940b986a494b3057c4fd4a298c8218fc99f477f9f3a1dfc76d4a11a2ae0a12507c501084e224ca3b4a0b885e4cda4e5c087219247a48ef46b393960b7416d899c84931acc12448938bde17b43668892940f4bb48b34a038a96396a2c8c591205d28068b889ff80fe0c0a420cfa910823f1a4fec829217d27ee01b92a12669279e62091e9181d26e616b89b88c17010c30548638302218c13949518a02189c26f859a918b489ca1347d3a3c614a22a8ca591e790efe1378a0284e725445058273142218bc9c987290ea628a45074273941609cc4f38a0f06570bac09a427384e6280450581c30656283c31a93ad0e521cac3a9866d159627f40ce88c5178227ea195ca0f0c820cac50581c30aa21f4c5df856505c627f448c88c5033a281c59390eb049a16ec26f851f0b1a0efa139ca0f05b6282c31e82a9270a1ca41398a0717420ccc2a885bb13fe1afc570427385521ca431e85ad04e5283603f8d7089ef02dc2aa826709ed280e0df806f0c6e0ba4a0f91948aa3254450588c50aa2280c50645518c7200042a88cba978302dc8e34a03941600042ae8a03141e231431a806f25f52efe17689510aca27f25dbc6350c5e2c0a5d0c0a913f92a7654e86391e8d2a7654c863315352a5e20d9282901721b4a3e40bba1aa10bc05d47d78fae202a10ec08504392a465ef83b4951f0b8c4f94a8d9f1e05a476449f9a8622d8a4f9cff502d23bc210ec509043927be7d481691db5221e809901a901f221c407468d8d1a27cc54e8a8d07de2a42346c68d092a122454783ef152d1a364f789f907de1a322f9c63f0bee17cc1d492ec949b15d440f45838a1e293225dd3251f463b5436984bb02d23edc2038fc5271e160c94444bb8f1e12ec7e24b9f881232025cdd3ff1bb1281639a92bb1736494c5024b9b954a2ad406a88e886db0db422b481583ea20525ccc63517311d162aa874490c72e6c92f886297373a146fe815f207d2e6631c8afe9713181c9cb479d8f3a0eba3dbcdd502be38d230ec61d0f6d206e40d8ad68f03110c220844b0f010d4e1a98fc8860f16341838626843b0904029821c8be316e433984770be1296652c8d5a96fb13f48ce93d2949f293c4fb4b7996f2124c2488a108fbf1f7c88c4b7995fa125c5054b5595f62b4c0ca8a0a949313b422c4a1f9aa60a546bb4a09a50a3eb223dc8771de90ee623d83b884b7482412d8891285926e65aa8a1f091e2d3a2caca09149109161228594925309144dc81bf1251048e2d781229523123c24a8a90927706dc49d4b7785661afa5bac5df13752db688182b328f10a06140834695a323a447d85af15a222aa4dcc2450b2a26e23e8c7d116d92b4647b92f111f52026568826315551d8640487611a8e07f46ac43f380420fcc4174127a466049a5b9c2951c95273600089cd1a412b0e56188fa90e321c48174ac3a4622bfa432cac315f516560e385948f13393c4328eca850b0a143c44a3d9f6a3f1c2338fbe908310247df47c791ea23dc24388fc8b1f13b42c787c6841312cc25b84b916f905ae0b582091081221e51e888715392dc612f8b2096df36ac70b80cf1f75053e010814f04652dae0df80d287930f247d14b699f8236bc0678e1a812f093c04b461385363fe20d2c1a50c2527b69218a88891b02c4a044331866212323e0c9ed09061f0229cc32b0a710f4e0ec83d28f6f183c3db43f58a020fd2578c62b0b790a0e0eb828280cf003c033453f8c3a14fa03ec64300f919f6280867c8c27065c30941d3805a074a413c2dd104d27b61ac90908f830d643e04807a59a201c4f64a4f952a122454d4a4995fa2bc42478a0a9487019410b41098212263249cc9391492293c2438a4296cf2b649a88b0096cb2a2498190aa8b4b2a242d290aa96bb219c2624b5b84ce2be25a3d1d10e452afe55988fd04ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a160d586ce8b1706ac2c5465183561b32314c1ab0d8d189e0d586c08b1b06ac2c6438383560e0a312c1ab0d2117e60d586508bb706ac31341b3835606ca2e9c26f181514ce0d5863f0baa1b02291c1ab002a43e42e98598861b201c930830d170e12545c244e9881e028a26ec1bf238d12061c685f8880b09a447e43d197124472182c93500150bfe176943e81bb03743144017837e005a152c1ab0c7e20b2101c1ab0f52005428e85030d4a10ac90285890b2e080a144c2ff0901080e0d58b790a4506be01381af102d04be06c8e7b025e0e9c740412f9c52036473d8e891b7e04bc69a80a700f60edc727823d03f6084c27493d31c761a5c35486e5134a0e24182412f9d0238a4097820b1c9d04be06c8e7b1296036473d8e891c522b841cc8e7e81b303641e8843d1a6903661e88d35264a393c71d83d11a6a39a41018e29057a1a5c35186250a6639f406c82a3054a397c202812f09ba1b4c14444059c9e38a415e86971cfa3a1473482030d46036415182a51cbe1434858833d08c2066459a412f9c9e38a415e869700a6142473482030d464b5c72285db047a101409745db9c9e39a41018e29057a1a5c35180d9054a397c1518a3722022df2097c12f1d1114ce1e88d351c76393c73482031c520af434b86a30c4a3a24299807f0a1e4d6412683b70d0a090472286d3080a176c097d36d0bb204bc73f46d38a3e2bda342c7cf1cd1176e7278e29057a1a6c39c869f0dc21a5c372803f07a234d47448235047a3cdc88f85db0a5a14f473f90c90e5e0e142458a468bb700541a382330bb6053a312ce3b047e489c96093591cf90f461e88e288c430c0c1324025804a1d221e8c3d101460dec28093611cf90f460d58e891c9e3a0410581030d361ce42b681690a96101c05185e50cf90c1672285d91cfd090e1108242843f157438d83d0835f088418281a30ea906ae10f8bb303ba18940d7868503564a3410b9463014e18561cc83d88357189430a85790da6087c0d586210a0614842878eb88d0b1b4c10f81ab0c42444c75c428f842a01ea10fc28f17c904f627f803903b61a7c37083490d361ce433286970d5230c410f813c8c1705a418cc4070c15087e0dc90f32672087c09e8c0f092e18b418c8685240d2f66058937e9047112c632463b8c76208a5eace7b16fb3a1c741840902d12de62bb85750fb920d60678834968b0ed41d983db25d12ba684b840b211d294e82d840f212d291e7438a3787523a024a5c3a51d0d24ee0c587270d0230ba247c48f1c5a00bc6a541d98b12076428086a58a26167200ec019003916de14786a489e713ec87a43f380260fca272c4f309c90c8e147832286db16dc1b647d786b21f5a494c245125122a60de893a812f017404b40b3808e02cc3b1c173051e1d8a3f5d30f0fd511d64a5876883af075c454433ba2120cea141c28326150eee02383ba80cf11d43e6401d803a019a277c1fb146d0d5616f83548943076425044e589ca13ba38dc50f264511be0e392670e36172c243846e945b129c05883689133140c44880a707322262510c0cf1c3d26e617a887c8f83043c54447a1825a118228bc45508a6145c1ba475d97760f4a2dac27316f22ba424a8ae2891f00c401d8d38845f3bbc0b48ff281473ab475180839c6e123c74e80a31d2616d469f80331d62020c1bd8e970a1e08bc6e483a91d5e1d743c9c1fb0a511d7629784fb03b605a434b869b0dca1ce4864875d0916112c1c283b706e108be75885b5045d123e2da8d3f01463a4c1bd8e970a1e307c1e08e3f06e208041cd844b0f8205a2051ce371d460e6474e83a51d5e3ac41d38dc9091e1e84051448f8b6a34fc281808303f608046c48e3e845f34fc2e78e5c8147021c9e987930a5e27ec2478b7c810716d469f8e5d13723724067802d1d6215b471b820b0f424adc34f869b0cca1ae413a823f099630c4051852d1c92020c11e822e937338dc2da8d3f1cba082c3d0803103b61a6c39c8eb10ada43d4751839d1d3916d675185b51d260e9c053807b0732372475883b703f63a741c48e3728da1bea2dac5b500fe07ec10982151c6e397471f8e79057a1a5c35189b91d2e4b0406c823f05462bda4dcc07f1c6e39741098e3f057a1a5c372805b187a4d643da8e9d076e37241c48eb08b6b10f42bb85751cba3ac44488e930b6a3a5c71f807f0a12014c2b68c0503f6085428e851f1c6e39e4081812f0d2e3a7435180d925ae0a9472480070b1a457a448c3db014d16d67588e5d0ada01fc61e8e3704263a740978e3e8b670a4400340d595b22acc06a88fc8517139400a85b524d21afc14541ad8b5206b2277c5b309dd1fce49c89b913b11b9e3f980d08a4b294c240c18104e5096e90488912742096a095c04702561b9a161c46102930d44524412b945a10b421483ad051e05cc0b780150156041c3b2804707760524240842f08361184540812b06a2149422c82c30b6628823dfc7bf148d07c688d81f10a3a07e2516ca2d008e00845a2810a96c3380457c4b45815628b614780152426041c0b781730eca011c1dd8323085a28b41818a8123c60bc2516c0152426041c147816f02e61d94191846102560f7243fc49510fd2266a0188990a410d4e1a98fc690272d8416b8b44834b068c0d242ef945a244c465428f97aa0a3c1778813000e0a546494bd5a526) (ReplayFast.packedGroup 6 0xdc1478bf9055610d424c8c69093716249444499990e0a5460e4431885e43949378b8a855702141ac83b4851f07440428039096a12cc671828f19be103c4dd872e851f00dc1478cd7083a07440428ce309f6161c01c8501252e17942f685ef0c4e0054643834702ba279c4e58c490a7a330a147c1d1010a1034a25864f0dbe0d246714085806e02141478505240a07441cc839f17f2315466f8ce302be10c415585210a52143c28881fb195e30d406d86ed0cae199c9608267014910c61cc8ce3073e337c2b682ab806e141425a84b30556126c24e8407081617941b5d29719ad0aae01b85050e3a1c84382873b0af6152c66b85e5191d0a3e04281d10556314c6678037240a2fdc66183a51996057c1478bad019e0294332869f256e306a147c037240a2fdc1478c1b053e31e2155c037240a0dac5fc83a50556300a1b5c03709720dac1d28431080e107c5078ceb28961c2437a83891a0910c601b83a5240a49ec1558bbd0e26316a1b5c03718aa0dac93d890486d700dc2038431141e337a155c037097212d4259838909321bdc5f08c230e42057c507849d021b101c2f2867c810b144c0e88085055630cc6288ca706d62eac60b8c3318a208140678ca7256e13f434b869f18621924332810d188d0dae64d8c3d192e036c37686a1182e07f49e942ab8a260eca042c1d10a2602143278c5119460ecc28880370a02149c01b8c9b194e307c64b82131756305c01686ad193e1a5c2f086490cfa17941b5408598a200dc28086630d3a1bac37b838719320214623810d0a22457c2c28ca7006e140464d86ad1756084c2a282aa8d5b4adc60b410d8a7a026c62880370a02328c64d8c3301b6325c2c18c3d0a1e0f04007801b1756457c1cb80cf0b0e4cac3af83f5021a2fca042c6ad18a2021461989a5194d0216042866318a210f43bb8baa8bc300dc217841917e615ec64e4581889e176a2bdc40b2895144e2898ca68a8b14042bb86270a4d144e0e885450a26305a2a2c39b1935144e64c849989720e2437287370df61a8433386090312064c2ff84fd27a61e641e590f487db106423141d1806e144c5e283ed240a2f2a070c58101c207421f6cbd3006e144c5e2842f179e19f42f283ed178e12d4259803f19022bdc36f849917ad0fb65ed8545179e00dc25a84b70af6161c2c48bd1179210240708bd707da0e6c3848ae9179915162898bc50bc200da289cbdb0a8a2f2c01e8513080e00dc39786db0e0a512c5e8841917a515162898407006e107c5e8944b0e121bd42a28bcd28a22f6a2a2c399179d144e5e780370a262f5c33e85e517b61c7c5e58399178e2f3427e85450ada4e3a38fc4b50966103c01e84fb0e3d2ba637a94508a272f3c28983a51795144e5748bcf006e10345e88bd30b0e140433e85ed0bde116c3138015089a144a574cae9179600f457bcbcf07362f343798bda95d30e945e74a798b6e48f2533c39d198d1bce3799450949b0e8c66144d3897212cc10483ef16f5036e25c84b701b50dae25c84b700a2082c1b584d31269283e04384b9096a51245074a4788960f041044a3788361172507c4b5096651324ddc6df02be5182482cbaf0e27021c1c390e10eed159e2b38a7904be2c7201bc0371a191a56a2890c109e500de61580370d2a32ac389837b197d1c4e3898bdd006e00c425c890519a60e24a0d86fb00e251b2482c0370d2a32ac2878d0119ca0f0460f839b06e2310c684844b040205a42048cf48e27339438986970dca51444824713806e00c427e8c5d0416076a34ac69517ba0e9c6724695806e33941cc8cd30b9e317201bcbc30e262f7401b84fd19ca181425c818f031217fc4dd8cab0d2a0e6c66983891a3e1bec37286670db64a7442c931e8d2b26ec655871319ca0ecc61e8cbf28b61a524ddc71317ba33941cc83a500f6334c684899583f62b82389cce50e260e9c655471399ca1c4c482c39d19a51c4e25c84b50a5e0e1437d86a128b6040a34ac4b9096e10f462180530a120dac34a86ec89934d7c785414b829605f2224c06f037e1ca439582570cda488a1abd0b30af10a965978995120a01bc0df89bb164a0d5c5958a3708c6283c31a84c925f6494c53387290e6242cc58387130dae112459492330b7620a415282ed1662078c58c49bb937628de5968b2f165624140e3899508c601bc6aa8363146e007c5949233160d28de48281c705c624624ddc3db1375283e5978b2b120a1dbc1b182a7160e01c40e38635132a118c17590dd24662ca24ddcb2b1376190c86849bb965e2c649bd8b190aba51944dd49f180b629ca4e7c31b04e526ee18e8b3092a31b5439682a8908f0c54423494b8c7e1b6249ac4fd233a076a44dced51f86379c7e08ae11f61224e10b887c905b273c779481f89fa3bca40bc273037606e4476480795d2028a3eec0fb025d06ae0d58b7883b306ac0ec41f1835607c23e6c1ab11251d960d58a0e85fb06ac17e4755835625423a4c1ab14990c1e0d583068e6706ac5ba43bb83560eea38dc1ab13e105c60d5817080cf06ac03346fd835626ea27ac1ab09e91b660d5881e8da706ac44d44f1835613c20ebc1ab03ad1b3e0d587cc8a6b06ac29a459b8356166a366c1ab0fb918760d5861c8d8f06ac3b2467d835619f2289c1ab0a251b060d58732880706ac20146a583561bf2348c1ab0db1)) (q (ReplayFast.packedGroup 6 0xedc001934327361d840ed4083864e317c79d81891ad901362b692911d9900b628785750aee00542b6850325260e9c448911303f6434c8a394752736509c0078019088a112c2278c15217a176c2ef840723b20134042808d0106021c297802d0cba1aa4372838b1efa4ce451e82411eb900b601687771ec100b60168c410eee057c72a408d9c32119c6f68ddb1bc209040464085810a346468b896b112e348a042cdad010714bc23384cd001243b2026c44b0a5e0d340268d4f1d8a3c9476b8ebd1c66374c06f81d2809b30040b38d26806f14043288346806b007428785770ada434c9a1939b006a0e9c8248d8d1ea23c0427e81890d361ce43c39026806b15d42bb90d328ea113c2ed844b228e0064026800f284e4e6c2879343003a00542b683b30a064a4c60a91130bbe07ec8ec8037010641dc7078f73006a0d3c06f815f01b900de6d08e0d1f663d542b08f70803b143c1b185750aee00541cc8583187a0f0460f801900be51d4a13801d089e176c29a876101a211dc28f926f073a08cc11b8cf914ae146c5284005806e021428080050a1e036c09f8b2719361484078816301c1036e06d8cfb000a036c66d850f006e140404285210ada1a5453340db81b6058c07740db81b6001401b85010a1e14842b6808519c6337c34a8a4c81b7036c002850f006e45840fd85010a42120c0778c5506ae05a431f840708120daa077c005006e1404287852101e203862bb8015000a143c01b8501010a12e425a84b3073a434c23c8b7e81b7001401b85010a1e14842b68085183a309c34a818e800b001460c8005010a32bc06d8005196a00dc28080e105a232c2070c005196a32bc04283a7192e00dc2808b9f0db61c1407780e117ea319c217852a81e3058c01b85870832112c4118a4707fa006c07891510b460dda09fc08519b60e9c64f40db875232e2031c0630036011c0b7817309e10016002815d193e02140c9839d000a036c37486f519f6514466340db800a0dec06d813e8327001466d4189806208040ed4005806e0fb40c4815d000a021401b8c9d06f62ec49358cef186e036c37486f528a20e74662418f873a306a0c4c037000a0fb466b415d800a00dc282808528be0e9c20f8cd6800b0214002815d074e336a0aec085000a012460a8036800b001401b8c9f03122fcc217815c83130624002944b0e0e192c06d8c33006e140490f8c77053e305a0c4c40702b9058e1d4808482bb00142318c9e800b0214002840902ba336c1d48cf682bb0014204840d06f6058c042815d0b5206220b1c085175e0ea45dc415d97f20ea45ff4005800a1b6c324870506f6036ca258162800b12d425b815d07ce0f9400284cf06b90626505803682bb1c1c325837b01b605740b1c13f01b600dc0b1926b197a2f8a0b1c37b070e2e8a0aec7070c96036c1bd803702ba2e9c280921f17520a7c5d2415d807a1c1c32580db087a1cbc61f413f976a10f461c40ef881a512a042c13f010a074425c84b509660aac0778a3f03120d6c2038163031e12c42f2819302ba2fdc68f8c02832712e46488d1f1909063e0b1808506b20eca0b1c18901de12d42598085051e0e6c09f8359055628fc0b18bee831312d425980ef055628fc25c8b7f027e0a3c04281d10c1206240c985ff170a0f6c49f8b93079605a40c781a102be2f820c7c08501de12d4259828f09722dfc49f8189032618242ff83db17260f2c0b4813f031e2f820d0c28f096a12cc25c80ef16fe0f04042839b096a12cc25b8b8b006e28ec5a78cb906f62ee49928b9513ae0b5c63f418f896a12cc15580ef147e07440ae815f170a02141ac86050bfe16e40c78b9723121d0a0c7c4b5096603bc25c8b7f051e074404280390c1206240c985ff07b624fc5c983cb0ae205a43798c1a81df03bc252849f034103be211856d055604fc147808503a212e425a84b709660f6c51983f9041203bc1a489a70db6135438283e517f6057c67540ef841212e425982ab08460a3c1ed8a3307f2058c2b6813f010a18140c781890bfe03bc5c18689092e103467540efa4de00dc2f2854b01de1cdc0828be70e0a03845fd4209884612e414783db0966082401b84d307de10c45c1863f0e9110c625c84b3055628cc302818f031217fc42c4423851e02141ac83dd071a0eca0b1c13f03a205740b18bfe87f304fc0e88c0302be3412155c28f006e0aac25784ad0cf90aae09f818083430a3c33e8036827f0684042835907660aac2528037027e19f4147413f834204fc01b42ab896a12cc25b8b8b006e213c0d081d1070e43946638ce70e160aaa1c3ccbd006d0aae6368387218a03820d0c1a1096612e41558b4b097212cc4e080f5096612e45c081890bfe3852155c3f9006e0aac65e923285570fe40d082ab0ff10bf69cd90be83430fe41478037096a12cc1e081a1071a213c85f8b4e834300dc0d0838d109d068614783c108620fe407a81a105fa118a0d0c4b5031217fc259845108a6185c0d0847d08690bf621880f5051e00dc25a81890bfe12cc211842f07f2439417e83c108a2114c30b81a108fa2d3c21acb951c2a275a17ec28f07ba0bf41fcd46f28e10bf600a8037085e108c218828f097212d425983db16fe08a428083f90a1e0bf2218c39b051d0aae147839b0556126c01b42ab806e4bd438584b5096e12cc2118430851f) (ReplayFast.packedGroup 6 0x14740fd80150ada03241d98107006e14b429a853d046e1fb43c280b2820f03249cd8577011e147c90f82130a3a42cc083801508c21ee42ef89c6820f0ecc8598461020e075c11b41078f0a1562064d0b30aee0324047851f243e2a22064c42712961b4a059c0c90faa3004775408f804e023c05980dd8256118a059c02708c6023c01392930a3e487c1098461085e10a41d980b3076a307c2ac40b38852106c1da83db13fa342c163408f804e4a4c28f921f0a3a07ec083846308c2101c685808f01662a32047c40703f602c40e680dd151a42cc04784bf03f1023e058804703ce088c0478234820f009c28f921f08c2342c11e80b1039a037485840f1872611e206ec04703d604b4875868507a502ce013823708c642cc01392930a3e1474214842f07660ed45a2915f0aee1634272846080c304ac02ec9bd213d009e02e80270a3e487c10981fb080e03c405980dd020e4c7460f8060820f23ec455840703f62a3a06ec1fb0ada01949cd89f3110649144ac40b381e2147c109921f004e14740fd8015240a1084219893301ba074423c87fb01260f6c9cd810701661f9c415410791ea26c4477906b21ca0d9447940dd809607741cc87a9263a22ac47d88f7250e2edc0e188e903ca07ac87280dd11ce23cc1c8846b11dd03c6013823c816726ac5b440939a4a367c6a68db115c236ba030d39d02d20f22013c061097e009a032cfad27aa4e740b48d931366411a013c0272412018428f921f04261474032809301570e741d090628127011c00a802b03f615b404981f9011e07c40cd919f216240746c08ef11ed2059a047c24f011e17e2049c047002a00ac07280e303ca037430790d30d82023e68581cc80cb0084030940a804f011c28f921f0a3a005404781990336009c0328093012a07c429f923321ca43ac41484a10aba15dc3994065808e005401580e90a2e20bc0c983db28e5009e047819700c2011c28f921f0426147400a801900ca4b943b585c70f361ea421083a9073a11fc29f884f044e24cc68580270ee5023e023851f243e14740d28047002a1b1c055808f01261a1409681f081571b1c1a883d3005606cc87580e90c52031c28b406182e605bc36380150156041c02ec89f042614740fd80150ada0aac85982bf0aee0f6c9cd805d050614b401b854680bb0afc030828f0426227c15590b30aee1c6c1ed939b273a147c90f851d03f600541ce847900ba05c407880ab0f5a02ca078c047113e0f4c90980f10ee619f485441718a3a147c00a839d08f215dc0fd80b101661b6449940b38cfa0c343f1816920ad018615f83db2736084c44f82ab2166147400a817105a2017600c801b00c2017489880b285a3011c91981f9265e2a0c01542bf8426227c15590b3002a1ea48319209273601940b89453008e20bc074802a85573edc9e18fac82e3227c10982ab1f6e418c1d783572736190c31f838d079a0ed424184b102e204b411e90b11dc22b42155c2130a3e14740fd80150ada15dc2ba83db27364f549ce84fd19e6076c34d87390a9214b42c78346851f15dc869939b075215d444f851f042607ec00a856d08b60a0c2a3852d0f9a166a141c7d927aa30049ce40ef997a084428e87a903b207ec00a856d0ffa0bc432192450af228ac9b28463080e10ac1d6835701de0fd442480170a6205a475f414f80d24a04992926b08c6101c213842f051e07ec685814f0506439c066879108c2433412682c7140a2a32141c14f051e4c94685851d08c610bc20c842724d64a0400a818105120ed41d9881721660aac2bb8eb7006e1cd495d85350b4e27120a7c28f047a010411a851d08c61064213926b2502005428082bf25da0eb429e83f5244e1574141814f13e10afe2318427051e1eb40d542b9a4b21ed2155c3b307ea0aa61ed83b4851f4a049928501140109064a5859e841f15dc36c4209a8623134a3d8764811316fc044420792261ef2102c20f04d22dc2100c20b040a388a0e9c2b30572085a0e8cef1203640746fc8ae1200d06864b182dd12ad064e276838f0a2d063e5678ad312322b5a046c0f12316489403f89b92316510407882f5244a0234000933f14521b64280842b140102368c580f105ea01fc91282d90119005e7c48ed90532396a002c005002d05fe002865482c7001434940f1827e03c48c58929244a20ac0b1833b0daa1cb4154881b0d162be20b1c82b12522b4c56a83d115ad04fe8c59225105603c48ae813f02bb2b4c09a897c827f4894078918b22ba20ac54593ff055103c625787ac81df03bc3f78ecc81df00fc01d8e5081c31e245128b731c4903761e982be81b7015c91e40d199f235ca046ccf91ad1021647b826914b9020e0bf886b1f79013682d8a5309d23aa201ac22909d900b631a88ab0386047416b85af005a00d4394804d11fa462c13980fb21ad013626284830546121c47a88791a0e23aa01ac635015100b6476863501521ca4154401d8a2e0dca004cd931b5e103c69d40038aee007401a852f005a000c7838fa50ada132c9cf8d948007007401a802d0a5e143c2ba85770ada000c869934328ea4e6c222844b0ec2013478184670106002439b85490a961f7c2f286cc810738bc65e89e4809b14bc27e84cb0a92364439b873f08ce081a001c52f009a1cdc39f86e50d423b3427e850f01063e842339153287a))) (q (q (ReplayFast.packedGroup 6 0x15dc1ed83710dce160206fc4e902d102960528074811f4d8c0b4407580ea000c0478f0901be026c3dd40df800601d482f408f800601d465e905e80eb019c00180570ada037c3ef8107011e3c2c6cc8f5300ea0622083c00301be1f7c033805703f615b40ac810700eb1a6c39c854b00ea41720acc0031e16037e033800300ae147c28e81fb002a15b43d688510b3e10bc06f84fd020e1a6c39c854b0a9214b41a3858902b205ec7eb8297205905ee2f3887682b32f542f38e8e820f076c9e780311a6d037e987861e80fb084403380030a3e00542ce807d0fd61e84178409b80ce1eb433c40758bce40ba033c00300ae07ec2b684630852109c033807501361f7c1d4839b1a26076c34f869b0cca1ce46cc830f1f4e381482580cf0f310296231840703f605a204dc07508c6109c203800303f600fc3ef8c7480eb118c2138edb00ce0e6c033800308c6109c3ef8429080e015c2b683a91a2601d41ae86e30cce026c6ea8f19255a354204dcd1325923c6a03acd471e123c0441a8dcc80cf000c231842700ce3c2c03384630852000c02b8075010f00c4833407580ce000c23184270fbe1054214840703f615b40ed86970d361c1439c905f0146415406f8461088a4f341f4406788c6101c0fd816900ce000c23184270fbe10a4203805703f615b42478f2125923c4c298807507463b0411f80d280eb0d741d186e31b9e1aec13a406788c6109c7dd40038a3e000c1ed806707561094445815880cf019c1d08b27014a015c04d909a80cf000c1ed817a80070294949835900ae147c28e81fb002a15b40d9819300ea15dc2ba83a70732000c0338d13010e353c69387951b41021e0438e591b8e3a6c2e78e32810f14740fd856d020e0d3429781f102ce13440eb8dd31e4a3c3c94f808701be01443304107802a15b483e8f17020e3eca0f8c52f21ea059c39e81d726ce374a03ac1930366029402b8075164e0e8404dcdb51f8e15b479984cb0a5e41f203ac193014a015c6d38057014a064c0d9929300ea451c0078c15211101d66898a39076207ec2b68fb91c263a8478f906509fa132c9e9805118624f6434b869f1eee1c1432d866525d2026c03a84bd01fa0fac3a5908083d7147c00a87550c7e4a5a0d9c0a508c610ac212909a832710942314067882e4bfc03340a588c606cc0528057085607c40c981f9074e07aa0fcc057014a10ac0f881931e4507c61d0839916dd064e21581b3014a4a4c28f851d03f615b40f885770aea0e9c0c98e21113a383a0f8c42b211610ac0d981fb0ada07c444e8fb483e3132c297907483674a4c02b81fb0ada19640d983a11b6e028c6a98da309fa0d2c9e741b38cb2015c6db80570cb234ac0fd8d5315c236ac1cc8da2814b196402b80a51b6e06cc02b80a50bce362a0ecc2c512520cda0d9c015090624cc0528359129a251c31a837f0de21cac9c988c0834f060c30d417b83b20ec2052c1b309064a4c28f851d03f600542b680a508c6101c215893302f607c40fc83570732028c0d38dd71366383a0d3c75f0cba199434f93d31e523c6c06f81a683f3118c215929303f6028c6f683e31db505ee00a848308c610ac49981b30a3e14740f8857708c60d7c21581b309064a4c1d8817b03b30e440ac417b8aee190c308860d002a120c499851f03b207e427381830c3605ec2a641f9803606d411b830501a5076624185770c86015ca13939b01a6085c11b82c50a4a23dc9c288ec814b06cc052406780ce1b3c201847f089a086a052c0a503f210ac59381d91bd507e6241851f0a3a00544998e2103e3120c00a83a108f2060c30d80b10f8d060e43f89410912251a052c4832526147c28e81fb002a15b404e818303e224cc7e480a302be029432f86b704ee060446a88d7104e23420f8d2930856076472d815f0816167c04688cc83b342cc1204183a5263c9c752909308560a640c181d91fc9064e00a856d019e3f24600852d032609fa0f5c7b31db5075e6e980cf1dad06ce20b846282b3434431f864300ae147c28e81b302b208dc0da81d704220bc400a87fd08c611843ce835f04960e3c140802a83af20ac44a41b591f623b447b882711f906ce868863f10090566949851f02b2489c90f87a282b3034c3ce846281a708f42ec405780ae1ea40a78213042a147c00a90e701a601043d3846308c20ae420d83f108d21c0c85891011059034e10a814f1512015c064d2931521015e2308463080e084c10a824d00ae15d42bb8891029e07ec06990b101922a32069c5a9049a1f9c3c281d680af08f423087b500ae00540a783a9126615d42d48041060a515c2bb88910426085428f851d0d4a0d1c05885a9049a0a143da85b700aa015c04e90e700d2005423187b9088208a42ef83df02b206cc0da882d0f9e4efc05b80d30cd219b438c872b03d607c43f98cff127107c6261881305c64f745ca41eb93b2130c3f840c9842a15dc0a78213216603243f385a908c209340ebd21d050a20b2064c215029e42cc0648a88832716341a340c980d248f402d84e108c62a045024009819200220b8c52d25490026059939b0aee42cc04782130a3a07ec00a856d073a4f549ce8065009a0024083c0370a5a132a064c3a9016702cc9cd85772166023c28f82130a3a07ec00a856d050614b41a380370b1a1dea059d39b0aee42cc28f921f0426) (ReplayFast.packedGroup 6 0x254055921300c6505c0b9838306ed013600a856d080e013404d809501560eec909404d8ada0e9c21b83a1210a3c740838da4801303bc026805106be00241ab863f2166147c28e8003002a07ec02b80b301ee029477085a928c629ca052c057000603bc0fd851d0a3e42cc026800906ae18fc02880b30f520d7c07b80a5073e420c02b813d09fa147c28e80ef03f6000c859804d00120d5c31f8051016603dc976888503064f641018e1e827b000c004908481ef029c6899085014e3b8400a856d09fa076c34d873921ea1524296834720e615b427e81db0d361ae413a823f0e7243cc34f8665073e420c07b875f27b2391c0c19383254d03de70f8ddf083e1e2a059c35f0f5215b41d080a5014e421427e907321ea14bc39f81670d424f3c69d40a5802a1a9c10f83f30181015e00180091e390146004804d080e147c28e800303f6014406a8f1d080e00542b681691c0630042968347047621d2028c0ef00120d5c31f804d0a3e000c0fd84070ada01441d1941280a3026c059813d264a3a3414f89f28013013420380ef2166147c28e8003002a15b40fd857707b6014421f8009068e14b402b83032686051c07b839d014a27ca07bc3b301ee457c7618f0d1d7608746e84147880e07ec1cd83a901ee04f60598f0481ef05a482c8c011b820a7c6f94057842a147c28e801501de42cc2bb8003009a014421f83470a5a101c2b681fb00ae0e7468980d501064a94782405780a2000c026821501de101c2b681fb013501461d28003074e005a026c0ef2166147c28e8003002a07ec02b857700a2137c2ed804d074a0904499404d80a2090402640d59e5a05a482c404d8aee15b4026867301aa187406b80f30ef501462bb80150ada19f402680f700a21f7c06b858b068e14b484c85490e7e1a8409e81031e5d04f670193d31e0901462b6804d07b6014207bc56d009a0f6c06a805191220e941cc90bd0126003c1ba8f2f020e3874755907920de033c02880f6820f059c297907a81ab15dc0418f2e809b517c1d4839d009a02cc82d405781de42cc28e80030f52015c06a821f028e04f206ac1fb0006147407790b30f520d5c31f805701aa147ca2f815902e20e8c1c686ab020d05c60b888f082b3147c06a945f013a015c07783570c8618fc3d490b30a3a000c0fd815902e22b344c08ae315ce0ba45994171816202bc0bd83a3071a0c3482b81691e55056628f80d528be015c07783570c7e1ea4859851d000605c40ac80af02f60e8c1c6830d020d05ee00a86a7075a087c09e83fb018105660b880d5013a015c07783570c8618fc85985b502b105c606a809d00ae03bc1ab86430c7e4bb485980b110c21ad40acc10707461a9c1ea80b50e6a4aec4929316820f147c06a945f01de1ea485980031d52415c026840d03d6423206ac05701de0d5c321863f0a3e000c0838e9f1dc201a41b08213075e489c1c0838d047a4aec5548809209e0354206846e820f015c07783570c7e42cc28f800302b20ebc3538361020d05660fd838d0d56421478e8e11210613f4a2e84b0820f000c07790b30f52056428f851d0ada07ec0d4845503d6041c9f5877a82b3015c07783570c7e147c28e8003043e0e34355815920c60e7c841415983f60ddc007801b217a0ffc0bd4057831207ec001851d02b20dc40538f1d210a13f42b681711a26076c34d873921ea41cc1cf8056831314740ac83710006418c28e815906e205c41da83af000607ec2d4847302f73c7474f904f20fe10340b4417181de0d5c321851f000629ac8739325042601043d3883a82b303bc3d490b30a3a000c9f7814783d6421a083c52d020d04f69f78455035251ca083d0851e3a300470840ef80063f142b680031f8607ec28e851f01de041c76a8de7002a30042968869068d041ea2f83a707564bb43d485231f8a4c3c3c140ef8006395c7e18fa31daa13fc001856d03f64f3c0b4869b080e3f1439c92b10b3d029605280b382d23c5479691c91c6102960a38f048137155c0b4904720b226cc6c94083802a15b40b48e0320b23004296803720b501f62cf87df01ea056c11e905b1c3e4264797813d13f63dfc2ec907a80cf019c03ac003004e085c25d92051f89019e00182151daa3e4c14d8f988013000c00440578006005e11e8862800707ec001806700ea05640838015002e026c0b48407010628ac120401780ae000c03e8303002e019c1da82a90165026e0ac809b00fb118c083821100ea000c0ac80170fae019c28e81fb002a15b4203841902d20ed415483b30aee15d40d583f5006e023411b852d04e64a943db8f30802f029400b8159020e01d402b851d002a15b4513807d013642cc120840701de041c28f815900fa06ac98783b881df05c42cc409b9d92389414e8eca80fb041c03e82410aea03ba03ec05700fa01d40ac8a271c4a041c04d8ec7002e13ec0338ed7081e0d7436d870508323b4c5f68ecf073a05ea03ec05700ea05645138017020e147400a856d2166090420392a50a5a166403e401782b2041c03a81fb0136005c8598241080e05a471a8ee3052e3bf20bdc0ef020d056665e8107814a3cd42b6800300ea029476d815921661f7c033817b0066062436e873909e63c6c78881071e4506261ae840713ca1174788417b80ae02946a9415980ae01d4052837b1aa5041e28f851d002a)) (q (ReplayFast.packedGroup 6 0x1bf4348877501ae1b2441290fd114a25ba017c02f1b0a409401283a52046207c77980f700a500be7798025005e0e9481183a70a0637ec0af839920124a74333873f204a207c57090f503f610e44404053873240241d38a591bf500960298e71004a0e9473540259cee014c7388025075236f2012c0d51a66516c04e80251c4e040c34b86e500a639c41ee83b707360e2473740258006342c726823d004903561ac811481a70c0411840539cee014c6998e4d1c4e037c6de8e710b9e03541cc8e6e80a701fc0868e6d1c9a037c6de8e751cee389c27e81fb04264cd45708e390d2e39bc02985090d46078496b823f01a6390a086ce771c4e037c6de8e751ce201fc61e81fb15c239ba06fc1211cea39dc7268e271cd600fc738839d1cde14bc06a8d33087a38e40fe816901be043449a412181462c9c739411f8a42000c29341159c4e035472641078a1e03ba07bc1fb00f50356735820b02d239cc1bd8e6d0a1e0354077d47d0006458206ac40708ba3292055c1cb029502960018544806f0b142e14027a802009c52f8967006e09cc0498a61026a297201bc02712ce03ec46c8a5d14c2217498d4027804e14a401280011a160bcc01b808596ee0df201bc001004a190c8f081970d62342c1798b6d03362d2403f8595230e00dc3c782b113b900de139800108c216ec2ed803706020ac485787e51ef643c407d80a4806f0b5487889de804f009c139852923c60092013c0270a520274042802519f200dc321809d21a6035456d80b901550356055819101722b7c175924e81572dac335825706a902164c588ab1ef606e44c38635010a25fc05c92630e5633e434c4027804e262c455897b130e3dec31a808512fe498c39487250dde1c644c388ab131633e43b782a722420d8c4bc8983246642fc9a483df130a12249ee408590be0d8c3b74027810a009c9228024806f23ec47588f705d600da013c015010a02ac175802711d623dc01bc635028200943218001026203ec18a917711fa5014478848911ea0bdc2ea85450af1009e0368027004a190c03f943701de1184893846304be000406a84ab0a7200dca1487e5155a1224555403788c650dc179807f000214449cd82b1006e2a0470540ef8002048428880371b65035617d82f300fe00048c380d502421e341588a1e81ab0beca1b82f302b6118c23091270bb6178c24f874b2692344417e850f06f1009e03f802310fa4e6c230807f004600044e38ba1111e50dc01340ab804a22a403f8643000223ec5638afb15be097c03680b9156202ac011834510fa066c88d913f10ba03ec4938d3317be0eca055c141064a0b14055811d023e2af457785bb02620c543fb8b030cea14e4340811515e902164c488f9245e0bac0368084815705fc97e4085a6322be2012c001002a45d499f80ab010a28a4a1b8025006e151428885d72851009606a933f010a45d40779425108a3adc05f802481df4cfc04291750002003c00c801b004a1c3206ac0d5010a03bc255846281ab021406a8001002a28a48ba943703de00dc2fb40ef80fe03540008015267e02ac0428a2922ea1a3c0f79437006e249c1ed91470a8d0356a1b933f22ea021404682731452005400094290bae1afc19785a70b760b948c980d5109a2d5441080ee810b0214569808515ae2b6408388ed038e0b945cd408581ee298c083808514c223640e280b31bb103de04280ef05ce03dc8d78107820e09cc09e8ad912fa23b45188ad2827b09cc172813d11fa365c042413d84d249fa083c2e5109a33e40838a5511b229844b38819010a47bc59980f5013a5022083c2e501de03dc0ae82690d0e22aa07bc40515b103be47d826915ad035652a88d914c2297452d81c5123102ce39886d703c502ae03f8cf905ca0bd46bf40a5840234b40fe8d2e8137000c1d3823d10f9024e00182c50fce0b62041c0030a0627fa03ec5ed0bde176a03ac1b705c6381a033c0031419018e2b3856f11bd015e8c385010c7e1a0a028cbc1129e04144b7404d800601fa013c22d0461002602a83d88007014402680030012009c28e81fb00ae019c4158075042a12ec859807d080e020c31f8062810706d4770857700c501f6001800900a2013402b8067004e20ac03a84bb216608540fd810f048204fc03e88c50a8d01d60fd8217063227ca016c02d11d1019e026823c80af013411e80090006227c0338015086610dc499804d00a206d402b85771dc24c9443d4057802a002444f8433086e24cc0018051009a06d403381fb21a60d5c05383991442024a028c04d000600240fd864300a20d5c02b821505da01d444f8433086e0e64049823d1c3e033c4d8407580ae085432180512166491402680090a3a000c0fd9183021e12fc203837501064e72031c56d01aa026c0418f05273a374401c8531118a176476140578006002401382170fce4872028c0670011013602686430012000c0338357073a0e9c023856d03f6460c087810b080e16a404d404d8012019c02680b1001201442d4940a80a3013405880ad0012011c00180270a3a00540fd821700a2101c02b83a70f520bc4981812480af0734023856d013602aca0b862480a34c14004404d8012147c28e8003002a15b40fd832300ea42cc026889f00a2026c02e813f02de05dc23f83ad0d6a083c84a8f2b020e36ba028c047002a) (ReplayFast.packedGroup 6 0x29b447185fd153e342c1628975154618bc04f4085801a06dc8e88156801b021408c8a7d001a298405081b702364b2c52789f70636463a08dc085153e238c6668a6c8233238c0068a610bae021454f91d114da44a49ad918081432d1c135400d836e27dc0de80a1150e124c53b8085153e238c0069180814329dc0db89f7010a2a740508a7d1246175418a8a95036a050a050c1b713ee0c4447180850ba62a7a042c08514fa18f44ba88e3036e0b6404fc1b524d902160db81b9149e342c16285e513ee06f440084c3013e1c9c34080a112ea0bcc423808514ed02860508b62819f18fc50385790143165c418409f92ea06dc4fb8a8701fa238c2b681bd10061ffc261910d038a1ca408c811b013e028412b864d026e1ce408780cf140506e62ea84a5225506de53081b714fa073c04681b9181506de0db8a9f011a2a8c47181c7039229b40588a2d152a08e493382190491073e0db826b0e4607260468aa323a229dc8c18611227648b44298a87114212320dcc1b914f90716249914f1276130a0dcc31d154506de54d88e323c629f40468aa30c62498c39886d7249225d20abc975154629f44fb86311482055a0dac97501f627da0d9c4bf017e1d720d5c7c512e5036614f829b01b105c64b182db145d051e1ee81068107020c05fc0470479020e013800302e23484021808303ca02fc10b408382e2009c001915d028e05cc02182f10106085c0ee854e82ff2d9c09d817282e305c4013804302fe085c0f28003287e2afc09d810c82e306ac3208043004e05fc0018047227609cc0b8878513920c8408441ab867e05fe0138003004e034e17682c502fd00b656180d31c0200b41338977034b159455240c1802a03041ee4193860614440778d84831f1124931413b83262c140c982e30c56009c47b81bf00de0cb486e8ab915d616ec096813b04e6069495d8aad031e2d6a0d2c02703124dc209dc8f700de064c171862b01f604ea0c9c027032606940d58abd033a2b0a0d5c2a302f506968ae819391f6064c1398a3115f5064e47d80270bca2bec5db91b324c62af439886d724922b5c0c7c2ed0fcd0626013800303070b1401380bf05da05fe069817b02fe23dc55c801f130d05fe0168b1b0b5e04d44bc417b91f62bec55e898b173246ca069caf9033e2bfa05fd15d155e0b140a380bf16ce0234139817301f62914936873111da1b5c18d81d88107020c47440bf8bca1914162817b004e000417889cd03ca0fdc2dd80bf04aa176c29d80d282f72abc0bd81c911e609bc576417b91da071c0c74173a71226220b8c8fb115623e447b81d511d1051e31b863315a9029e43680ee81072ad41378aba80f306949818308808b2d2413c8838802f20fc29b4009814e020c00b80450732002403c4083802e0f0c1d283a7010649e4216903f00fe41046fe9033132a3bea041c3a5047a00041444017802e01141d08082802f051c1cf9279002e10b40c092810bee0e3411e85952089057611e8288802f051c1cf815d002d05be013810680b7053c294400980b600220b3c3dd07220f62060c0c10c2905061098140820f041c7db415f886649f20aec5030096073a0acc5012005041e0ae8fbb085e10ac729810702b105767dd815d197a394a0aec5011da20a642958f8482b337dc7689325053e3e4206ac5fb237100be14e80a28037006c6c0843d201640747788f49005e3e4c0ff802701aa000c7fa82bd0d2e1b941ee83b713e6056480d8887081e407c012884f08ca0e34a27900682b3402c1d4839b1bf20e2480341478456495a017d00b1de200bc7fa90fd003636040a381030d361ce44f98407203a052c80390c90bca19f480f414b873a08f20a3c1fb03fe05060268d88805f006c6c0900b01aa07ec98381fe80373bc400d8ff5203a402c0178069104a040c34d87390d2e1b944f9839d075220f41bd90072036085c7fe852f21924e6c24583b70709006e00d802f80d200bc41e81fb01aa402a09fc50f023d00be80e8f931fea3bc46fc80690b9e0dec803883d20163ff4521858280370e9c8054013827a004c017901080273bcc00d942503f6004c0b48ff881e7140c08f4013880e511c09e8407004a004c85e80f2827b144407740f3a03203cc41641318a22047a090c48107b900f601f8a26807700f401d9398822b138c26d811e821b26244558977199a261a07bc3a7047a4a4c1d383a50006009c14440e9802a0b0a06fc627023d00761e3801c818f1684051409b8ed205d204bc2a10145019600a80450b520192041c22b00f10196281807b014e000c060946a8083010411e40538006014c321857705b2402a029c00300fe000c04180530a0248143234053800621f4041805321fe157c2b680971d6e379411b8927008e0ea41ce870d104a03a43f18064812f000c02990ff0136066c0d480c7012e467c15d8303004629c406ac3a7074a0e640e8409b8006433449387df22e221f4041805301aa026c87e40d5808e02c468581cd0c49026e11f856d01260b2416c84bf21d60ccc0618a09273a1f6441288568107014c3bd800300fe020c28080030c8d020e87f800300f6026a029c0030abe163402980d510fa0a14009801b284a020c121828681ab000c2af8a1080a7000c03f80030abe0054a1b805304b20c0c0d485030581014e001887d0abe45c4493850123a6)))) (q (q (q (ReplayFast.packedGroup 6 0x11844ed8a3b000a2d4202dc05b07da00640018acb002a08242809403022a19641d683dd07b201e60d4809e80b7118c2178107073a016c6dd829f1b95016e083839d1bc608f4068403b807638aa00cc65900b6005428080ef022a14a417d91710a161d94436850b0a1a14cc35f8b45255600648ea406793d6097c465405b80b6140429480790c8d015e02b86590035015e6bd815906b2064a008c01100ae156c0778a0680af5194008c00300ce03dc008805713fd006607b85f3029e015c181401180ce03dc001808d0a2203bc0dd8027002201fc3d888c88023019c001851101de03dc2ba863f07b619cc23184ab0be22d14008801900421c348d141bb837608dc033851101de03dc31f83db0ce64ba42dc846280cf005c03383a7000627fc03381bb8a2203bc2f94067847a000c01380668267120c4d74075838e4e4c03a8132837307a491341b79186237c24a88e483570c843ee413f8a0604fa0cfc8890991062e306833e8287099c0dc412187ae0e741ec40fd81fa048454289730202238454c862f10aa49b207ec121154202340878973150a27d407e800d10aa00941628aa1011a27d40908a85153225cc31a81ab23d904864b98a9902862a84090800d03160b8c4b9418b8316050c5508027153218bc470818f12e5062e4b989f50316003453d8a9902862a8418e8da88317072c0c5833914e9062e0a18aa1153223840e385cd062e48842438a2d1525050e0a1897283030c6c9bd414389562a640068a9d11c206ac931872904ae21543cf87f724da02744fa80f5030104869f2800c81ab0354177411b8aa618e438a40d5840e479a065d0a7162a098c49040c381061da203cc2350195005e00182f3002e015c00182fb230e01e415982d480f3032c11e80790aea08d40528115255615dc5b6801700ae000c17d9187060e0b5200bc0cb047a01e41d3805700060bec8c380a5017e0f6c1d481b505e64c0c087940b102a005a03cc0cb046a08f4052811525564bb40618143017e01e2061c05700060bec8c389d2814b04842bb80a50abe032c00182350442046c89c921f252a0b540658121046a08842bb855f023644e490f8003252a478c05282b5017e434ca1389dd08c242ec8938458814b030c02bc0cb00060bec02b8575022a18fc11e82350be61404052921f0bae03549554135847a04d411a4057802a015c5034135822a037c90f85d7244e4aaa065c0cb033d019e67c80668197000c01380cb01a2062c09a929300c22a42065c003004e034450386590195062e001818a833f4c94001802719f235c20c5d1e305e90486123811b80060bd206ad13905e9032e06580d50c7e17d407785d70006140490f811527be0bd431f808d22720d0c17992ab033208d44de811a81ab18fc28080d481971404061863f019603562f680de819708f41448cbd0975030e8c3800305f501ae035898880eb0644882406b824223e457c80351732063a01acaf9131200d456a82db018500d60358035227609ca035c027058a030c0db40359312035403a848915e6005424a8b01000214e403585d50c82464c01a8aed01f606f457f8b9905c64ae203ac07501962b540ad802715fe2e645ae872903160bb40548aba831750fc1908b0082430b8c57f40cb866a030a03ac0750316056c57f80cb16b901d60ad8aff16ba1ca412b807481ab048456a406b95ca07040138aff1732035416281bb15aa0bb44c48abb020201aa06acaff1312067c0e28ad505c644ec06a419f95fe009c0908ad5033a067a090caff04e2030e19981bb03822b94090827309122bcc0e2818301861b445629384838b0ccc6904121811a2c042438af31a4202345808027030623e406184a91576262403791c281872bb4061812123363fec1b28adc8383124c24881c104e506ee9c081bb269507060468b0083774e0404689ce83731f84152417d85c600320a6c1cb029a0da406e817c83630b140c740dd8162050c0da80dd00060e9c25d81b5030606c4176802c836b1f4c17a41438286041c05880268287023400180dd1016421a06ec0b101b904de92a8d3d098904d607086790efd00ae1e083b2801700ac0f3800a81a34c9409a800301a204d40018027264a32f467c8d431ad60a8469840d1804e034209ac157028604d45ef877e826b04d408a81b5261604dc14441b5a5b2141a0a1d47b230e050c0abc5290306034e0698d20828704d496c8015022a050c65e82090512141c9854143a626118a09ad2d9026a06d40a189f904a904d629482c5026a06d40ab41b786ce2b520dad2d9036a14a209ad2d90a5204d40dac0d3156d04d696c8529058a04d4581862d036a2ac42aa85730e9a1b5c0db82ed02f506de56b81c1131506d6913825311f62b7c96e8ad6826b4b6428382c5021a04d43a28aac828714a416281b5036e0bb40a1817a836f0b140468273036a06dc5538555102e3dbc56941b78c7606ec34582b70aaa2ac20dac529058a055e1b382ae8287023413985c30c661d643ab872d0e8e29142b98555155904de65e85f706a6263455988fd160613dc5804089864207da043c41d0111003e00781ec805f00bc425403f807e021a08dc4d905150466346880e814314043e6409f94921182042c0a3000e0a4c416400d953629840db89f7010a29dc00684c7154502160db800d02ae06dc0068a41010a) (ReplayFast.packedGroup 6 0x1b402c404d80ce003413288dd00220194026800515910136132801100ce0134038831f00e640dc18f83a5036e40fa039c0bd0ee50136026826480e3048c132406780460974038874f00ce0044497406780e21d3c011825d00ce013404988b3024600140398d8480cf01c4031807100460974459806727ca24b2038cd0b0a5101b69a088c327ca207202cc8e5287e2372011c0b300da008c487811f1a16240c1738d0b12060044488831d106e3b9c02c81fd1e89008e059807100da005c026802280e301b405980590232081408f807105c2015e02b8d84823f005c0364119802e342a036c0b300da28d4485406d80fe0464059826d133601b4052872305d618d4132811f04c2023427780fb062a14540998b14823f0464059826d13361c8c13293e50fa613ba08cc72301660cac45640b3801a29a40598119103a2c1400641198022478c4b48a6f27ca27a2059c11900ca299446d8a69001a02cc932411994ca29a4006808d030227a44f582631185019653f8a6f04c6239201fd25700aa2264032403d81ba06ca01dc03d007e00ea00ac2951cc1002e00a800a81e3005407840d9802a0492069c01514e5032e00a8350816b128c0a640a59b1600146c3409b853e04ba02ec0dd00b901ee2be857f02c501e62038c8080b713ec37d873f260100ce026805b0066000c0b58551014a14440f982b102e900ce04d8079000601ec019801902622c9c6858118813700cc05a811f00f2006400280d9003501e601989d2808f001478e4033824e08f406580d300f2001405a8047006604d439f86a102063c7c214809a826b15b4279854b01ee0e8c83a40cb828a01e684280d3016a01e41d1856d20e613cc39f86a102063c7203cd083006700cc07f8003006602d403d80cb026201e468593c1164e04660838053026901e600c89d28067120c2b68147006601e400c80f709d205a48e089c31e4101e69e081271a1600cc0a383590262120c0018005020e4bb402985c900c602c4a1d81b7101e10ec08c8079040900ce0a383590262120c0938003002a011c0198d0b02920014280810725da08d479b83ad00a6172429e8063017a4a9c058876b101a4acc4f0822f24de0cd43e84149a78200ce0a38483000615b400c807f01ee05240b48f211a9600cc4e14149890600642fb8003036a051c203880e828f000c0a3814900fe041c1058daa82930064026816a828f01340b580191e450516002908a823f047c78e40f781ee40ea09ac4f9114504c60018107047a009a093c00302dd037e308861901bd048e049801a823f0014791411b932603ec50a407585da510a037c06f00e903fe05a80d380964814069842d013503de3b3908881a7481484340cf8a0604c2065c0b503f601ec4938550818b02fc1e940bd80fe07d431040b992da237205ad053000a413a057c0cb1622247c0658b58814344ec20387c0813f0374a054099a87e4c3a04ac1a105c605c2020c019101650fc280811f0a22045462c80050036400c79b80410ca642c203cc5ad138900d6002801a8063060c98540198062140408f886d00f2001400b85290a02047c90f850f10da00c404a9227271a101c08a80150a16028400c8034812b0db40938c8b0332448c1784079a43e489c08f850b0a1e045411e8f37026a08d405781210c1a190411981a3018a0bc413e8308806b07ec06982730fea3f0476a816102d2395c9028fa2806300c401a805b8a02047c9c6886d002a033a018c0350a02047c9c6840710da179416280050a52051c0fd8157047a421433f8f1d006205a449a904f0a5e0e848394035802e0f7200cc501023e02344364005822a0fb400c800315960054280805b00f2001448a803508c101e607783ed0032000c288801504121404a0181150cb206e412c83dd034602641d6839723ae202a002c00500b600640018acb08c601e404a8907147609140b285af1389025603c80050c6a0064001805b28f616b493987e90eb21cb48c3808d01aa50ec0ca8d63125501e6230801900062b2c1f68501022a005401aca49033200640018078800b00d402d85010032000c08a80ef07da2b2c00a8005126206e41e784611492066403cd1231015001607785110032000c00a8501280604541f68acb000a01e412c40058032000c5658463012a2ce405b846113b6001451d80ff16a1025600c800300b62b2c231863304ce11844cc8a3b01fe2c2201ac01900062b2c077801504120fb432c83b707ba0eb408a83b5012a0e5c9a4926f0702016c231851128f6140404f8035016a03dc5248149035202bc2b18b60816b02d405c80bd0662242a07bc0190006005410483ed0cb20edc1ee83ad07022b2c08a83b5012a0e5c9a4850108c6016c04f8035023603dc00285bd0eb21c5c36591b123422e3208dcb51122e2d343199173275649ca07bc5af19e2046c55c40358c6a00d43f486070e2900d609189c501ee06f401a8bd911a5048e00a85af024623a408dc0af029103de31a85bd138a1d640c3828c813f005404f80f7129223ec48d863917b202bc46a8149148a063449e40f782362bfc5ab80af0e2205245c8409f802a2e744a28b5315f63d6c0578149171d016e00c800308c610bc00a820900b602740ae400581de143400c80031596118c00a82090a02500c3008395236e18cc31a89af0a72250c5af8b93028a)) (q (ReplayFast.packedGroup 6 0x1f43ba804512ca03b40f189b504e6474403940458062101c2cf803900de016c3948753017e01c4022407d80de016c3948753080e167c01880070526170a038c12d0b7603d4203846308ae421c02983c100e2129c2df877a80e303d420385930ef501be203859f006203d402f88c1114e01bc39886d703c622cc42988b1015605e41d489d280df23042488676807318d401c8045059a11b43ac872d00b6230424884c080b7071ca078dd900dd011645780f1135a03a4429807d134500e620393fc8063101c04a8031008a091426287290e621c3c3a986d7082202fc1ef803900b6078c9fe89a280b74ff44d64039812a0114203845f0b3e028c0878031048a1314394870f08220f7c31a841306b21f8c0bb805f0071011620380950b3e028c087805b008a117c45b88ab145a22e496893d0808b025402d88c10062101c2cf80a3021e18d403888af277e341c2d7846d011622c43a881850d7a01141564071880e1304394870f08220f7c9fe405b8062071c26287290ea602fc02d80f10e1e10441ef840727fa016c0e38031080e02542cf807101ed016e01881c7098a1ca43a980bf0142214c02d807d934225e4666807c80b700c40e384c50e521c3c20883df0c6a104c20380950b3e028c087805f020a05dc2318039a132387c8438039073641ec02d86672539028601881c7098a1ca4387841107be1d4c05f8407012a167c4d693fd13aa01c603882c50141041684b93fd08bd00c620380950b3e028c08784830922230403780e9137e00c44c640e985ba0b4a04ac05f01d2120c242808d114e03b44ae85d52256255c04a82d281d3017c31a84c10e521c3c2088753017e02341ef8407021e25549fe845f12b63aa41f084a512b9017e02f8407020a056c08784631d3d017e02f805280fb47444c7405f820a124c42d87290e1e10441ef8753017e101c0ad810f0146167c37c81bd278e45b417085a70b5a044403e80e90ad222bc08f805f27e104462318ea881d301f41e290bf12e20bfc4db40bf859a11b2056c5d7124501261338555233100c605881cb25de02fc0884027874e041c01380ad126e105c2818049027e04540744027818a140c0a48137026a04540188027077a0bb40164149874e001494987a2828f00fc2818146821b023486a9313021d03be07781e5047a01ac0ab8e01160a0432077c211026a144407785a4804f009c1088148828705340514059828605b2001c00300b1056600181588083000c0204031800600c2057c003015d03f600180fc80d7000c035415780062b0a0aac00302e500b6001802c8183000c0604065800601920a7c00302f50436001810c829b000c3e540c78006031a0a4c003156d051e0019002828b000c28341378006223209ac00328f504ce0018abe8263000c2d8412b80061912093c0030ed904960018d208247000c8ae41218006245208fc0032775046600188bc822f000c58f410b8006266a07bc00313a103c600189a881db000c4b040eb80062cfa072c0031219038e0018b1481ab000c59c40c98006286204ec003161501be00189e280cf000c5a0402f847a019c017877f000603d4139832100d6043c98988fd131a01bc57e402f80ba2d94041802e80cf000c11e808d00c2009c0008067227642a40178d211582039c041800b82a6002a033c23d00ba01863bf88431db6005c7e2405d8006055a029c00307b900ce001817e803f000c0419303097e008c09580330336014c90e81cd003e085c1ee87af0a324a8c09040338066014e041810b0b52003a019c083097e10a408580e501c61b042fc809d085e0f1c001803301da03541e781170b6245a43cb40338f2e183c1a1401f847a0274214841b085e00cc01182ed010611d41629313000610bc21489df0f7e069c49c89d904ce007c5998b0880670554033926f046608d2007c00f00663b42007c053047a516402982351e6e4a4c002805d022a0324110800f000a018402940c99e6e08d404192ab00c2118c20d926f08c2032c19e833f075a065c307860d072e0dbc1e9830880bb0174062c0030a51017602980b1000600142fb805d0b62014c041895f018a4b645b240c5800603b407a8217058a00f448a862b2572188c483405d800a014c02e821700c300f40ba405d846a020c128824f0bf202c40e6405380060014064812b00ba01840468177227603dc5b34033802e00144214017a64a004406e8061007a32f47ce8295000d00460088017000a041c001879300064a4c7d493d313de1a84464870110820e6c02d8fb4802f00146f640119f8600147e4400380060bec00891870066000c11e8017004e210a019c00300fe005c029803306061444077884280a7000c46780330006008c2af932f00a6156401380230d5e08840074033874e00ca029c00500a5003e00790aa817b19bc26e40b981ba02ce5dd921280af015c01a8ff880af00fc02b40938c66024c3a6875b0b89024e338867b09ba06449204073999a254a037c63900dd01c631a8136803b06a400e406d81ba427a033c4db00cd017e0758022803b017c00e406789c603c2032c77102cd018e3d28eac80b30f7407f835920c5013679b80c4801f2a244f68083001e0f4a011c023002e14a2011c0270046013412f826701fa342c131800d016e08f4031809d0172359a026c067001a01341998d0b2276) (ReplayFast.packedGroup 6 0xc459e81970c1a3e340d58309010612fc1e9402b809600ac0138051077e242a028c027167501160228b3c80972664013c027008900ae0158067004e0352015c0d5021618c40728f7924c50046008802a808b0114025402b80562662008c01100562cf401580510072003459d8aad05fe2c24046823504f6285c10c8d8f062a1b1417c402b8056009c02540118bca016c008805f2275016e02d8011142d017e01c800d05da20ca02dc0111676179401c800d10660156176803c80a3038c58b89011626071c0158b11015e0b741e8404b80222d0a01fc01913b9009e01c800d004e1acc17f87ce804f012c013803f0c6a00ac4c9808d023649b201fc03f01d618e44ce937d004d012e02583330242267431e80270d66063a025c08d004e012c0c08952809718f49d682e905a61cc404686d7241a0322022c02b004e004459180e900cd00ae008802b133e00440158635007200349d68729008a0bb40548b0e808b0044015913b143a00f607d82e3004900ae0158039001a00f4171808d04e603ec01282ed034900f64bb802b8c6a08d404682190056254c02f82a510de265c3e187250d8600f40568990807b0c548d4402b8072003404682ff0f9e18d4013937d0aca284a013c01100720034072890f122218cc013808d118e00ac39482ff015223fa015c0e5037a358a013c90f01ca18cc48182dd004e231c4a8920c804f00440468910802300444738011121e009c4818687000d009e003862f007a009c9f288c6804f00e4006802722760bb447f8a4b0989004601c800d038e00ac008804503962674025913b058a0bb4586811d1eda0a9405a8b3724ce1c94361831306722c5a025c01115610116008899d164203ac16d82d2802300ac01c800d008a004489d810b05da159404e4011808a179408b801126f50116a0787290ea600ac02286b30b8501162e182c5227500ae0158a1b160a254a015c045092a00ac8c084c70e4e1a040258ab1162e267404481ab166e06cca3c404b864212549f2923b00be265c152849f1f350116022802b805603aa022c321092a18bc8c087290e4e1d4c3a085eb0c062bc4518899c807f023450d403d892a121c4638a2d121100e60fd80c4806f21ec0078a8880632cf41908a16805b0b54880803080574f940854027838e070c00340258036003c012400d92d2236c07e8023001a0114049401780c6006a001c0170006051c010c0190271005e00b80270479005e0a380d100ba041a001c0cf252600fc01580030172224a001c0f30a1a03140fd850301be00ac09f815f00964a4c01f83590006489c00b80ff0042039c1cc80d9005a226a015c0370479007e01e823c802f0304069401180ce0c7408b400f8022020c007810d152e007c01c802b0312005c19f402b80d604cc09d93a2803f003c008810d0065005e9498011001e0004041860f17be11841da802b00ca032c22c400f847a005c0288011010602ec5b280c508c648740078211028a007a028c0dd2275005e008808300a2001400b80b116c9005e0628051002e085c077801080a300441788017003203140fd823d004e037401e809f001e43c408781cd10e20e742fb8407003e05440d7812b02d20fdc0288ef70149005e91e85b7047900460028017035a003c1d480111db5005e02a9293000a3b6c00b805b108228dc0374055800a4c9403f821301b648f43d580551f2a48743b1913b06a608f404682ce80df001494988c880b73e546b98edb041a27ba028c25b044213d2015c02b00a500a60148178808b0b7c0be4039817244ec059403786b20e9c07f403190e6025c8b24029818a00c401b80dd015600a402e91f70efd00de89d8031806e00c490980810122062c1854031806e2a2401b833f0c1a00c201bc9bd05da502c02e877f28860382018c9bd00620174176944328160382018c03102a603340ac403180520cf40cb830b24164c2a014c08d018a430c32089bd06fa01d419f4007800e22cc0188029114e247418d93811175001e0188037116a22ec00388be806300c445c8029114e122445d4037806e02b446088bb115600dc20380311172172c0148867023218e48e888ad0aaa0ca445387790efa1f0c23887250e4e01ec0b186810e8222fc95485ab0b5a150c2a084d70c9e0fa419080f8806f22ec4588029114e00dc26388c0806f4c4c00c943e806322ac45d8029114e00c44608321098e22c401b88b5092a127c8cb814b207100de2038031118200a4453816d021e0c8409740319176175401488a7094a44ac45f8181116500a645d802911660234460831d26f622fa014c08d1182046445d8639227622fc16280070b8622d43ac80b50e5a00a445c4007880e00c401b8039008a0f7c200800700a2016c07b93ff281d016e01b8039008a0f7c20380310802001c03b405180a222da003c293011a167c00340518b5a17043ac8717088e02340c292c51181011601c8407006e117c01880f5011a167c06b9087074a201a01cc0370062017c31a8407114e219c076895b01d2503c4da89190e5a0b843ed8051033a01244a9403780be101c01b8039114e03b4a0787290ea602fc9fe89548073023401c40378072023401c803100be101c45380ed281e03a439489b50ea602fc4aa80450eea00dc8754045935e430c2528086807300c402f8407007201bc02d87310dae))) (q (q (ReplayFast.packedGroup 5 0x4001805d0002000c0aa8033011a09cc01e81228007006c00780048003031402080030002003c01291170bed000e000800f014e00dc00f89dc8003000c00089d30007010411e80030072005c108800900361dec011839d0752110c2c9801d016200d40168d9d0041002600b823d00060ea400482ed0ba2118a004c23d075217dc030802b001a00c400580130bce0022015c23d046a005c1088115005600b40294017807208f40018217010a00bc60f801707521e042314039842a2a22002c0050efd00be0018023001e00140cf802e806b050c01a80a2801b474c0064035847e0162000c001008d00c611f8130805f0004775402da44e0032015c23f2555009e0ce800c804b000478e402380024e72010c2590019006e0008ed480330004712401580023b22009c0011e65002e0008f3480133bfc000c0c50012002c10b813d000216cc51180248017000400c82d5001e00fa000c003000200640628001002a08fc0fd82110016039c00f806101062efa005c7df001200ec04b81db014a1a5c3518f4f009e077c09c82a3005a006a000c0c5002a002410b81e703ca00043859443004e004a000ca89108627b4073804d0106000400540158042008c00a801900c100860108407002a006401580e7001e030c036802f1f3100ae00c84070efe00b417680c680430054010801901ce00ac04f802e805707ec0b48021001e40aa010c1fb002a008400dc00502d2164200ac015011a44ec91281250cf2210a00ac0c5002a006c544884301062d9200dc50101310056004802b042e14440fd80150b121f240e9812900360134092810f080e2a3414d81691f2d006e013801a802b07ec54480151086039c08180830d3e044c37080788057001401b40158c2640ba004c02b006a00c401c801500124a047324039806a516c0478810805700e400c803528b64814305802a807300d499290aa806b00e401a870b0032036c2808141024d00d601c8019004e00d201cc0310072002453c802e807300c4021876900721bfc1914039880e516c0178169205d00c69928a88805701a402b829b05223f3a013c29b0135005600a82a108f5005600a812e8023503c3968048801b009c0158039001a035458e8011054a00c402280510c6626640468a170bba01545844031955a0044152802b163a242c01c800d006226641768051037e04042758b0880232ab40158b1d0022012c19c802b163a00e4006804b22462cf401882ed161201444cc856b142d012e0158b1d002202b40158b1d0396285c01c800d00a2266401882ed161215ac59e403180562c74008899900a20b8c11a8225227650fc19e833f142e) (ReplayFast.packedGroup 3 0x5c004800b037e0234319802301f63852008c02f0006003c00a86390022009ca1f8020802b00cc002400f802a000400d8003002a0004176800f0032007c0018005004a03ec0148022802b000c01a8027002a007e0e385e90e521d4c00f85c300550056002800b059600b400a4035805e18b40088005005e18b41338049016e02f2019c0030012005c01e834100450006000805c805300040144031800226c2017c00100d500b6000813a805700040a7402580022192011c00104e500860008108803f00043c2401d800225e200bc00115f9004e000898a801b000447d400b80022ae2004c00115f5001600089868007)) (q (ReplayFast.packedGroup 1 0xf489d802280030314017800300220b141768005281e1ca43a98001002611b400e4001805e004400280010c7206c2002c003005e0044176800f000a) (ReplayFast.packedGroup 0 0x6280030002001c006803105da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26852 : (runProg 6 (evenMask 217) (s26852,get4 s26852 0) p26852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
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
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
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
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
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
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h40 h44 h58 h72 h76 h82 h88 h90 h94 h100 h102 h112 h116 h118 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26852 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4246 u124 124),(R Z7658 u118 118),(R u1 Z3 1)⟩,⟨Z973,(R Z5077 u22 22),Z973,Z973⟩,⟨Z2133,Z6156,Z2133,Z2133⟩,⟨(R u63 Z3236 63),(R Z6994 u40 40),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z4648,(R Z7819 u40 40),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1277,Z5287,Z1277,Z1277⟩,⟨Z2347,(R Z6490 u58 58),Z2347,Z2347⟩,⟨Z3452,(R (R Z7121 u40 40) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u26 Z475 26),(R Z4801 u72 72),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1491,(R Z5416 u22 22),Z1491,Z1491⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6687 u44 44) u58 58),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3684,(R Z7249 u82 82),Z3684,Z3684⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4945 u22 22) u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1871,(R (R Z5833 u112 112) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2932 49),(R Z6824 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z3978 u72 72),(R (R Z7490 u88 88) u94 94),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4296 u22 22),(R Z7683 u118 118),(R u65 Z28 65)⟩,⟨Z1051,(R Z5125 u124 124),Z1051,Z1051⟩,⟨Z2171,(R (R Z6216 u44 44) u82 82),Z2171,Z2171⟩,⟨(R u127 Z3259 127),(R (R Z7036 u58 58) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z258,(R Z4724 u124 124),Z258,Z258⟩,⟨(R u26 Z1305 26),Z5311,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2380,(R Z6552 u44 44),Z2380,Z2380⟩,⟨Z3496,(R Z7154 u40 40),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z524 15),(R Z4846 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1519 26),(R Z5462 u124 124),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),(R Z6724 u40 40),(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,⟨Z3746,(R (R (R Z7276 u40 40) u82 82) u118 118),Z3746,Z3746⟩⟩,⟨⟨(R u79 Z747 79),(R Z4979 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1957 102),(R (R Z5871 u112 112) u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z3015 u90 90) u124 124),Z6859,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,⟨(R (R Z4036 u72 72) u112 112),(R Z7525 u88 88),(R (R Z4036 u72 72) u112 112),(R (R Z4036 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4440,(R (R (R Z7725 u44 44) u94 94) u118 118),(R u65 Z62 65)⟩,⟨Z1130,Z5184,Z1130,Z1130⟩,⟨Z2187,(R Z6290 u58 58),Z2187,Z2187⟩,⟨(R u127 Z3294 127),(R Z7068 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4750 u72 72) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1392,(R Z5352 u22 22),Z1392,Z1392⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6600 u58 58),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3579,(R (R Z7195 u40 40) u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z621 15),(R Z4897 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1655 u94 94),Z5507,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2755,(R Z6748 u82 82),Z2755,Z2755⟩,⟨Z3823,(R Z7321 u94 94),Z3823,Z3823⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5032 u76 76) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2004,(R Z6026 u58 58),Z2004,Z2004⟩,⟨(R (R Z3094 u44 44) u58 58),Z6891,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩,⟨(R Z4098 u76 76),(R (R Z7557 u44 44) u88 88),(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4510,(R Z7771 u44 44),(R u65 Z128 65)⟩,⟨Z1189,(R (R Z5206 u22 22) u124 124),Z1189,Z1189⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R Z6406 u94 94),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,⟨Z3375,Z7097,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z426 1),(R Z4781 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1409 26),(R Z5398 u22 22),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2529 113),(R Z6640 u40 40),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3639,(R (R Z7222 u44 44) u82 82),Z3639,Z3639⟩⟩,⟨⟨Z690,(R Z4918 u76 76),Z690,Z690⟩,⟨(R Z1762 u100 100),(R (R Z5703 u112 112) u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2846 127),Z6775,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3874,(R Z7405 u88 88),Z3874,Z3874⟩⟩,⟨⟨Z940,(R (R Z5054 u76 76) u124 124),Z940,Z940⟩,⟨Z2084,(R Z6103 u82 82),Z2084,Z2084⟩,⟨(R u127 Z3166 127),(R Z6945 u58 58),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨Z4160,(R (R Z7613 u40 40) u44 44),Z4160,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4254 u22 22),(R Z7666 u58 58),(R u1 Z12 1)⟩,⟨Z981,(R Z5083 u22 22),Z981,Z981⟩,⟨Z2141,(R Z6170 u82 82),Z2141,Z2141⟩,⟨(R u63 Z3244 63),(R Z7004 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z206 1),Z4664,(R (R Z7829 u40 40) u58 58),(R u1 Z206 1)⟩,⟨(R Z1285 u90 90),Z5297,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2352,(R Z6512 u94 94),Z2352,Z2352⟩,⟨Z3458,(R (R Z7126 u94 94) u118 118),Z3458,Z3458⟩⟩,⟨⟨Z503,(R Z4808 u72 72),Z503,Z503⟩,⟨(R Z1496 u94 94),(R Z5439 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2610 49),(R Z6699 u58 58),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3701,(R (R Z7255 u82 82) u118 118),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4949 u22 22) u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1894 u38 38),(R Z5849 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2947 113),(R Z6835 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R (R Z3986 u22 22) u72 72),(R (R Z7499 u88 88) u118 118),(R (R Z3986 u22 22) u72 72),(R (R Z3986 u22 22) u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4306 u22 22) u124 124),(R (R Z7690 u40 40) u94 94),(R u65 Z32 65)⟩,⟨Z1063,Z5143,Z1063,Z1063⟩,⟨Z2175,(R (R Z6230 u58 58) u82 82),Z2175,Z2175⟩,⟨Z3264,(R (R Z7042 u82 82) u94 94),Z3264,Z3264⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4734 u72 72) u76 76),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1355,(R Z5320 u22 22),Z1355,Z1355⟩,⟨Z2384,(R Z6566 u58 58),Z2384,Z2384⟩,⟨Z3517,(R Z7163 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4855 u72 72) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5488,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),(R Z6729 u118 118),(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,⟨Z3760,(R (R Z7282 u58 58) u82 82),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z751 79),(R Z4988 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1965 102),Z5983,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z3019 63),(R (R Z6867 u40 40) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R (R Z4044 u72 72) u124 124),(R (R Z7530 u58 58) u88 88),(R (R Z4044 u72 72) u124 124),(R (R Z4044 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4460,Z7744,(R u65 Z68 65)⟩,⟨Z1153,(R (R Z5188 u112 112) u124 124),Z1153,Z1153⟩,⟨(R Z2214 u44 44),(R Z6323 u40 40),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3318,(R Z7081 u58 58),Z3318,Z3318⟩⟩,⟨⟨(R Z349 u72 72),(R Z4755 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1396 26),(R Z5362 u22 22),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6612 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3596,(R (R Z7203 u82 82) u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4901 u72 72) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5606 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6755 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3830,(R Z7338 u44 44),Z3830,Z3830⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5038 u76 76) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2013,Z6051,Z2013,Z2013⟩,⟨Z3124,(R Z6900 u58 58),Z3124,Z3124⟩,⟨(R Z4110 u76 76),(R (R (R Z7566 u58 58) u88 88) u118 118),(R Z4110 u76 76),(R Z4110 u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4532,(R (R Z7781 u40 40) u58 58),Z141⟩,⟨Z1199,(R Z5218 u112 112),Z1199,Z1199⟩,⟨Z2304,(R Z6423 u40 40),Z2304,Z2304⟩,⟨Z3392,(R Z7107 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4786 u22 22) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R Z5402 u22 22),Z1413,Z1413⟩,⟨(R u113 Z2533 113),(R Z6656 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3645,(R Z7228 u82 82),Z3645,Z3645⟩⟩,⟨⟨Z694,(R Z4922 u76 76),Z694,Z694⟩,⟨(R u36 Z1772 36),(R Z5741 u124 124),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u127 Z2852 127),(R Z6794 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3879,Z7426,Z3879,Z3879⟩⟩,⟨⟨Z950,Z5058,Z950,Z950⟩,⟨Z2107,Z6120,Z2107,Z2107⟩,⟨(R Z3198 u58 58),(R Z6955 u88 88),(R Z3198 u58 58),(R Z3198 u58 58)⟩,⟨Z4180,(R Z7629 u58 58),Z4180,Z4180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4268 u22 22),(R (R Z7672 u40 40) u58 58),(R u65 Z20 65)⟩,⟨(R u116 Z1005 116),(R Z5087 u22 22),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z6190 u82 82) u94 94),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u127 Z3250 127),(R (R Z7017 u40 40) u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4696 u112 112),(R Z7839 u58 58),(R u65 Z225 65)⟩,⟨(R u26 Z1290 26),(R Z5303 u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2360,(R (R Z6527 u94 94) u118 118),Z2360,Z2360⟩,⟨Z3464,(R Z7135 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4812 u72 72),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1503,Z5443,Z1503,Z1503⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6713,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3716,(R (R Z7264 u58 58) u82 82),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z735 15),(R Z4954 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1901 102),(R Z5860 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2956 113),Z6842,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4002 u72 72),(R (R Z7505 u40 40) u88 88),(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4320,(R (R Z7700 u44 44) u94 94),(R u1 Z38 1)⟩,⟨Z1074,Z5147,Z1074,Z1074⟩,⟨Z2179,Z6246,Z2179,Z2179⟩,⟨(R u63 Z3268 63),(R (R Z7048 u44 44) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4739 u72 72) u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1369,(R (R Z5325 u22 22) u124 124),Z1369,Z1369⟩,⟨(R Z2397 u112 112),Z6579,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3536,(R (R Z7172 u58 58) u118 118),Z3536,Z3536⟩⟩,⟨⟨Z586,(R (R Z4879 u72 72) u112 112),Z586,Z586⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5493,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),(R Z6734 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3764,(R (R Z7288 u82 82) u118 118),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4998 u76 76) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6007,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u63 Z3037 63),(R (R Z6876 u44 44) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R (R Z4060 u22 22) u76 76),(R (R Z7541 u44 44) u88 88),(R (R Z4060 u22 22) u76 76),(R (R Z4060 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4472,(R (R Z7752 u40 40) u118 118),(R u1 Z92 1)⟩,⟨Z1168,(R Z5193 u22 22),Z1168,Z1168⟩,⟨Z2236,(R Z6363 u88 88),Z2236,Z2236⟩,⟨Z3325,(R Z7085 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z367,(R (R Z4764 u72 72) u112 112),Z367,Z367⟩,⟨Z1401,(R Z5368 u22 22),Z1401,Z1401⟩,⟨(R u49 Z2513 49),(R Z6624 u118 118),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3616,(R (R (R Z7208 u40 40) u82 82) u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4905 u22 22) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5647 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2806,(R (R Z6762 u82 82) u118 118),Z2806,Z2806⟩,⟨Z3858,Z7354,Z3858,Z3858⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5044 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2024,Z6079,Z2024,Z2024⟩,⟨(R u127 Z3151 127),(R (R Z6912 u44 44) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z4124,(R (R Z7583 u44 44) u94 94),Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4548 u124 124),(R (R Z7790 u44 44) u58 58),(R u36 Z160 36)⟩,⟨(R Z1203 u22 22),Z5236,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2318,Z6436,Z2318,Z2318⟩,⟨Z3399,(R Z7111 u40 40),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4792 u22 22) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5408 u22 22) u112 112),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2537 113),(R Z6668 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3656,(R (R Z7233 u44 44) u82 82),Z3656,Z3656⟩⟩,⟨⟨Z704,(R Z4931 u76 76),Z704,Z704⟩,⟨(R Z1812 u100 100),(R (R Z5748 u112 112) u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z6801 u44 44) u88 88),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨Z3884,Z7464,Z3884,Z3884⟩⟩,⟨⟨Z964,Z5068,Z964,Z964⟩,⟨Z2112,(R Z6128 u94 94),Z2112,Z2112⟩,⟨(R Z3224 u118 118),(R Z6971 u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩,⟨(R Z4190 u22 22),Z7644,(R Z4190 u22 22),(R Z4190 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4284 u22 22),(R Z7677 u58 58),(R u65 Z24 65)⟩,⟨Z1023,Z5099,Z1023,Z1023⟩,⟨Z2165,(R Z6199 u82 82),Z2165,Z2165⟩,⟨(R u127 Z3254 127),(R Z7026 u58 58),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4712 u112 112),(R (R (R Z7848 u44 44) u58 58) u118 118),(R u65 Z233 65)⟩,⟨(R u26 Z1296 26),(R Z5307 u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2369 u38 38),Z6539,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3489,(R Z7147 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z513 15),(R Z4835 u72 72),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1510,Z5457,Z1510,Z1510⟩,⟨(R u113 Z2635 113),(R Z6717 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3733,(R (R Z7270 u82 82) u118 118),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4962 u76 76) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1951 102),Z5867,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3008,(R Z6847 u58 58),Z3008,Z3008⟩,⟨(R Z4024 u72 72),(R (R (R Z7517 u44 44) u88 88) u94 94),(R Z4024 u72 72),(R Z4024 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4360,(R (R Z7714 u40 40) u94 94),(R u1 Z42 1)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5175,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2183,(R Z6275 u44 44),Z2183,Z2183⟩,⟨(R u63 Z3272 63),Z7056,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4746 u72 72) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,(R (R Z5348 u22 22) u112 112),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6587,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3547,(R (R Z7181 u40 40) u82 82),Z3547,Z3547⟩⟩,⟨⟨(R Z590 u44 44),(R Z4888 u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1630,(R Z5503 u112 112),Z1630,Z1630⟩,⟨(R u113 Z2743 113),(R Z6741 u40 40),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3813,(R (R Z7309 u88 88) u94 94),Z3813,Z3813⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5008 u76 76) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1989,Z6015,Z1989,Z1989⟩,⟨(R u127 Z3062 127),(R Z6884 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4076 u76 76),(R (R Z7548 u40 40) u88 88),(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4496,(R (R Z7761 u44 44) u118 118),(R u65 Z117 65)⟩,⟨(R Z1180 u88 88),(R Z5201 u22 22),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,(R Z6388 u88 88),Z2241,Z2241⟩,⟨Z3352,(R Z7091 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4768 u22 22) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1405 26),(R Z5372 u22 22),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2525 113),(R Z6632 u40 40),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3620,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3620,Z3620⟩⟩,⟨⟨Z669,(R Z4914 u76 76),Z669,Z669⟩,⟨Z1712,Z5660,Z1712,Z1712⟩,⟨(R u127 Z2834 127),Z6769,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3863,(R (R Z7381 u40 40) u118 118),Z3863,Z3863⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5050 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,Z6088,Z2029,Z2029⟩,⟨(R u127 Z3162 127),(R Z6925 u40 40),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4142,(R Z7595 u118 118),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4628,(R (R Z7810 u44 44) u118 118),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1235,(R Z5264 u112 112),Z1235,Z1235⟩,⟨Z2342,Z6463,Z2342,Z2342⟩,⟨Z3437,(R Z7117 u58 58),Z3437,Z3437⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4796 u22 22) u72 72),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1468,(R (R Z5412 u22 22) u112 112),Z1468,Z1468⟩,⟨Z2541,(R Z6676 u44 44),Z2541,Z2541⟩,⟨Z3668,(R (R (R Z7241 u40 40) u82 82) u94 94),Z3668,Z3668⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4939 u22 22) u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1817,(R Z5752 u124 124),Z1817,Z1817⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6818 u94 94),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨(R (R Z3973 u72 72) u76 76),(R (R Z7472 u40 40) u118 118),(R (R Z3973 u72 72) u76 76),(R (R Z3973 u72 72) u76 76)⟩⟩,⟨⟨Z969,Z5072,Z969,Z969⟩,⟨Z2121,(R Z6143 u40 40),Z2121,Z2121⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6977 u44 44),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩,⟨Z4212,(R Z7651 u58 58),Z4212,Z4212⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4247 u124 124),(R Z7659 u58 58),(R u1 Z4 1)⟩,⟨Z975,(R Z5080 u22 22),Z975,Z975⟩,⟨Z2134,(R Z6163 u118 118),Z2134,Z2134⟩,⟨(R u63 Z3237 63),(R Z6996 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z194,Z4652,(R (R Z7823 u40 40) u44 44),Z194⟩,⟨Z1280,(R Z5294 u112 112),Z1280,Z1280⟩,⟨Z2348,(R Z6495 u94 94),Z2348,Z2348⟩,⟨Z3454,(R Z7122 u94 94),Z3454,Z3454⟩⟩,⟨⟨Z477,(R Z4802 u72 72),Z477,Z477⟩,⟨Z1493,(R (R Z5417 u22 22) u124 124),Z1493,Z1493⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6688 u44 44) u58 58),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3686,(R Z7251 u82 82),Z3686,Z3686⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4946 u22 22) u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1886,(R Z5834 u112 112),Z1886,Z1886⟩,⟨(R u113 Z2940 113),(R Z6827 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨(R Z3980 u72 72),(R Z7491 u88 88),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4298 u22 22) u112 112),(R Z7684 u58 58),(R u65 Z29 65)⟩,⟨Z1052,Z5127,Z1052,Z1052⟩,⟨Z2172,(R Z6219 u82 82),Z2172,Z2172⟩,⟨(R u127 Z3260 127),(R Z7037 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4728,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1341,(R Z5312 u124 124),Z1341,Z1341⟩,⟨Z2381,Z6555,Z2381,Z2381⟩,⟨Z3498,(R (R Z7157 u40 40) u58 58),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4847 u72 72) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5463,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R u116 Z2695 116) u124 124),Z6725,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,⟨Z3756,(R (R (R Z7277 u40 40) u58 58) u82 82),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z748 79),(R Z4980 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1959 102),Z5959,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z3016 u90 90),(R Z6862 u58 58),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨(R Z4038 u72 72),(R (R Z7526 u44 44) u88 88),(R Z4038 u72 72),(R Z4038 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4444,(R (R (R Z7726 u44 44) u58 58) u94 94),(R u65 Z63 65)⟩,⟨Z1132,(R Z5185 u124 124),Z1132,Z1132⟩,⟨Z2188,(R Z6291 u58 58),Z2188,Z2188⟩,⟨(R u127 Z3299 127),Z7070,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4751 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,(R (R Z5359 u22 22) u112 112),Z1393,Z1393⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6603 u40 40),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3589,(R (R Z7197 u44 44) u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4898 u72 72) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5508 u124 124),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2764,(R (R Z6750 u82 82) u88 88),Z2764,Z2764⟩,⟨Z3827,(R Z7331 u58 58),Z3827,Z3827⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5034 u76 76) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2006,(R Z6027 u58 58),Z2006,Z2006⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),(R Z6894 u40 40),(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩,⟨(R Z4100 u76 76),(R (R (R Z7559 u44 44) u88 88) u118 118),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4512,(R (R Z7777 u40 40) u44 44),(R u65 Z129 65)⟩,⟨Z1190,(R Z5207 u22 22),Z1190,Z1190⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R Z6408 u94 94),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,⟨Z3376,(R Z7100 u40 40),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4782 u72 72) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1410 26),(R (R Z5399 u22 22) u112 112),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2530 113),(R (R Z6647 u40 40) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3641,(R (R Z7225 u82 82) u118 118),Z3641,Z3641⟩⟩,⟨⟨Z691,(R (R Z4919 u76 76) u124 124),Z691,Z691⟩,⟨Z1765,(R Z5730 u124 124),Z1765,Z1765⟩,⟨(R u127 Z2847 127),(R Z6777 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3875,(R Z7407 u88 88),Z3875,Z3875⟩⟩,⟨⟨Z941,(R Z5055 u76 76),Z941,Z941⟩,⟨Z2102,Z6107,Z2102,Z2102⟩,⟨Z3175,(R Z6947 u88 88),Z3175,Z3175⟩,⟨Z4168,(R (R Z7617 u40 40) u58 58),Z4168,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4262 u22 22),(R (R Z7668 u40 40) u44 44),(R u1 Z14 1)⟩,⟨Z982,(R (R Z5084 u22 22) u112 112),Z982,Z982⟩,⟨Z2143,(R Z6182 u82 82),Z2143,Z2143⟩,⟨(R u63 Z3247 63),(R Z7007 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z212 1),Z4676,(R (R (R Z7832 u40 40) u58 58) u118 118),(R u1 Z212 1)⟩,⟨(R Z1286 u90 90),Z5298,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2354,(R (R Z6514 u44 44) u94 94),Z2354,Z2354⟩,⟨Z3460,(R (R Z7127 u58 58) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4809 u72 72) u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1497 u94 94),Z5440,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6700 u58 58),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3703,(R (R Z7256 u58 58) u82 82),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4950 u22 22) u76 76) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1896 u38 38),(R Z5853 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),(R (R Z6838 u58 58) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R (R Z3988 u22 22) u72 72),(R (R Z7500 u58 58) u88 88),(R (R Z3988 u22 22) u72 72),(R (R Z3988 u22 22) u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4308 u22 22) u124 124),(R (R Z7692 u44 44) u94 94),(R u65 Z34 65)⟩,⟨Z1070,(R Z5144 u112 112),Z1070,Z1070⟩,⟨Z2176,(R (R Z6231 u58 58) u82 82),Z2176,Z2176⟩,⟨(R u63 Z3265 63),(R Z7043 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4735 u22 22) u72 72) u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1362,(R Z5322 u22 22),Z1362,Z1362⟩,⟨(R u102 Z2391 102),(R Z6567 u58 58),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3519,(R (R Z7165 u44 44) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z556 79),(R Z4856 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5490 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),(R Z6730 u58 58),(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,⟨Z3761,(R (R Z7283 u44 44) u82 82),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4989 u76 76) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1968 102),Z5991,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z3023 63),(R (R Z6868 u40 40) u58 58),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R Z4048 u72 72),(R (R Z7532 u40 40) u88 88),(R Z4048 u72 72),(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4464 u124 124),(R Z7746 u118 118),(R u65 Z70 65)⟩,⟨Z1154,(R Z5189 u112 112),Z1154,Z1154⟩,⟨Z2217,(R Z6332 u44 44),Z2217,Z2217⟩,⟨Z3320,(R Z7082 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z356,(R Z4757 u72 72),Z356,Z356⟩,⟨(R u26 Z1397 26),(R Z5365 u22 22),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2509 49),Z6615,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3613,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z647 79),(R Z4902 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5628 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6757 u40 40) u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3831,Z7339,Z3831,Z3831⟩⟩,⟨⟨(R u79 Z787 79),(R Z5039 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2015,Z6063,Z2015,Z2015⟩,⟨(R u63 Z3127 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4112 u76 76),(R Z7571 u40 40),(R Z4112 u76 76),(R Z4112 u76 76)⟩⟩⟩,⟨⟨⟨Z146,Z4536,(R Z7782 u44 44),Z146⟩,⟨Z1200,Z5219,Z1200,Z1200⟩,⟨Z2313,(R Z6430 u44 44),Z2313,Z2313⟩,⟨Z3394,Z7108,Z3394,Z3394⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4787 u22 22) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R (R Z5404 u22 22) u112 112),Z1414,Z1414⟩,⟨(R u113 Z2534 113),Z6659,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3647,(R Z7229 u82 82),Z3647,Z3647⟩⟩,⟨⟨Z695,(R Z4924 u76 76),Z695,Z695⟩,⟨Z1791,(R Z5743 u112 112),Z1791,Z1791⟩,⟨Z2855,(R (R Z6795 u88 88) u94 94),Z2855,Z2855⟩,⟨Z3880,(R (R Z7443 u58 58) u94 94),Z3880,Z3880⟩⟩,⟨⟨Z951,Z5062,Z951,Z951⟩,⟨Z2108,Z6122,Z2108,Z2108⟩,⟨(R Z3200 u58 58),(R (R Z6957 u88 88) u118 118),(R Z3200 u58 58),(R Z3200 u58 58)⟩,⟨(R Z4184 u124 124),(R (R Z7632 u58 58) u118 118),(R Z4184 u124 124),(R Z4184 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4270 u22 22),(R Z7673 u44 44),(R u65 Z21 65)⟩,⟨(R u116 Z1006 116),Z5089,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R Z6192 u82 82) u94 94),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u127 Z3251 127),(R Z7018 u40 40),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4698,(R (R Z7842 u58 58) u118 118),(R u65 Z226 65)⟩,⟨(R u26 Z1291 26),Z5304,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2361,(R (R Z6530 u58 58) u94 94),Z2361,Z2361⟩,⟨Z3465,(R Z7136 u58 58),Z3465,Z3465⟩⟩,⟨⟨(R Z510 u90 90),(R Z4827 u72 72),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1504,(R Z5450 u112 112),Z1504,Z1504⟩,⟨(R u113 Z2632 113),(R Z6714 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3719,(R (R Z7265 u40 40) u82 82),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z739 15),(R Z4955 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1905 102),(R Z5863 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2958 113),(R Z6843 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4004 u72 72),(R (R Z7507 u44 44) u88 88),(R Z4004 u72 72),(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4328,(R (R Z7707 u44 44) u94 94),(R u1 Z39 1)⟩,⟨Z1075,(R Z5168 u112 112),Z1075,Z1075⟩,⟨Z2180,Z6255,Z2180,Z2180⟩,⟨(R u63 Z3269 63),(R Z7049 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4740 u72 72) u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1371,(R Z5326 u22 22),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6582 u44 44),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3542,(R (R Z7174 u82 82) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R Z587 u44 44),(R Z4884 u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1606,Z5496,Z1606,Z1606⟩,⟨(R u49 Z2719 49),Z6736,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3765,(R (R Z7289 u58 58) u82 82),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z757 79),(R Z5004 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6010 u44 44),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z3056 127),(R (R Z6877 u44 44) u58 58),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4064 u76 76),(R Z7542 u88 88),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4484,(R (R Z7753 u40 40) u58 58),(R u1 Z104 1)⟩,⟨(R Z1176 u88 88),(R Z5195 u22 22),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2237,(R Z6371 u88 88),Z2237,Z2237⟩,⟨Z3326,(R (R Z7088 u40 40) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z375 u40 40),(R Z4765 u72 72),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1402,(R (R Z5369 u22 22) u112 112),Z1402,Z1402⟩,⟨(R u49 Z2514 49),(R Z6627 u58 58),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3617,(R (R Z7209 u82 82) u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z658 79),(R Z4906 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5648 u112 112) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2814 63),(R (R Z6763 u58 58) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3860,(R Z7361 u58 58),Z3860,Z3860⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5045 u76 76) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2025,(R Z6083 u44 44),Z2025,Z2025⟩,⟨(R u127 Z3152 127),(R Z6913 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4126 u22 22),(R (R Z7587 u58 58) u94 94),(R Z4126 u22 22),(R Z4126 u22 22)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4550,(R (R Z7798 u40 40) u44 44),(R u36 Z161 36)⟩,⟨(R Z1204 u22 22),(R Z5245 u124 124),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2326,(R Z6448 u58 58),Z2326,Z2326⟩,⟨Z3432,(R Z7113 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4793 u22 22) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5409 u22 22),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2538 113),(R Z6670 u58 58),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3661,(R (R Z7237 u58 58) u82 82),Z3661,Z3661⟩⟩,⟨⟨Z708,(R Z4934 u76 76),Z708,Z708⟩,⟨(R Z1813 u100 100),(R Z5749 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2884 u40 40) u52 52),(R (R Z6805 u58 58) u88 88),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,⟨Z3885,(R Z7467 u58 58),Z3885,Z3885⟩⟩,⟨⟨Z965,(R Z5069 u112 112),Z965,Z965⟩,⟨Z2113,Z6131,Z2113,Z2113⟩,⟨(R (R Z3225 u94 94) u118 118),Z6972,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,⟨(R Z4192 u22 22),(R Z7645 u40 40),(R Z4192 u22 22),(R Z4192 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4288 u22 22),(R Z7678 u44 44),(R u65 Z25 65)⟩,⟨(R Z1045 u22 22),(R Z5100 u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2166,(R Z6203 u82 82),Z2166,Z2166⟩,⟨(R u127 Z3255 127),(R Z7027 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4716 u112 112) u124 124),(R (R Z7851 u58 58) u118 118),(R u65 Z239 65)⟩,⟨(R u26 Z1299 26),(R (R Z5308 u112 112) u124 124),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2370 u38 38),(R Z6543 u40 40),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3491,Z7148,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4836 u72 72) u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1512 26),Z5458,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2636 113),Z6719,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3735,(R (R Z7271 u58 58) u82 82),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z744 79),(R Z4963 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1952 102),(R Z5868 u124 124),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z3012 u124 124),(R Z6855 u58 58),(R Z3012 u124 124),(R Z3012 u124 124)⟩,⟨(R Z4028 u72 72),(R (R Z7518 u88 88) u94 94),(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4364 u124 124),(R (R (R Z7717 u40 40) u58 58) u94 94),(R u1 Z43 1)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z5176 u124 124),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2184,(R Z6276 u44 44),Z2184,Z2184⟩,⟨(R u63 Z3273 63),(R Z7057 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1388,(R Z5349 u22 22),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6588,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3551,(R (R Z7183 u44 44) u82 82),Z3551,Z3551⟩⟩,⟨⟨(R Z591 u44 44),(R Z4891 u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1631,(R (R Z5504 u112 112) u124 124),Z1631,Z1631⟩,⟨(R u113 Z2744 113),(R Z6743 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3814,(R Z7310 u88 88),Z3814,Z3814⟩⟩,⟨⟨(R u15 Z761 15),(R Z5009 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1998 u40 40),Z6016,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3063 127),(R Z6887 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4080 u76 76),(R (R (R Z7551 u40 40) u58 58) u88 88),(R Z4080 u76 76),(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4500 u112 112),(R (R Z7762 u44 44) u58 58),(R u65 Z118 65)⟩,⟨Z1181,(R Z5202 u22 22),Z1181,Z1181⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z6395 u88 88) u118 118),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3357,(R (R Z7093 u88 88) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z411 1),(R Z4769 u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1406 26),(R (R Z5393 u22 22) u112 112),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2526 113),(R (R Z6635 u40 40) u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3632,(R (R (R Z7214 u58 58) u82 82) u88 88),Z3632,Z3632⟩⟩,⟨⟨Z671,(R Z4915 u76 76),Z671,Z671⟩,⟨(R u36 Z1726 36),Z5662,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u127 Z2837 127),(R Z6772 u40 40),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3864,(R (R Z7382 u40 40) u58 58),Z3864,Z3864⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5051 u76 76) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z2059 102),(R Z6095 u118 118),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3163 127),(R Z6931 u58 58),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4144,(R Z7596 u58 58),Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4632,(R (R Z7811 u44 44) u58 58),(R (R Z190 u72 72) u100 100)⟩,⟨(R u26 Z1236 26),Z5265,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2343,(R Z6474 u44 44),Z2343,Z2343⟩,⟨Z3439,(R Z7118 u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u26 Z471 26),(R (R (R Z4797 u22 22) u72 72) u124 124),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1469,(R (R (R Z5413 u22 22) u112 112) u124 124),Z1469,Z1469⟩,⟨(R u49 Z2547 49),(R (R Z6683 u44 44) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3670,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3670,Z3670⟩⟩,⟨⟨Z719,(R (R Z4940 u22 22) u76 76),Z719,Z719⟩,⟨(R u36 Z1822 36),(R Z5819 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2912,Z6819,Z2912,Z2912⟩,⟨(R (R Z3974 u72 72) u76 76),(R (R Z7473 u40 40) u58 58),(R (R Z3974 u72 72) u76 76),(R (R Z3974 u72 72) u76 76)⟩⟩,⟨⟨Z970,(R Z5073 u22 22),Z970,Z970⟩,⟨Z2122,Z6147,Z2122,Z2122⟩,⟨(R u63 Z3233 63),(R Z6981 u58 58),(R u63 Z3233 63),(R u63 Z3233 63)⟩,⟨Z4224,(R Z7653 u40 40),Z4224,Z4224⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4248 u124 124),(R Z7660 u40 40),(R u1 Z5 1)⟩,⟨Z976,(R Z5081 u22 22),Z976,Z976⟩,⟨Z2135,(R Z6166 u58 58),Z2135,Z2135⟩,⟨(R u63 Z3239 63),(R Z6999 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4656,(R (R (R Z7825 u40 40) u44 44) u118 118),(R u1 Z200 1)⟩,⟨(R Z1282 u90 90),Z5295,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2349,(R Z6503 u94 94),Z2349,Z2349⟩,⟨Z3455,(R (R Z7123 u44 44) u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u26 Z478 26),(R Z4806 u72 72),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1494 u94 94),Z5432,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2575 113),(R Z6695 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3697,(R (R Z7252 u44 44) u82 82),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4947 u22 22) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1892 u38 38),(R Z5843 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2943 113),(R Z6828 u58 58),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R Z3982 u72 72),(R (R Z7494 u40 40) u88 88),(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4300 u22 22) u112 112),(R (R Z7687 u58 58) u118 118),(R u65 Z30 65)⟩,⟨Z1057,Z5137,Z1057,Z1057⟩,⟨Z2173,(R Z6220 u82 82),Z2173,Z2173⟩,⟨(R u127 Z3261 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4732 u124 124),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1343,(R Z5314 u22 22),Z1343,Z1343⟩,⟨(R u102 Z2382 102),Z6556,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3500,(R Z7161 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z550 79),(R Z4852 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5481,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6726 u44 44),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3758,(R Z7279 u82 82),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z749 79),(R Z4984 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1961 102),(R Z5963 u82 82),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z3017 u90 90) u124 124),(R (R Z6864 u40 40) u44 44),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,⟨(R Z4040 u72 72),(R Z7527 u88 88),(R Z4040 u72 72),(R Z4040 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4452,(R (R Z7729 u58 58) u94 94),(R u65 Z65 65)⟩,⟨Z1141,Z5186,Z1141,Z1141⟩,⟨Z2189,(R Z6292 u58 58),Z2189,Z2189⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7071 u94 94),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4752 u22 22) u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1394,(R Z5360 u22 22),Z1394,Z1394⟩,⟨(R Z2477 u44 44),Z6607,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3593,(R Z7198 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4899 u72 72) u112 112) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1657 u88 88),(R Z5594 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2774 u38 38),(R Z6752 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3828,(R Z7332 u94 94),Z3828,Z3828⟩⟩,⟨⟨(R u15 Z766 15),(R Z5036 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2009,Z6031,Z2009,Z2009⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6896 u44 44),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩,⟨(R Z4104 u76 76),(R (R (R Z7560 u44 44) u58 58) u88 88),(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4524,(R Z7778 u40 40),(R u65 Z130 65)⟩,⟨Z1191,Z5211,Z1191,Z1191⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨Z3378,(R Z7102 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z437 65),(R Z4783 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1411,(R Z5400 u22 22),Z1411,Z1411⟩,⟨(R u113 Z2531 113),(R (R Z6651 u40 40) u58 58),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3642,(R (R Z7226 u58 58) u82 82),Z3642,Z3642⟩⟩,⟨⟨Z692,(R Z4920 u76 76),Z692,Z692⟩,⟨(R u36 Z1770 36),Z5735,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2849 127),(R Z6786 u40 40),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3876,(R (R Z7410 u58 58) u88 88),Z3876,Z3876⟩⟩,⟨⟨Z948,(R (R Z5056 u76 76) u124 124),Z948,Z948⟩,⟨Z2104,Z6118,Z2104,Z2104⟩,⟨Z3177,(R (R Z6948 u88 88) u94 94),Z3177,Z3177⟩,⟨(R Z4176 u112 112),(R Z7621 u118 118),(R Z4176 u112 112),(R Z4176 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4264 u22 22),(R Z7669 u40 40),(R u1 Z18 1)⟩,⟨Z984,(R Z5085 u22 22),Z984,Z984⟩,⟨Z2145,(R Z6184 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3248 127),Z7012,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4680 u112 112),(R Z7833 u44 44),(R u1 Z213 1)⟩,⟨Z1287,(R Z5299 u112 112),Z1287,Z1287⟩,⟨Z2355,(R (R Z6516 u44 44) u94 94),Z2355,Z2355⟩,⟨Z3462,(R Z7132 u44 44),Z3462,Z3462⟩⟩,⟨⟨(R Z507 u76 76),(R Z4810 u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1499,(R Z5441 u124 124),Z1499,Z1499⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6711 u58 58) u118 118),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3708,(R (R Z7260 u44 44) u82 82),Z3708,Z3708⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4951 u22 22) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1899 102),(R Z5857 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2953 113),Z6840,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z3992 u72 72),(R (R Z7501 u88 88) u94 94),(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4310 u22 22),(R Z7693 u94 94),(R u1 Z36 1)⟩,⟨Z1071,Z5145,Z1071,Z1071⟩,⟨Z2177,(R (R Z6232 u58 58) u82 82),Z2177,Z2177⟩,⟨(R u63 Z3266 63),(R (R Z7046 u40 40) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4736 u72 72) u76 76),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1364,(R (R Z5323 u22 22) u112 112),Z1364,Z1364⟩,⟨(R u102 Z2392 102),(R Z6568 u58 58),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3522,(R (R Z7166 u44 44) u58 58),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4857 u72 72) u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5491,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,(R Z6731 u82 82),Z2700,Z2700⟩,⟨Z3762,(R (R (R Z7285 u44 44) u82 82) u118 118),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z753 79),(R Z4990 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5999,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u63 Z3024 63),(R Z6873 u58 58),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z4052 u76 76),(R (R Z7534 u44 44) u88 88),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨Z88,Z4468,(R Z7747 u58 58),Z88⟩,⟨Z1155,Z5191,Z1155,Z1155⟩,⟨Z2218,Z6336,Z2218,Z2218⟩,⟨Z3321,(R Z7083 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z359,(R Z4761 u72 72),Z359,Z359⟩,⟨(R u26 Z1398 26),(R Z5366 u22 22),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2510 49),Z6616,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3614,(R (R Z7205 u82 82) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4903 u72 72) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5639 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6759 u44 44) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3832,(R Z7342 u58 58),Z3832,Z3832⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z5040 u76 76) u124 124),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z2016,Z6071,Z2016,Z2016⟩,⟨(R u63 Z3128 63),(R Z6907 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R (R Z4116 u76 76) u124 124),(R Z7577 u58 58),(R (R Z4116 u76 76) u124 124),(R (R Z4116 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨Z158,(R Z4540 u112 112),(R Z7787 u44 44),Z158⟩,⟨Z1201,(R Z5220 u124 124),Z1201,Z1201⟩,⟨Z2315,(R Z6431 u44 44),Z2315,Z2315⟩,⟨Z3395,Z7109,Z3395,Z3395⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4788 u22 22) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1425,(R Z5405 u22 22),Z1425,Z1425⟩,⟨(R u113 Z2535 113),Z6660,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3651,(R Z7230 u82 82),Z3651,Z3651⟩⟩,⟨⟨Z697,(R Z4926 u76 76),Z697,Z697⟩,⟨Z1808,Z5746,Z1808,Z1808⟩,⟨Z2859,(R Z6796 u88 88),Z2859,Z2859⟩,⟨Z3881,(R Z7446 u40 40),Z3881,Z3881⟩⟩,⟨⟨Z960,Z5066,Z960,Z960⟩,⟨Z2109,(R Z6126 u94 94),Z2109,Z2109⟩,⟨Z3209,(R (R Z6958 u58 58) u88 88),Z3209,Z3209⟩,⟨Z4186,(R (R Z7636 u40 40) u94 94),Z4186,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4272 u22 22),Z7674,(R u65 Z22 65)⟩,⟨(R u116 Z1016 116),Z5091,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2163,(R Z6194 u82 82),Z2163,Z2163⟩,⟨(R u127 Z3252 127),(R (R Z7020 u40 40) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4704 u124 124),(R (R Z7844 u44 44) u118 118),(R u65 Z227 65)⟩,⟨(R u26 Z1293 26),(R Z5305 u124 124),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2364,(R (R Z6532 u58 58) u94 94),Z2364,Z2364⟩,⟨Z3467,Z7141,Z3467,Z3467⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4832 u72 72),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1506 26),Z5451,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2633 113),Z6715,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3721,(R (R Z7267 u44 44) u82 82),Z3721,Z3721⟩⟩,⟨⟨(R u15 Z741 15),(R Z4959 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1906 102),(R (R Z5864 u112 112) u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2961,Z6844,Z2961,Z2961⟩,⟨(R Z4008 u72 72),(R (R Z7511 u58 58) u88 88),(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4348,(R (R Z7711 u58 58) u94 94),(R u1 Z40 1)⟩,⟨(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),Z5173,(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118)⟩,⟨Z2181,(R Z6267 u40 40),Z2181,Z2181⟩,⟨(R u63 Z3270 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z300,(R (R Z4744 u72 72) u76 76),Z300,Z300⟩,⟨Z1375,(R Z5341 u22 22),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6583 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3545,(R Z7176 u82 82),Z3545,Z3545⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4885 u72 72) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1617,(R Z5499 u112 112),Z1617,Z1617⟩,⟨(R u113 Z2738 113),(R Z6737 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3771,(R (R (R Z7292 u58 58) u82 82) u118 118),Z3771,Z3771⟩⟩,⟨⟨Z758,(R Z5005 u76 76),Z758,Z758⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z6011 u44 44),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u127 Z3057 127),(R Z6880 u58 58),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4070 u76 76),(R (R Z7545 u58 58) u88 88),(R Z4070 u76 76),(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4488,(R Z7758 u58 58),(R u65 Z115 65)⟩,⟨(R Z1177 u88 88),(R Z5197 u22 22),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2238,(R (R Z6375 u40 40) u88 88),Z2238,Z2238⟩,⟨Z3327,(R Z7089 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4766 u72 72) u124 124),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1403,(R Z5370 u22 22),Z1403,Z1403⟩,⟨(R u49 Z2518 49),(R Z6628 u58 58),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3618,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z659 79),(R Z4908 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5649 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),(R Z6765 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3861,Z7373,Z3861,Z3861⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5046 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2027,(R Z6084 u44 44),Z2027,Z2027⟩,⟨(R u127 Z3153 127),(R (R Z6915 u82 82) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R Z4128 u22 22),(R Z7592 u44 44),(R Z4128 u22 22),(R Z4128 u22 22)⟩⟩⟩,⟨⟨⟨Z162,Z4552,(R (R Z7802 u40 40) u58 58),Z162⟩,⟨(R Z1205 u22 22),Z5255,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2338,Z6454,Z2338,Z2338⟩,⟨Z3433,Z7114,Z3433,Z3433⟩⟩,⟨⟨Z459,(R (R Z4794 u22 22) u72 72),Z459,Z459⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z5410 u22 22) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2539 113),(R Z6671 u58 58),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3665,(R (R Z7238 u82 82) u94 94),Z3665,Z3665⟩⟩,⟨⟨Z710,(R (R Z4935 u76 76) u124 124),Z710,Z710⟩,⟨(R Z1814 u100 100),(R Z5750 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2891 116),(R Z6813 u44 44),(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3886,(R (R Z7469 u40 40) u44 44),Z3886,Z3886⟩⟩,⟨⟨Z966,Z5070,Z966,Z966⟩,⟨Z2115,Z6135,Z2115,Z2115⟩,⟨(R (R Z3227 u94 94) u118 118),Z6973,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩,⟨Z4204,(R Z7647 u44 44),Z4204,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4292 u22 22),(R (R Z7680 u44 44) u118 118),(R u65 Z26 65)⟩,⟨(R Z1046 u22 22),Z5101,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2168,(R (R Z6207 u40 40) u82 82),Z2168,Z2168⟩,⟨(R u127 Z3257 127),(R (R Z7029 u44 44) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z247,(R Z4720 u112 112),Z247,Z247⟩,⟨(R u26 Z1300 26),(R Z5309 u112 112),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2372 u38 38),Z6547,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3493,(R Z7151 u58 58),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z518 15),(R Z4837 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1513 26),(R Z5460 u112 112),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u116 Z2680 116),(R Z6720 u94 94),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3742,(R (R (R Z7273 u40 40) u44 44) u82 82),Z3742,Z3742⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4964 u76 76) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1954 102),(R (R Z5869 u112 112) u124 124),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6856 u40 40),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,⟨(R Z4032 u72 72),(R (R (R Z7521 u58 58) u88 88) u94 94),(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4424,(R (R Z7722 u58 58) u94 94),(R u1 Z44 1)⟩,⟨(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),Z5177,(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118)⟩,⟨Z2185,Z6280,Z2185,Z2185⟩,⟨(R u63 Z3274 63),Z7064,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4748 u72 72) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1389,(R (R Z5350 u22 22) u124 124),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6598 u58 58),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3572,(R Z7184 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z618,(R (R Z4892 u72 72) u124 124),Z618,Z618⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5505 u112 112),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2745 113),Z6744,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3816,(R (R Z7313 u40 40) u88 88),Z3816,Z3816⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5010 u76 76) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2001 u40 40),(R Z6023 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u58 58),Z6889,(R (R (R Z3092 u44 44) u52 52) u58 58),(R (R (R Z3092 u44 44) u52 52) u58 58)⟩,⟨(R Z4090 u76 76),(R Z7553 u88 88),(R Z4090 u76 76),(R Z4090 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4502,(R Z7765 u58 58),(R u65 Z126 65)⟩,⟨Z1187,(R (R Z5204 u22 22) u112 112),Z1187,Z1187⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z6399 u58 58) u88 88),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3372,(R (R Z7094 u58 58) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z414 1),(R Z4773 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1407 26),(R Z5394 u22 22),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2527 113),(R (R Z6636 u40 40) u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3635,(R Z7217 u82 82),Z3635,Z3635⟩⟩,⟨⟨Z688,(R Z4916 u76 76),Z688,Z688⟩,⟨(R Z1737 u38 38),(R Z5700 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2840 127),Z6773,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3866,(R Z7387 u58 58),Z3866,Z3866⟩⟩,⟨⟨Z917,(R (R (R Z5052 u76 76) u112 112) u124 124),Z917,Z917⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R Z6099 u58 58),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R u127 Z3164 127),(R Z6932 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4146,(R Z7604 u58 58),Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4636 u112 112),(R Z7814 u58 58),(R (R Z191 u76 76) u100 100)⟩,⟨Z1273,(R Z5266 u124 124),Z1273,Z1273⟩,⟨Z2344,(R Z6476 u44 44),Z2344,Z2344⟩,⟨Z3445,(R Z7119 u94 94),Z3445,Z3445⟩⟩,⟨⟨Z472,(R (R Z4798 u22 22) u72 72),Z472,Z472⟩,⟨Z1470,(R (R Z5414 u22 22) u112 112),Z1470,Z1470⟩,⟨(R u49 Z2548 49),(R (R Z6684 u44 44) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3680,(R (R (R Z7246 u82 82) u94 94) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4941 u22 22) u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R Z5824 u112 112),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u52 52)⟩,⟨(R u49 Z2926 49),Z6821,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨(R (R Z3975 u72 72) u76 76),(R Z7478 u58 58),(R (R Z3975 u72 72) u76 76),(R (R Z3975 u72 72) u76 76)⟩⟩,⟨⟨Z971,(R Z5075 u22 22),Z971,Z971⟩,⟨Z2130,(R Z6152 u44 44),Z2130,Z2130⟩,⟨(R u63 Z3234 63),(R (R Z6987 u44 44) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩,⟨Z4232,(R Z7655 u44 44),Z4232,Z4232⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4252,(R Z7662 u44 44),(R u1 Z8 1)⟩,⟨Z978,(R Z5082 u22 22),Z978,Z978⟩,⟨Z2136,(R Z6168 u58 58),Z2136,Z2136⟩,⟨(R u63 Z3241 63),(R Z7002 u40 40),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4660 u112 112),(R (R (R Z7826 u40 40) u44 44) u58 58),(R u1 Z201 1)⟩,⟨(R Z1283 u90 90),(R Z5296 u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2351,(R (R Z6507 u40 40) u94 94),Z2351,Z2351⟩,⟨Z3456,(R Z7124 u94 94),Z3456,Z3456⟩⟩,⟨⟨Z492,(R Z4807 u72 72),Z492,Z492⟩,⟨(R Z1495 u94 94),Z5436,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2594,(R Z6696 u118 118),Z2594,Z2594⟩,⟨Z3699,(R Z7253 u82 82),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4948 u22 22) u76 76) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1893 u38 38),Z5846,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2946 113),(R (R Z6834 u44 44) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z3984 u72 72),(R (R Z7496 u44 44) u88 88),(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4304 u22 22),(R Z7689 u94 94),(R u65 Z31 65)⟩,⟨Z1058,Z5141,Z1058,Z1058⟩,⟨Z2174,(R (R Z6227 u82 82) u118 118),Z2174,Z2174⟩,⟨(R u127 Z3263 127),(R Z7041 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4733 u72 72) u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1350,(R Z5316 u22 22),Z1350,Z1350⟩,⟨(R u102 Z2383 102),(R Z6563 u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3506,(R Z7162 u58 58),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z551 79),(R Z4853 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5486 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z6727,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,⟨Z3759,(R (R Z7281 u82 82) u118 118),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4987 u76 76) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1963 102),Z5967,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3018,(R Z6865 u40 40),Z3018,Z3018⟩,⟨(R (R Z4042 u72 72) u124 124),(R (R Z7529 u88 88) u118 118),(R (R Z4042 u72 72) u124 124),(R (R Z4042 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4456 u112 112),(R Z7743 u44 44),(R u65 Z66 65)⟩,⟨Z1142,(R Z5187 u112 112),Z1142,Z1142⟩,⟨(R Z2212 u44 44),Z6311,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3317,(R Z7077 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z346 79),(R Z4753 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1395 26),(R (R Z5361 u22 22) u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2478 u40 40),(R Z6611 u44 44),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3595,(R (R Z7202 u82 82) u88 88),Z3595,Z3595⟩⟩,⟨⟨Z643,(R (R Z4900 u72 72) u112 112),Z643,Z643⟩,⟨Z1659,Z5605,Z1659,Z1659⟩,⟨(R Z2775 u22 22),(R Z6754 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3829,(R Z7336 u40 40),Z3829,Z3829⟩⟩,⟨⟨(R u15 Z767 15),(R Z5037 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2010,(R Z6035 u82 82),Z2010,Z2010⟩,⟨(R (R (R Z3097 u44 44) u52 52) u58 58),Z6897,(R (R (R Z3097 u44 44) u52 52) u58 58),(R (R (R Z3097 u44 44) u52 52) u58 58)⟩,⟨(R (R Z4108 u76 76) u112 112),(R (R Z7563 u58 58) u88 88),(R (R Z4108 u76 76) u112 112),(R (R Z4108 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨Z139,Z4528,(R (R Z7780 u40 40) u118 118),Z139⟩,⟨Z1192,Z5215,Z1192,Z1192⟩,⟨Z2300,Z6415,Z2300,Z2300⟩,⟨Z3380,(R Z7106 u58 58),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4784 u22 22) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R (R Z5401 u22 22) u124 124),Z1412,Z1412⟩,⟨(R u113 Z2532 113),(R Z6655 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3644,(R (R Z7227 u82 82) u94 94),Z3644,Z3644⟩⟩,⟨⟨Z693,(R (R Z4921 u22 22) u76 76),Z693,Z693⟩,⟨(R u36 Z1771 36),Z5740,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u127 Z2850 127),(R Z6791 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3878,(R Z7412 u94 94),Z3878,Z3878⟩⟩,⟨⟨Z949,(R Z5057 u22 22),Z949,Z949⟩,⟨Z2105,Z6119,Z2105,Z2105⟩,⟨Z3197,(R (R Z6954 u44 44) u88 88),Z3197,Z3197⟩,⟨Z4178,(R (R Z7626 u44 44) u58 58),Z4178,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4266 u22 22),(R (R Z7671 u40 40) u118 118),(R u65 Z19 65)⟩,⟨Z987,(R (R Z5086 u22 22) u124 124),Z987,Z987⟩,⟨Z2154,(R Z6186 u82 82),Z2154,Z2154⟩,⟨(R u127 Z3249 127),(R Z7015 u58 58),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4688 u124 124),(R (R Z7836 u44 44) u58 58),(R u65 Z221 65)⟩,⟨(R u26 Z1289 26),Z5302,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2358,(R Z6519 u94 94),Z2358,Z2358⟩,⟨Z3463,Z7133,Z3463,Z3463⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4811 u72 72) u124 124),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1501 26),Z5442,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6712 u58 58) u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3710,(R Z7261 u82 82),Z3710,Z3710⟩⟩,⟨⟨(R u15 Z734 15),(R Z4953 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1900 102),(R (R Z5858 u112 112) u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2955 113),(R Z6841 u40 40),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4000 u72 72),(R Z7502 u88 88),(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4312 u22 22),(R (R Z7696 u58 58) u94 94),(R u1 Z37 1)⟩,⟨Z1072,(R Z5146 u124 124),Z1072,Z1072⟩,⟨Z2178,Z6242,Z2178,Z2178⟩,⟨(R u63 Z3267 63),(R Z7047 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4738 u72 72) u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1366,(R Z5324 u22 22),Z1366,Z1366⟩,⟨(R u102 Z2394 102),(R Z6575 u40 40),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3524,(R Z7169 u58 58),Z3524,Z3524⟩⟩,⟨⟨Z579,(R Z4858 u72 72),Z579,Z579⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5492 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),Z6732,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3763,(R (R (R Z7286 u44 44) u58 58) u82 82),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z754 79),(R Z4995 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6003 u40 40),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u63 Z3025 63),(R Z6874 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R (R Z4058 u22 22) u76 76),(R (R Z7538 u58 58) u88 88),(R (R Z4058 u22 22) u76 76),(R (R Z4058 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4470,(R (R Z7749 u40 40) u44 44),(R u1 Z91 1)⟩,⟨Z1167,(R Z5192 u124 124),Z1167,Z1167⟩,⟨Z2223,(R Z6348 u58 58),Z2223,Z2223⟩,⟨Z3324,(R (R Z7084 u88 88) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z365,(R Z4763 u72 72),Z365,Z365⟩,⟨Z1400,(R Z5367 u22 22),Z1400,Z1400⟩,⟨(R u49 Z2511 49),(R Z6623 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3615,(R (R Z7207 u82 82) u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z656 79),(R Z4904 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5643 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6760 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3854,(R (R Z7352 u58 58) u94 94),Z3854,Z3854⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5041 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2022,(R Z6075 u40 40),Z2022,Z2022⟩,⟨(R u63 Z3140 63),(R (R Z6910 u40 40) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4120 u76 76),(R Z7578 u94 94),(R Z4120 u76 76),(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4544,(R (R Z7789 u44 44) u118 118),(R u36 Z159 36)⟩,⟨Z1202,Z5221,Z1202,Z1202⟩,⟨Z2316,(R Z6432 u44 44),Z2316,Z2316⟩,⟨Z3397,Z7110,Z3397,Z3397⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4791 u22 22) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z5406 u22 22) u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u113 Z2536 113),(R Z6667 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3654,(R (R Z7231 u40 40) u82 82),Z3654,Z3654⟩⟩,⟨⟨Z702,(R Z4930 u76 76),Z702,Z702⟩,⟨Z1809,(R Z5747 u112 112),Z1809,Z1809⟩,⟨Z2874,(R (R Z6799 u40 40) u88 88),Z2874,Z2874⟩,⟨Z3883,(R Z7454 u40 40),Z3883,Z3883⟩⟩,⟨⟨Z961,Z5067,Z961,Z961⟩,⟨Z2110,(R Z6127 u94 94),Z2110,Z2110⟩,⟨Z3215,(R Z6970 u58 58),Z3215,Z3215⟩,⟨Z4188,(R (R Z7642 u58 58) u94 94),Z4188,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4282 u22 22),(R Z7676 u118 118),(R u65 Z23 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5098 u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2164,(R Z6195 u82 82),Z2164,Z2164⟩,⟨(R u127 Z3253 127),(R (R Z7021 u40 40) u58 58),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4708,(R (R Z7845 u44 44) u58 58),(R u65 Z232 65)⟩,⟨(R u26 Z1294 26),Z5306,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2367,Z6535,Z2367,Z2367⟩,⟨Z3488,(R Z7144 u58 58),Z3488,Z3488⟩⟩,⟨⟨Z512,(R (R Z4834 u72 72) u112 112),Z512,Z512⟩,⟨(R u26 Z1507 26),(R Z5452 u124 124),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2634 113),Z6716,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3722,(R Z7268 u82 82),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z742 79),(R Z4961 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,(R Z5865 u112 112),Z1923,Z1923⟩,⟨Z2997,(R Z6846 u118 118),Z2997,Z2997⟩,⟨(R Z4020 u72 72),(R (R Z7512 u88 88) u94 94),(R Z4020 u72 72),(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4356 u112 112),(R (R (R Z7713 u40 40) u44 44) u94 94),(R u1 Z41 1)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z5174 u112 112),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2182,Z6271,Z2182,Z2182⟩,⟨(R u63 Z3271 63),(R (R Z7052 u58 58) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4745 u72 72) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,(R Z5345 u22 22),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6584 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3546,(R Z7178 u82 82),Z3546,Z3546⟩⟩,⟨⟨(R Z589 u44 44),(R Z4886 u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1629,(R Z5501 u124 124),Z1629,Z1629⟩,⟨(R u113 Z2739 113),Z6738,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3810,(R Z7308 u88 88),Z3810,Z3810⟩⟩,⟨⟨(R u15 Z759 15),(R Z5006 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1977,(R Z6012 u44 44),Z1977,Z1977⟩,⟨(R u127 Z3061 127),(R (R Z6883 u58 58) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4072 u76 76),(R (R (R Z7547 u40 40) u44 44) u88 88),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4492,(R Z7759 u44 44),(R u65 Z116 65)⟩,⟨(R Z1179 u88 88),(R Z5200 u22 22),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2240,(R (R Z6384 u44 44) u88 88),Z2240,Z2240⟩,⟨Z3328,(R (R Z7090 u44 44) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z378 u40 40),(R Z4767 u72 72),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1404,(R (R Z5371 u22 22) u124 124),Z1404,Z1404⟩,⟨(R u49 Z2524 49),(R Z6631 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,(R (R Z7211 u82 82) u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z660 79),(R Z4910 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5650 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),Z6767,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3862,(R (R Z7378 u40 40) u44 44),Z3862,Z3862⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5047 u76 76) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2028,Z6087,Z2028,Z2028⟩,⟨(R u127 Z3154 127),(R (R Z6916 u58 58) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4140,Z7593,Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4624,(R Z7807 u58 58),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1208 u22 22),(R Z5256 u124 124),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2340,Z6455,Z2340,Z2340⟩,⟨Z3434,(R Z7116 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u26 Z462 26),(R (R (R Z4795 u22 22) u72 72) u112 112),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1465,(R Z5411 u22 22),Z1465,Z1465⟩,⟨(R u113 Z2540 113),(R Z6675 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3666,(R (R Z7239 u82 82) u94 94),Z3666,Z3666⟩⟩,⟨⟨Z715,(R (R Z4937 u22 22) u76 76),Z715,Z715⟩,⟨(R Z1815 u100 100),Z5751,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2902 116),(R Z6817 u58 58),(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3930,(R Z7470 u40 40),Z3930,Z3930⟩⟩,⟨⟨Z967,(R Z5071 u124 124),Z967,Z967⟩,⟨Z2116,Z6139,Z2116,Z2116⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6975 u40 40),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩,⟨Z4208,(R Z7650 u118 118),Z4208,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4294 u22 22),(R (R Z7681 u44 44) u58 58),(R u65 Z27 65)⟩,⟨(R Z1048 u22 22),(R Z5123 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2170,(R (R Z6214 u44 44) u82 82),Z2170,Z2170⟩,⟨(R u127 Z3258 127),(R (R Z7030 u44 44) u58 58),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z249,(R Z4722 u124 124),Z249,Z249⟩,⟨(R u26 Z1302 26),(R Z5310 u124 124),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u102 Z2379 102),(R Z6551 u44 44),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3495,(R (R Z7153 u40 40) u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z519 15),(R Z4838 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1516,Z5461,Z1516,Z1516⟩,⟨(R u116 Z2686 116),Z6721,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3745,(R (R Z7274 u40 40) u82 82),Z3745,Z3745⟩⟩,⟨⟨(R u79 Z746 79),(R Z4965 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1955 102),(R Z5870 u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z6858 u44 44),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,⟨(R (R Z4034 u72 72) u112 112),(R (R Z7524 u40 40) u88 88),(R (R Z4034 u72 72) u112 112),(R (R Z4034 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4428,(R (R Z7723 u44 44) u94 94),(R u1 Z45 1)⟩,⟨Z1129,(R Z5183 u112 112),Z1129,Z1129⟩,⟨Z2186,(R Z6287 u118 118),Z2186,Z2186⟩,⟨(R u127 Z3292 127),(R Z7067 u58 58),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4749 u72 72) u76 76) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,(R Z5351 u22 22),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6599 u58 58),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3575,(R (R Z7188 u82 82) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4894 u72 72) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5506 u124 124),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R Z2750 u118 118),(R Z6747 u58 58),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3817,(R (R Z7315 u44 44) u88 88),Z3817,Z3817⟩⟩,⟨⟨(R u15 Z763 15),(R Z5011 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2002 u40 40),(R Z6025 u58 58),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3093 u52 52) u58 58),(R Z6890 u94 94),(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩,⟨(R Z4092 u76 76),(R (R Z7556 u58 58) u88 88),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4508 u124 124),(R (R Z7768 u58 58) u118 118),(R u65 Z127 65)⟩,⟨Z1188,(R Z5205 u22 22),Z1188,Z1188⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z6402,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨Z3373,(R Z7096 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4780 u72 72) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1408 26),(R (R Z5395 u22 22) u124 124),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2528 113),(R Z6639 u40 40),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3637,(R (R Z7220 u40 40) u82 82),Z3637,Z3637⟩⟩,⟨⟨Z689,(R (R Z4917 u76 76) u112 112),Z689,Z689⟩,⟨(R u102 Z1756 102),(R Z5702 u112 112),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u127 Z2841 127),(R Z6774 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3868,(R (R Z7400 u88 88) u94 94),Z3868,Z3868⟩⟩,⟨⟨Z938,(R (R Z5053 u76 76) u112 112),Z938,Z938⟩,⟨Z2083,(R Z6102 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3165 127),(R Z6941 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨Z4148,(R Z7611 u58 58),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4644 u124 124),(R (R Z7818 u40 40) u44 44),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1274,Z5267,Z1274,Z1274⟩,⟨Z2345,Z6479,Z2345,Z2345⟩,⟨Z3451,(R Z7120 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u26 Z473 26),(R Z4800 u72 72),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1471,(R (R Z5415 u22 22) u124 124),Z1471,Z1471⟩,⟨(R u49 Z2551 49),(R (R Z6686 u44 44) u58 58),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3683,(R (R (R Z7247 u58 58) u82 82) u94 94),Z3683,Z3683⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4944 u22 22) u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R Z5828 u112 112),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52)⟩,⟨(R u49 Z2929 49),(R Z6822 u40 40),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨(R (R Z3976 u72 72) u76 76),(R (R Z7482 u44 44) u58 58),(R (R Z3976 u72 72) u76 76),(R (R Z3976 u72 72) u76 76)⟩⟩,⟨⟨Z972,(R Z5076 u22 22),Z972,Z972⟩,⟨Z2131,Z6155,Z2131,Z2131⟩,⟨(R u63 Z3235 63),(R (R Z6991 u58 58) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩,⟨(R Z4245 u124 124),Z7656,(R Z4245 u124 124),(R Z4245 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26852 ok26852)
