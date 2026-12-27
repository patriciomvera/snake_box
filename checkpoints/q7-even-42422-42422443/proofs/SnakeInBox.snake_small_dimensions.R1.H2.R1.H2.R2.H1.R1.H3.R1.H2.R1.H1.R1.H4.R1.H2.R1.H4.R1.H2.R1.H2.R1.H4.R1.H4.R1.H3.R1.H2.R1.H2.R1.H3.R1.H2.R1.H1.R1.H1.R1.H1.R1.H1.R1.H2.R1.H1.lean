import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s15706 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 120956211920944) (lf 57349) (lf 57349)) (lf 7010609527555859234970) (lf 136355885498596) (lf 105012487913480)) (node (node (lf 10537279629) (lf 14496170020) (lf 10537279629) (lf 10537279629)) (lf 14832722117) (lf 1056863) (lf 122608700391460)) (node (node (lf 14698373275) (lf 9002893911361545863218) (lf 14698373275) (lf 14698373275)) (lf 14832853149) (lf 3408193) (lf 118760075132988)) (node (lf 129205167055019) (lf 1941613) (lf 105562780467216) (lf 6567671468958578475016))) (node (node (node (lf 4630814725) (lf 1062952876085444668) (lf 4630814725) (lf 4630814725)) (lf 139101174472861) (lf 2039929) (lf 860280996711710732)) (node (node (lf 44533509398541) (lf 972886382303821862) (lf 44533509398541) (lf 44533509398541)) (lf 100949364644900102929465358) (lf 9445859000902036996286) (lf 134153237332004)) (node (node (lf 121508719730829) (lf 1098997068951617596) (lf 121508719730829) (lf 121508719730829)) (lf 1925351) (lf 3359055) (lf 122610043633734)) (node (lf 1071961176664260750) (lf 16175194343) (lf 100067235512366) (lf 1098953083654111240))) (node (node (node (lf 13355835527) (lf 1098993767732379730) (lf 13355835527) (lf 13355835527)) (lf 96718788228421268288176160) (lf 16980599019) (lf 12819005476)) (node (node (lf 14161191059) (lf 103361072824368) (lf 14161191059) (lf 14161191059)) (lf 133055538446547) (lf 3219847) (lf 105014769811498)) (node (node (lf 1564827) (lf 120960775323728) (lf 1564827) (lf 1564827)) (lf 15906676933) (lf 3195245) (lf 1062972121162809418)) (node (lf 133053122240658) (lf 140753663541484) (lf 1753174) (lf 846753699786522636))) (node (node (node (lf 10403029131) (lf 118759201587236) (lf 10403029131) (lf 10403029131)) (lf 14564253893) (lf 139105067180253) (lf 14967046292)) (node (node (lf 14429642899) (lf 129749620490288) (lf 14429642899) (lf 14429642899)) (lf 9076798002144061571222) (lf 3227941) (lf 1004410480989077554)) (node (lf 105563922071696) (lf 1621361843598311524) (lf 3375485) (lf 122609640210514)) (node (lf 9076653868811560468630) (lf 16577880243) (lf 8855419053356566134862) (lf 103364025614372)))) (node (node (node (node (lf 1106053) (lf 846774596413128754) (lf 1106053) (lf 1106053)) (lf 9224227823600260169882) (lf 8121147479) (lf 1004423672310235144)) (node (node (lf 5301985295) (lf 990907372917112868) (lf 5301985295) (lf 5301985295)) (lf 15906463885) (lf 2105583) (lf 122609103093796)) (node (node (lf 86322065875085) (lf 1098997068280528946) (lf 86322065875085) (lf 86322065875085)) (lf 1826911) (lf 3547567) (lf 107764957970500)) (node (lf 128654538793098) (lf 1639378441399517284) (lf 8855364976076177129488) (lf 81372987555848))) (node (node (node (lf 10000375941) (lf 990899680093896772) (lf 10000375941) (lf 10000375941)) (lf 138551351550108) (lf 1693423836756623464) (lf 1004410478438940684)) (node (node (lf 88520417976457) (lf 93463857463338) (lf 88520417976457) (lf 88520417976457)) (lf 131405532717199) (lf 8658034753) (lf 860290894061338662)) (node (node (lf 8117414157133615939724) (lf 118760409792580) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1876069) (lf 3490127) (lf 1062958376529264710)) (node (lf 62126769446959) (lf 16040943791) (lf 131953073193006) (lf 81373255991308))) (node (node (node (lf 1122313) (lf 129752305074280) (lf 1122313) (lf 1122313)) (lf 1613893) (lf 16846315707) (lf 122606956216362)) (node (node (lf 14161240211) (lf 107757508788272) (lf 14161240211) (lf 14161240211)) (lf 1089990970954113170) (lf 3244301) (lf 108864469516336)) (node (node (lf 1826967) (lf 990907373722501202) (lf 1826967) (lf 1826967)) (lf 7047274567) (lf 3375473) (lf 14497079376)) (node (lf 7852236851) (lf 17181843694) (lf 1966192) (lf 990868890009862156))) (node (node (node (lf 11476885643) (lf 103359462211620) (lf 11476885643) (lf 11476885643)) (lf 14497136836) (lf 141304224653533) (lf 129757338566764)) (node (node (lf 18790744086) (lf 14496366640) (lf 18790744086) (lf 18790744086)) (lf 16644776150) (lf 3309863) (lf 945860937054306354)) (node (lf 1324114369164140550) (lf 8255266891) (lf 3383707) (lf 129756869156972)) (node (lf 16644571318) (lf 9224480056519836713138) (lf 131956025983066) (lf 14496727076)))) (node (node (node (node (lf 1204359) (lf 1062947378527305778) (lf 1204359) (lf 1204359)) (lf 68723570860061) (lf 16712130775) (lf 1062972116733624328)) (node (node (lf 13892706443) (lf 1098999263142838308) (lf 13892706443) (lf 13892706443)) (lf 15906611341) (lf 2056431) (lf 122609640030244)) (node (node (lf 88521223348365) (lf 972888582803505212) (lf 88521223348365) (lf 88521223348365)) (lf 1827023) (lf 3293509) (lf 107764958167108)) (node (lf 26941189349415) (lf 16980517101) (lf 8855419019271705673744) (lf 81372988112904))) (node (node (node (lf 2617319431) (lf 115458653700176) (lf 2617319431) (lf 2617319431)) (lf 516143) (lf 141303956283609) (lf 105012756348940)) (node (node (lf 87970662170764) (lf 97861903990832) (lf 87970662170764) (lf 87970662170764)) (lf 1071978770998018190) (lf 17249050817) (lf 105014501376038)) (node (node (lf 86441664369572614215221262) (lf 945863680867319876) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 7047258149) (lf 3162467) (lf 111063492853834)) (node (lf 1466419) (lf 8855513644349823500462) (lf 105565599039546) (lf 81373256351756))) (node (node (node (lf 9731907717) (lf 107756703318052) (lf 9731907717) (lf 9731907717)) (lf 1468229558850871302) (lf 68727329366109) (lf 107764958527556)) (node (node (lf 10470203538) (lf 107759119401008) (lf 10470203538) (lf 10470203538)) (lf 7852499013) (lf 3375385) (lf 12818448432)) (node (node (lf 1318945) (lf 1098999263142936668) (lf 1318945) (lf 1318945)) (lf 16040911015) (lf 3375481) (lf 12818645072)) (node (lf 169332575797284) (lf 7852679219) (lf 138554572243056) (lf 972880883000770572))) (node (node (node (lf 1206973497100812292) (lf 1098981670956531748) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 1486237360290619402) (lf 139104664395965) (lf 105014769303588)) (node (node (lf 6107144219) (lf 1098999263142838320) (lf 6107144219) (lf 6107144219)) (lf 9224371956933029675162) (lf 3424565) (lf 105015306682418)) (node (lf 12282290311) (lf 15906726091) (lf 85771570872336) (lf 122610311299164)) (node (lf 94905178124558541550600218) (lf 8121131109) (lf 122605479723016) (lf 91269397610534)))) (node (node (node (node (lf 872488965) (lf 909830488754569276) (lf 872488965) (lf 872488965)) (lf 8389107741) (lf 16577781975) (lf 105012755988492)) (node (node (lf 7600842263877932630150) (lf 118758396264486) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 129757137682572) (lf 2023647) (lf 122610311200804)) (node (node (lf 121508719763613) (lf 1098981670956695612) (lf 121508719763613) (lf 121508719763613)) (lf 1594336947366314084) (lf 3293511) (lf 909835989198389318)) (node (lf 131403384971407) (lf 7584211023) (lf 105563585773596) (lf 945830694041813000))) (node (node (node (lf 10134560903) (lf 129752305074256) (lf 10134560903) (lf 10134560903)) (lf 1564847) (lf 1153058410315284696) (lf 1004423672578670604)) (node (node (lf 5570453523) (lf 882808885621522480) (lf 5570453523) (lf 5570453523)) (lf 63228026216531) (lf 1157563659344281792) (lf 882810541734133802)) (node (node (lf 1564833) (lf 1098986069003403332) (lf 1564833) (lf 1564833)) (lf 7852564549) (lf 3178857) (lf 122610043666506)) (node (lf 133602945163411) (lf 62129722499121) (lf 131954281152576) (lf 76969035464716))) (node (node (node (lf 2885787659) (lf 6979715108) (lf 2885787659) (lf 2885787659)) (lf 13893165191) (lf 114852675792889672658419772) (lf 14966489168)) (node (node (lf 450583) (lf 118760812396592) (lf 450583) (lf 450583)) (lf 135804250415303) (lf 3440927) (lf 12818645040)) (node (lf 4362346513) (lf 1108016365720617126) (lf 3539321) (lf 134153237332048)) (node (lf 12282388631) (lf 16846332147) (lf 113262583201856) (lf 990910674673303564))) (node (node (node (lf 86321394720907) (lf 1062957271447273508) (lf 86321394720907) (lf 86321394720907)) (lf 15772278987) (lf 9445872513900345000124) (lf 105015306240036)) (node (node (lf 12550627475) (lf 7231970451485188653106) (lf 12550627475) (lf 12550627475)) (lf 8389369947) (lf 3522871) (lf 1098976173398679602)) (node (lf 1360008) (lf 16846250187) (lf 1179664) (lf 134155384815720)) (node (lf 103916399583387) (lf 139104933028069) (lf 122604673695752) (lf 108861583835184))))) (node (node (node (node (node (lf 90117) (lf 9932963888) (lf 90117) (lf 90117)) (lf 9224227824150620029098) (lf 138554908754148) (lf 122604673957896)) (node (node (lf 702640716170477700) (lf 6979977252) (lf 702640716170477700) (lf 702640716170477700)) (lf 15906463941) (lf 115457138689183988937637950) (lf 108864469516324)) (node (node (lf 1286173) (lf 8707773027779420438578) (lf 1286173) (lf 1286173)) (lf 139103053766813) (lf 3440961) (lf 891820491177246788)) (node (lf 129204361715851) (lf 13429788193594314408036) (lf 7896134284241535614992) (lf 972854494452875272))) (node (node (node (lf 9463472261) (lf 1098981673104474172) (lf 9463472261) (lf 9463472261)) (lf 105565801365660) (lf 70926621122665) (lf 105012756086796)) (node (node (lf 44533509398537) (lf 8117459196424061763622) (lf 44533509398537) (lf 44533509398537)) (lf 100949364644900102929432590) (lf 8658067577) (lf 860280998456541222)) (node (node (lf 6936696433977169445004) (lf 9003002003250161090620) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1990887) (lf 3408207) (lf 1004423676470984774)) (node (lf 1071961176664227982) (lf 16175194319) (lf 102266258800686) (lf 882780299124572168))) (node (node (node (lf 11208417415) (lf 120960775782492) (lf 11208417415) (lf 11208417415)) (lf 12953559201) (lf 16980599003) (lf 14966489124)) (node (node (lf 12013723795) (lf 1062952873400696880) (lf 12013723795) (lf 12013723795)) (lf 119861130453138) (lf 3211529) (lf 1062972119015325738)) (node (node (lf 1826971) (lf 14496366672) (lf 1826971) (lf 1826971)) (lf 16443547845) (lf 3244397) (lf 1099000918181838922)) (node (lf 133053390676114) (lf 140753663541484) (lf 131955757547606) (lf 882782497342357516))) (node (node (node (lf 11476770955) (lf 990889780730806308) (lf 11476770955) (lf 11476770955)) (lf 13356277897) (lf 139105067180221) (lf 122610311659612)) (node (node (lf 12282159239) (lf 134148203872304) (lf 12282159239) (lf 12282159239)) (lf 9076798002144061472918) (lf 3309861) (lf 891817741525762098)) (node (lf 160535408844804) (lf 1925227) (lf 3391869) (lf 1062972121699680338)) (node (lf 1581239) (lf 16846315731) (lf 136353267253326) (lf 107762072191012)))) (node (node (node (node (lf 1138821) (lf 97866467639346) (lf 1138821) (lf 1138821)) (lf 1548349) (lf 8121147447) (lf 105012488110088)) (node (node (lf 11745239183) (lf 1098993765584617508) (lf 11745239183) (lf 11745239183)) (lf 15906611397) (lf 2105567) (lf 12818448420)) (node (node (lf 121506572230805) (lf 9003001997752602951730) (lf 121506572230805) (lf 121506572230805)) (lf 778319) (lf 3178821) (lf 122608700489796)) (node (lf 128655344099466) (lf 16175177963) (lf 117657408552976) (lf 81372987654152))) (node (node (node (lf 13221601413) (lf 1098986071150985284) (lf 13221601413) (lf 13221601413)) (lf 532543) (lf 136905775554777) (lf 891817738975625228)) (node (node (lf 720655664502898824) (lf 118758664699946) (lf 720655664502898824) (lf 720655664502898824)) (lf 1071978770998051014) (lf 8657969217) (lf 1004410480183771174)) (node (node (lf 8117414155484147122316) (lf 107759119499332) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7315726437) (lf 3539279) (lf 1062972120894373958)) (node (lf 62125695688721) (lf 16040911055) (lf 138550143057966) (lf 81373256089612))) (node (node (node (lf 1188959098322862084) (lf 134150351650920) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 178127595151364) (lf 16846250203) (lf 14966489136)) (node (node (lf 14161436819) (lf 945863679390810160) (lf 14161436819) (lf 14161436819)) (lf 6241804357) (lf 3293453) (lf 122608834625584)) (node (node (lf 1564815) (lf 1098993765584797778) (lf 1564815) (lf 1564815)) (lf 7047274535) (lf 3441009) (lf 14967046224)) (node (lf 7852154917) (lf 17181843692) (lf 2031736) (lf 1062926485121531916))) (node (node (node (lf 13624500363) (lf 118759872757796) (lf 13624500363) (lf 13624500363)) (lf 13289160840) (lf 141304224653501) (lf 134153237594228)) (node (node (lf 153933775552520) (lf 129756868476976) (lf 153933775552520) (lf 153933775552520)) (lf 51133398278219) (lf 3162411) (lf 118760075051058)) (node (lf 12282355879) (lf 7181262891) (lf 3473791) (lf 129757339123820)) (node (lf 1531963) (lf 2007157) (lf 136355548954736) (lf 9932963876)))) (node (node (node (node (lf 1204363) (lf 1098976175546335282) (lf 1204363) (lf 1204363)) (lf 4362575901) (lf 16712130743) (lf 1098983321566609416)) (node (node (lf 11745222791) (lf 129749620686884) (lf 11745222791) (lf 11745222791)) (lf 129757137682628) (lf 2056415) (lf 14497079332)) (node (node (lf 103914654638229) (lf 118759872921660) (lf 103914654638229) (lf 103914654638229)) (lf 843877) (lf 3342661) (lf 122608700686404)) (node (lf 91277957943850287122137102) (lf 16980484325) (lf 136349106503696) (lf 1062930885047582728))) (node (node (node (lf 4764803079) (lf 14496727120) (lf 4764803079) (lf 4764803079)) (lf 1581247) (lf 17249018101) (lf 1004418175020449804)) (node (node (lf 87970662170760) (lf 118759201587248) (lf 87970662170760) (lf 87970662170760)) (lf 62127843434513) (lf 17249018097) (lf 1062972118746890278)) (node (node (lf 1319067) (lf 1098997069488488516) (lf 1319067) (lf 1319067)) (lf 7852630117) (lf 3195235) (lf 122609103142986)) (node (lf 3959873587) (lf 1974385) (lf 1523770) (lf 81373256548364))) (node (node (node (lf 1122437) (lf 5369102372) (lf 1122437) (lf 1122437)) (lf 1468229559387742214) (lf 68727329366077) (lf 122608701046852)) (node (node (lf 10000416900) (lf 1098986069003108400) (lf 10000416900) (lf 10000416900)) (lf 1761367) (lf 3490073) (lf 14965932080)) (node (node (lf 270365) (lf 1099008059235991656) (lf 270365) (lf 270365)) (lf 16577781959) (lf 3424633) (lf 14966128720)) (node (lf 11437512784544503578646) (lf 8255332403) (lf 138555109113976) (lf 882782498147827724))) (node (node (node (lf 1206980094371930122) (lf 107757508788260) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 1486246156383641610) (lf 139104127525053) (lf 122606955348004)) (node (node (lf 10537361547) (lf 129749620686896) (lf 10537361547) (lf 10537361547)) (lf 9224371956933029609626) (lf 3359031) (lf 1062954527366152242)) (node (lf 15503646887) (lf 15906726059) (lf 95667175669776) (lf 1062972122370768988)) (node (lf 103916399648939) (lf 991349) (lf 122604673597448) (lf 97866467393584)))) (node (node (node (node (lf 2483101701) (lf 103364025778236) (lf 2483101701) (lf 2483101701)) (lf 106115557187741) (lf 16577781943) (lf 122604942032908)) (node (node (lf 1187857) (lf 972880884745601062) (lf 1187857) (lf 1187857)) (lf 1062970471896088716) (lf 2023615) (lf 12818645028)) (node (node (lf 103914386137229) (lf 972892980850081852) (lf 103914386137229) (lf 103914386137229)) (lf 1892581) (lf 3162443) (lf 1004413780866187334)) (node (lf 131403384938639) (lf 7584210991) (lf 1277980) (lf 118756382998536))) (node (node (node (lf 11208302727) (lf 134150351650896) (lf 11208302727) (lf 11208302727)) (lf 1581121) (lf 8389615675) (lf 105012756545548)) (node (node (lf 10134659219) (lf 103359462211632) (lf 10134659219) (lf 10134659219)) (lf 63228026183699) (lf 3162371) (lf 891817740988891178)) (node (node (lf 1826977) (lf 9003074065242245660740) (lf 1826977) (lf 1826977)) (lf 7852564517) (lf 3211625) (lf 1004423676739420234)) (node (lf 133603213598867) (lf 62129454063665) (lf 136352327729216) (lf 118756651335692))) (node (node (node (lf 5033271307) (lf 129749620228132) (lf 5033271307) (lf 5033271307)) (lf 15503909063) (lf 114852675792886373586534460) (lf 115461539922002)) (node (node (lf 712727) (lf 115454224498736) (lf 712727) (lf 712727)) (lf 119311441649815) (lf 3522847) (lf 129755190755376)) (node (lf 10805813393) (lf 66528037642343) (lf 3187075) (lf 134155384815696)) (node (lf 16577388723) (lf 16443662547) (lf 8855365002464456196160) (lf 9003074034455920082956))) (node (node (node (lf 9731940491) (lf 1098986069003108388) (lf 9731940491) (lf 9731940491)) (lf 13893197963) (lf 9445872513899808129212) (lf 122607492284452)) (node (node (lf 14698111123) (lf 846774591849726002) (lf 14698111123) (lf 14698111123)) (lf 68725718605853) (lf 3359035) (lf 1099000916571226162)) (node (lf 1342130966160039946) (lf 16846250155) (lf 131951059927056) (lf 1099008066416705644)) (node (lf 138001394393259) (lf 1135043461982863588) (lf 891817738707189768) (lf 9932767280))))) (node (node (node (node (node (lf 90119) (lf 129752305074224) (lf 90119) (lf 90119)) (lf 9224227824150620029082) (lf 138555110105316) (lf 1004418174752014344)) (node (node (lf 3154255887) (lf 129749620490276) (lf 3154255887) (lf 3154255887)) (lf 13624713357) (lf 2105595) (lf 122608834625572)) (node (node (lf 51131384569869) (lf 118759201833010) (lf 51131384569869) (lf 51131384569869)) (lf 16980353181) (lf 3506497) (lf 1004411581708681284)) (node (lf 102266259726474) (lf 13429788193594314408036) (lf 8043708236831480463376) (lf 8117197971152999383048))) (node (node (node (lf 10000343173) (lf 945863683820109892) (lf 10000343173) (lf 10000343173)) (lf 138551351550138) (lf 13872528070710259515496) (lf 860285394758287372)) (node (node (lf 82209907429036952849072140) (lf 118758396723238) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 131405532717255) (lf 8658067569) (lf 122606686961702)) (node (node (lf 8117288054694580748428) (lf 1062952873401057340) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1990891) (lf 3440975) (lf 108864469794886)) (node (lf 8781505959233624260750) (lf 16175194287) (lf 105564793733166) (lf 118756383260680))) (node (node (node (lf 13355901063) (lf 134154915315828) (lf 13355901063) (lf 13355901063)) (lf 17248559293) (lf 16980598971) (lf 105014501736486)) (node (node (lf 14161207443) (lf 1098981670956531760) (lf 14161207443) (lf 14161207443)) (lf 133055269986450) (lf 3293449) (lf 107764957872176)) (node (node (lf 1237135) (lf 129756868477008) (lf 1237135) (lf 1237135)) (lf 134156258156740) (lf 3309933) (lf 115461539381328)) (node (lf 1089973376620322962) (lf 16175186156) (lf 1785946) (lf 76971183046668))) (node (node (node (lf 13624254603) (lf 97863514603556) (lf 13624254603) (lf 13624254603)) (lf 14564253833) (lf 141304224719085) (lf 14966489192)) (node (node (lf 14429642887) (lf 118761349333040) (lf 14429642887) (lf 14429642887)) (lf 9076798001593970114710) (lf 3326245) (lf 909832140035276850)) (node (lf 1368103) (lf 7315742795) (lf 3416479) (lf 122610312216668)) (node (lf 2039991) (lf 16846315699) (lf 138552290541646) (lf 9932767268)))) (node (node (node (node (lf 1204357) (lf 118759202390066) (lf 1204357) (lf 1204357)) (lf 4362575931) (lf 16712130803) (lf 122604674154504)) (node (node (lf 13892722831) (lf 120960775323684) (lf 13892722831) (lf 13892722831)) (lf 14832672909) (lf 2105535) (lf 14965932068)) (node (node (lf 103914386186381) (lf 9002893916859104002108) (lf 103914386186381) (lf 103914386186381)) (lf 1827035) (lf 3195205) (lf 1004418178778546244)) (node (lf 1053944579064422538) (lf 16980484331) (lf 8855401004873196158992) (lf 801722106659618824))) (node (node (node (lf 13221666949) (lf 1098987170662613062) (lf 13221666949) (lf 13221666949)) (lf 516155) (lf 16712130805) (lf 1004411577950584844)) (node (node (lf 720655664502898824) (lf 846774590507466800) (lf 720655664502898824) (lf 720655664502898824)) (lf 999912930287337614) (lf 17249050873) (lf 909832139229970470)) (node (node (lf 8117414157133615890572) (lf 1062957271447371844) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7852597349) (lf 3318163) (lf 1098987173548294214)) (node (lf 62126769446929) (lf 16040911023) (lf 117659958689846) (lf 846758103201841164))) (node (node (node (lf 9731907719) (lf 1099008061383540844) (lf 9731907719) (lf 9731907719)) (lf 1876165) (lf 16846119099) (lf 122607493087282)) (node (node (lf 7748434236364146507923) (lf 118760409694256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852499027) (lf 3326221) (lf 111063492804656)) (node (node (lf 1826959) (lf 120960775422044) (lf 1826959) (lf 1826959)) (lf 6912794663) (lf 3482023) (lf 120959097602128)) (node (lf 7852236837) (lf 1990771) (lf 2064508) (lf 1098955282677366796))) (node (node (node (lf 7453250302387237781643) (lf 990895278289027108) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 14497136776) (lf 139104664527069) (lf 134155385077876)) (node (node (lf 1269787) (lf 134154915053616) (lf 1269787) (lf 1269787)) (lf 9224371956933029675210) (lf 3359023) (lf 122610043469874)) (node (lf 11745419399) (lf 16040960235) (lf 3506559) (lf 134154915668084)) (node (lf 67623924949019) (lf 8389599349) (lf 138554572243056) (lf 129752305074212)))) (node (node (node (node (lf 80273610948740) (lf 882808890990297148) (lf 80273610948740) (lf 80273610948740)) (lf 8389140541) (lf 16577880279) (lf 1099000913752653832)) (node (node (lf 13892706439) (lf 134148204068900) (lf 13892706439) (lf 13892706439)) (lf 120959836651660) (lf 2056383) (lf 14967046180)) (node (node (lf 121506840682645) (lf 103361072988220) (lf 121506840682645) (lf 121506840682645)) (lf 876645) (lf 3162439) (lf 1062972120760156228)) (node (lf 96218744414351) (lf 1135039063399416036) (lf 138548129792016) (lf 1098959682066612232))) (node (node (node (lf 4765048839) (lf 120956211920976) (lf 4765048839) (lf 4765048839)) (lf 1564859) (lf 16712114393) (lf 118760074739724)) (node (node (lf 87970662154376) (lf 97863514603568) (lf 87970662154376) (lf 87970662154376)) (lf 6107619411) (lf 17249018049) (lf 122606955397162)) (node (node (lf 1319063) (lf 990899677141106756) (lf 1319063) (lf 1319063)) (lf 7315693637) (lf 3228003) (lf 1004418179181199434)) (node (lf 102816619585683) (lf 62129722695761) (lf 138550948364346) (lf 1062930885316018188))) (node (node (node (lf 1187977) (lf 14495907876) (lf 1187977) (lf 1187977)) (lf 14430101703) (lf 68727329235005) (lf 122608835264582)) (node (node (lf 85771907383428) (lf 118760543928368) (lf 85771907383428) (lf 85771907383428)) (lf 119311441748167) (lf 3490077) (lf 122609640030256)) (node (lf 270353) (lf 16577781927) (lf 3449251) (lf 129755190755408)) (node (lf 11437512784544503480342) (lf 7718199347) (lf 8855364992568851546158) (lf 118756651696140))) (node (node (node (lf 1206980094170578948) (lf 945863679390810148) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1486246157188947978) (lf 9445872513900345131228) (lf 12818186276)) (node (node (lf 12550643867) (lf 134148204068912) (lf 12550643867) (lf 12550643867)) (lf 9224371956382669815962) (lf 3424567) (lf 1062972119552196658)) (node (lf 1035927981531652230) (lf 16040943819) (lf 105562780467216) (lf 129755190755432)) (node (lf 103916399648923) (lf 1024117) (lf 860280996443275272) (lf 103364025614384)))) (node (node (node (node (lf 2483134469) (lf 118759873478716) (lf 2483134469) (lf 2483134469)) (lf 139101174472891) (lf 16577650871) (lf 860278797688422412)) (node (node (lf 26939175837705) (lf 882796791798988838) (lf 26939175837705) (lf 26939175837705)) (lf 129757137633420) (lf 1958111) (lf 129755190755364)) (node (node (lf 121506572181645) (lf 118759873118268) (lf 121506572181645) (lf 121506572181645)) (lf 1925349) (lf 3195211) (lf 108864469598278)) (node (lf 855780147877691534) (lf 7449960495) (lf 138548935098396) (lf 990866690986606600))) (node (node (node (lf 13355786375) (lf 118761349873746) (lf 13355786375) (lf 13355786375)) (lf 11806208975238779502624) (lf 114248065300118170422165562) (lf 122604942589964)) (node (node (lf 10403094675) (lf 118759872757808) (lf 10403094675) (lf 10403094675)) (lf 133605361377491) (lf 3187075) (lf 105014769614890)) (node (node (lf 1269911) (lf 118760544206918) (lf 1269911) (lf 1269911)) (lf 6778560549) (lf 3342697) (lf 111063493050442)) (node (lf 102266796662930) (lf 111225898279995991999184976) (lf 138551351017536) (lf 1062926485121433612))) (node (node (node (lf 5033517067) (lf 134148203610148) (lf 5033517067) (lf 5033517067)) (lf 14430036103) (lf 139105067245805) (lf 122609640570962)) (node (node (lf 3691175955) (lf 14496170032) (lf 3691175955) (lf 3691175955)) (lf 9076798002144061571270) (lf 3178789) (lf 129757338239024)) (node (lf 12953329821) (lf 13282196226605860044900) (lf 3219847) (lf 122610043732050)) (node (lf 12282290327) (lf 16443662515) (lf 131954281152576) (lf 9932505124))) (node (node (node (lf 10537246859) (lf 1062960569982205988) (lf 10537246859) (lf 10537246859)) (lf 15772246155) (lf 9335178535360133824700) (lf 105015977410596)) (node (node (lf 12550627467) (lf 972880885550907442) (lf 12550627467) (lf 12550627467)) (lf 8389369885) (lf 3350935) (lf 882810542942093372)) (node (lf 1342130966965346314) (lf 15772246187) (lf 136349106503696) (lf 666609719791681544)) (node (lf 102816351084699) (lf 1135043461982863588) (lf 909832137216704520) (lf 115458653700144))))) (node (node (node (node (node (lf 1161938600137375748) (lf 134150351650864) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 9224227824150619963546) (lf 2023543) (lf 122610043125768)) (node (node (lf 5301739535) (lf 134148203872292) (lf 5301739535) (lf 5301739535)) (lf 15906611403) (lf 2105591) (lf 111063492804644)) (node (node (lf 10478020867438799962124) (lf 1098976173398556722) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 138553297944732) (lf 3522881) (lf 1004413780731969604)) (node (lf 128655344124075) (lf 1639371844329750628) (lf 113259361976336) (lf 9002641686692668473352))) (node (node (node (lf 13221568645) (lf 118760410349636) (lf 13221568645) (lf 13221568645)) (lf 138551150198940) (lf 1693423836756623476) (lf 1004406080392364044)) (node (node (lf 79724190736521) (lf 882798990016774186) (lf 79724190736521) (lf 79724190736521)) (lf 113813078204559) (lf 8658034801) (lf 860285396503117862)) (node (node (lf 8117414157133615939732) (lf 891820483728162884) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 133056612319460) (lf 3457359) (lf 122608834904134)) (node (lf 35737416622097) (lf 16040943823) (lf 1425454) (lf 990866690986868744))) (node (node (node (lf 13356032135) (lf 1098999265290518620) (lf 13356032135) (lf 13356032135)) (lf 1153027620231151776) (lf 16846315739) (lf 122606687780902)) (node (node (lf 12013756563) (lf 909834881834975280) (lf 12013756563) (lf 12013756563)) (lf 133055538421906) (lf 3326217) (lf 122608700391472)) (node (node (lf 1564823) (lf 134154915053648) (lf 1564823) (lf 1564823)) (lf 1892455) (lf 3342701) (lf 122609640030288)) (node (lf 4094058533) (lf 140753663541484) (lf 131956025983066) (lf 118756651433996))) (node (node (node (lf 11476787339) (lf 882808885621522468) (lf 11476787339) (lf 11476787339)) (lf 14564237449) (lf 141304224719037) (lf 129755191083116)) (node (node (lf 14429905047) (lf 120960775323696) (lf 14429905047) (lf 14429905047)) (lf 16711885015) (lf 3162407) (lf 105015306485810)) (node (lf 1324114368627269638) (lf 7315742763) (lf 3359103) (lf 14967046248)) (node (lf 2040001) (lf 16309182643) (lf 131955757547606) (lf 115458653700132)))) (node (node (node (node (lf 1138823) (lf 97866467835954) (lf 1138823) (lf 1138823)) (lf 8389107771) (lf 16712130791) (lf 1062954524547579912)) (node (node (lf 11745222795) (lf 134154915053604) (lf 11745222795) (lf 11745222795)) (lf 15906414733) (lf 2056439) (lf 115461539381284)) (node (node (lf 121508719730843) (lf 972886383780216892) (lf 121508719730843) (lf 121508719730843)) (lf 1827031) (lf 3227973) (lf 1004423676336767044)) (node (lf 1433647) (lf 16175177957) (lf 119856431841296) (lf 846758102933405704))) (node (node (node (lf 882786900221427845) (lf 1098989369685868618) (lf 882786900221427845) (lf 882786900221427845)) (lf 516151) (lf 16712130777) (lf 909832137485139980)) (node (node (lf 79724123619464) (lf 882803388063301680) (lf 79724123619464) (lf 79724123619464)) (lf 1071978770998050958) (lf 17249050865) (lf 1004413778718703654)) (node (node (lf 221207) (lf 1098986069003206724) (lf 221207) (lf 221207)) (lf 7047258181) (lf 3514795) (lf 1099000917913403462)) (node (lf 1369155863667154990) (lf 16040714415) (lf 1490998) (lf 882786900220870668))) (node (node (node (lf 1122439) (lf 103358119936036) (lf 1122439) (lf 1122439)) (lf 1613957) (lf 2072701) (lf 122608164175932)) (node (node (lf 85771907383428) (lf 990899676335603760) (lf 85771907383428) (lf 85771907383428)) (lf 7852417093) (lf 3490065) (lf 122609103093808)) (node (node (lf 8191210140627507527822) (lf 129756868477032) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 16040911047) (lf 3252619) (lf 122610311200848)) (node (lf 169332575797298) (lf 7852679251) (lf 136355548954736) (lf 8707664920497642422284))) (node (node (node (lf 1155085) (lf 103361072824356) (lf 1155085) (lf 1155085)) (lf 14497120392) (lf 139104664527037) (lf 105014500835364)) (node (node (lf 3959660571) (lf 1062970465587003440) (lf 3959660571) (lf 3959660571)) (lf 8191345281055680184474) (lf 3211569) (lf 990896933328093234)) (node (lf 15503581351) (lf 16846266603) (lf 3539327) (lf 134155385634932)) (node (lf 94905178124558541550665754) (lf 8389599349) (lf 14966489151) (lf 134150351650852)))) (node (node (node (node (lf 1089541) (lf 891816090245054524) (lf 1089541) (lf 1089541)) (lf 68723839311901) (lf 16577880247) (lf 122605479755788)) (node (node (lf 13892968591) (lf 1099008059235991588) (lf 13892968591) (lf 13892968591)) (lf 129755929673868) (lf 2023663) (lf 120959097602084)) (node (node (lf 103914654638221) (lf 1062952873400860732) (lf 103914654638221) (lf 103914654638221)) (lf 876647) (lf 3211591) (lf 1098986074036666436)) (node (lf 131403384971431) (lf 1957999) (lf 102265050841116) (lf 882780298319101960))) (node (node (node (lf 9597689991) (lf 9932963920) (lf 9597689991) (lf 9597689991)) (lf 1564855) (lf 17249018073) (lf 122610043158540)) (node (node (lf 1204243) (lf 1062947375842476080) (lf 1204243) (lf 1204243)) (lf 7718264915) (lf 17248952513) (lf 860285396771553322)) (node (node (lf 1319055) (lf 1062957271447568452) (lf 1319055) (lf 1319055)) (lf 7315693605) (lf 3309923) (lf 118760813355082)) (node (lf 133603213631667) (lf 62129722695729) (lf 1572928) (lf 1098959682335047692))) (node (node (node (lf 1138699) (lf 120952453464100) (lf 1138699) (lf 1138699)) (lf 15503843527) (lf 68726792364093) (lf 122609103700042)) (node (node (lf 10470203524) (lf 111056043720752) (lf 10470203524) (lf 10470203524)) (lf 135804250415315) (lf 3359007) (lf 14497079344)) (node (lf 532513) (lf 15503777959) (lf 3506553) (lf 129757338239056)) (node (lf 12282388647) (lf 16577896691) (lf 117659958689846) (lf 990868890010124300))) (node (node (node (lf 1206980094371930116) (lf 990899676335603748) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 14698537163) (lf 9445872513900345131196) (lf 14965669924)) (node (node (lf 14698127515) (lf 1099008059235991600) (lf 14698127515) (lf 14698127515)) (lf 1810525) (lf 3506487) (lf 1098983324385181746)) (node (lf 1368201) (lf 16040943787) (lf 117657408552976) (lf 134153237332072)) (node (lf 138001394393267) (lf 139104933028083) (lf 105012487651336) (lf 107762072191024)))) (node (node (node (node (lf 4630618117) (lf 103364025974844) (lf 4630618117) (lf 4630618117)) (lf 139100906021021) (lf 9150697582724241866934) (lf 1004393985764278284)) (node (node (lf 44531361882121) (lf 7748524314949199642662) (lf 44531361882121) (lf 44531361882121)) (lf 44535523139655) (lf 1958079) (lf 129757338239012)) (node (node (lf 121508719730837) (lf 1062968271932588092) (lf 121508719730837) (lf 121508719730837)) (lf 1990885) (lf 3342667) (lf 1004418178912763974)) (node (lf 1071961176664260774) (lf 16175194347) (lf 131951865233436) (lf 1062924286098276360))) (node (node (node (lf 11208351879) (lf 990907376675291218) (lf 11208351879) (lf 11208351879)) (lf 11806492703664705601568) (lf 16980599027) (lf 1099000914021089292)) (node (node (lf 12013707411) (lf 990895278289027120) (lf 12013707411) (lf 12013707411)) (lf 133605092909203) (lf 3195139) (lf 118760074985514)) (node (node (lf 1269903) (lf 9003074068540780544074) (lf 1269903) (lf 1269903)) (lf 16443613413) (lf 3178861) (lf 122609103339594)) (node (lf 133053390700723) (lf 111225898279995991730552880) (lf 1687630) (lf 801717702841729036))) (node (node (node (lf 9597722763) (lf 97861903990820) (lf 9597722763) (lf 9597722763)) (lf 1035945575865442438) (lf 139105067245757) (lf 14497079444)) (node (node (lf 12282159251) (lf 120952453726256) (lf 12282159251) (lf 12282159251)) (lf 8191327264458147414166) (lf 3195173) (lf 882810542271004722)) (node (lf 12953329809) (lf 1621357445551800420) (lf 3244411) (lf 1004423677276291154)) (node (lf 16577388711) (lf 16577880275) (lf 119860592590926) (lf 97866467393572))) (node (node (node (lf 9731940485) (lf 115454224498724) (lf 9731940485) (lf 9731940485)) (lf 1053962173398212746) (lf 9445872510601273245884) (lf 107764957872164)) (node (node (lf 14698111115) (lf 8117414167024857743410) (lf 14698111115) (lf 14698111115)) (lf 16980353243) (lf 3375425) (lf 1004410481660166204)) (node (lf 102816082649227) (lf 9224444023324234301610) (lf 138548129792016) (lf 630578717038575624)) (node (lf 138001260109995) (lf 138555110105330) (lf 1004413776705437704) (lf 14496727088))))))
set_option maxRecDepth 524288 in
private def p15706 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x71c32286a90d620cc4068811b0c3a00740b186a30993132427046a3846a08e4081811b0c3a01d402b805900b61a8c356837d0319288e11b823303d1288611b8233143f10d40f44a1d89c614441254a1b823a255250cc0630309285e21081e893470d244d14a1585aa1522509c025142303040694a0f846a08dc4f88644845b11bc1124159845a10ec29940a5895605640d680a4941b0afc1724a0b89660f0a1f0c3e507c12826040815b0251281e080844d05e1281620d81e083ab036420581d48bd7039c17244098812109a2d6c0d901b616b2062c0c9018a053a2f1c23501ea053a0d2c16b0349164e2f585930566178a501c3af012e0ac22b4c0f3012215a2500c11308fd27fe03189fa93c3278412549fd80aa02ca4fdc3730311275610f89d493f303d427649f787ba10024fac023010527be1d789ee93e70dec0c549f1817e06f229bc1d309f313e429b49ef812e068a4f6c2af134a00e24f5c3f5108d27a6197824a93cf00a40414039812e00e24f2c071099a144a4f1c513049527861b089df898214324eec13f0165276e12c82ac93b30c741928400842304dc12341f181de08440f8499982be26624ebc0f70251275607a89a693a70d0c20049d1899a151a4e7c41509410f861f084a0939b12dc12349cb8982137a0f8c43b03e127261b981868a6b12dc1e444fd89fa14d24e3c081134115062608540938b05940bc49b9833a068c1d4818a8adf0e441e244cf861e15ba17ac44d05e9090602a8990814b090426780a48377112407c81bb0411268602a80ae930b0234059456f883a12822b6c0f705e515ae4c383888ad309ec0364567811a0204058456584ee158e080844d05e5157e12a82ac899f133c282455d811606822adc4d30a0900e61d781a0806f00dc01c814e8aab0b3c3fb454d874a067a297c0cb07ce070a296c239137114a611c89a08a13006c2614333866626120c9c231032508fe198816283ab08bc0ea422b845608fa11ec22b04790a8618582a08263142409845078a12141a27cc50909f1135629784d489fb14bc29444cf8a5e133a269c52f09a5139627e84e4899b13f426644c789fa131a265c52d0995149e2a6852689e31554278454f8aca158a299c5690a6512fe2b484be8a4315a429044fb8ad213ea279c56909e510f62a7843c8993153c26444ef8aba13ba26dc55b09b512ee2ad84ba890715ac24145378ade120a29ac56d090514ce2b38482887b157c21e43198a6a0c62298c5330631136e298831889b314dc18c413189b604c226bc4d9026112fe26b8130800f12fc00344bb8976001a0f7c22d03dd07c611681f085470c2c15149b5846a26d206bc30d01ad13b611a84ec85930f9c164419f8472067a0d2c23903490bb618682ec855b0c4415642ab86220aaa158c3110561078611b81e0841308d41044203846a080a100c23504010b9618782e485c70c3c17142e1861e0b82202c23508090b7618782dc85bf0c3c16f42f5861a0bd2178c30d05e10bbe18682ee85e70c34179499b82ba266a4bcc30f12f1270e1d283c893830c8c1fe44f58aaa13d24dfc03f029d26f607a81229377057412349b98942066c0a749b7808e0d5c12f40938126023c00a4827907a0b3c41349b5888a080a1d0c3a1073e0c9a2a9c5550aa526ce243848f08e926c61f380cb058926be1be8326840b08d410249ad81820b1a4d5c30f05d105fe0e2801502fe03f410349a9861a0c3c160435586aa0d44250454981820b12276c4450409131629684c4877f0efc2a484ec832702140c94207846a081a4d3c235088a081a4d2c37d00d6062a0d1c2390345268e19783609343067c4cfc3ad07520c9a0bec05902f9267611a83d907ba080a288c52d0a21266e11089998962091a4cbc059130524ee4c984ad094102d6188830f04bd02be05a8137015d21e643c833b066e24ea43cc879066621ea164c0cb0591074e11781d2932b010404b825e9327110421f83269323057c04580b2855f0c4404b82ae931f057c059498d87ce032c0e0412d87ae0c9c2078400825704ac099812c84a70d3401a82528987058c02584df0aba130a4c5c3a5078d262608d80ce930f150c270498588a20e224c1c019013e01c24c0c3190a7e156c298497f876e0e1a4bec3b506ca0e1a4bdc3b706bd150e2a785428a37146c2ad84dc92f3107407382e092ef134c297855692eb08bc06c840b03aa10a427985690aa1035e22182f081a3035c00680d0879711fc06743c5878a12241e5497386ca0e224b8c32707620f64250496f862e0d7a23fc0bd0176053a157c3af055d068611c81a088fb11f4242847e92db000c4b3496b86220aba28cc52d0a3115262b485488a2b156c28d44bd897a1452275c55b09d5147628b851c92d3000c29dc36702f50006000834904a11306260853a8a2f130428b496786ca09ca0cec2390339139e2ad84e692cb0d2c1b0496381820352071c0e101ca005206fc0e301be0052123c233048d101610d815d048d0906115824080a302fc0e0404d809a014400a43ff880a0c7c1ff49618b6e08342d9495f817e25761ee81c092b704d409e812892b304dc09f8128924b075c0f448ad891a121407a8204909f213c0e588ac918324941dc83b51181249646183bb1249255e01f8043029d255601480d48efb1df400c801b0f511df63c4801d0ef9) (q (ReplayFast.packedGroup 6 0x46c4b1417b846a08dc4f8817b0d6208d411b865b059e1a8c335418d89ca08fa0bdc235046e27c4328414186ce0cca01dc1410c3a06342fb817b0662176c01d801b02c6137427184df097a1314260854080770c540a085f702f60cc430e8273003a00ec34b8a3d051e189201dc1410c3a08dc11c86f30c1e199c01d86f7064605d2139c17b062a0f342ed85f70662058c26e84e309be145426585110982092c28f86c50db60a3c141862304e628da2edc1410c3a28b42ed4541869200cc1af804b056609421e6c61d02820f344bb86b6879b28f430e4315828218741e68a35062a15041b385f48a8305ec0a0861d145a15042ed45f5947a1ada1e6c1410c3a28b41e685db947a1b8a261c987070d0f360a0817b0c3a0c542a08365147a1b9218ac61d0282063651e86e6828317dc0bd83310c3a28b40a384950282126c0c6831509860a1414682f30bb60d240b184dd09c2137c2a184c10bea1754398874d06ca25cc26d844f08a20f341ea87590e8a0d0c16083fb05ce0b8a2fac5f7031a05ec198816309be13042ed831509860a3c12487550a3e18022edc31509860a14147818d0bee05ec198861d145a1ca438e8719076a0d94189c3870626151a261c18d0bee05ec198861d145a130c0b185db09c21b242a186a706ce0d9435d8a350e31176e0bd8349098606342fb833102c6137c26085d512f61b422eac3490b130ed41af44c3898618745168729031a17dc0bd83310db6058c26f84c10eaa147e1a483be89870c540bd861d145a127c0a5848d027208e41198283056202c41e484c30c5618c43178a2f0c460eec14f85db034e1752261c61d02ee130a139c0590c3a28b405086c904e61b32261c49f091a0c541e4814b027202c4141818d0bee05ec198861d145a08d411c85891462058c27184cb146e01c426180571451130e0c685f702f60cc430e8a2d0c421aec2fa86bd0066027c2614315831a17dc0bd83310c3a28b418a870306921b140b184df09821c241dfc3bb06bd0c560c685f702f60cc40b185f702f60cc450e427386d60a7c139418d8bee006c30e8a2d039606343098a2104d906360bb861c82f718740bb861d145a05ec0c6877503270a3c135418d8c1605ec0c683150e220efc28984e5032617da18ac5fd02f6063430e8a2d0e4a182c2fb801b050a1d4439e829f0bf61b0402e82730bee147c189c4e502c506362fb8777066e0a3c3ba417b8c1618ec0bd8775031a0c54189418d8c7605ec3ba860b0c3a19c41b1818d0d820dac39e82830d2d06362fb801b046a08e40c680570db20274356816286271874516872500660c4c3bb82830ea21cf414f805b14820942338c17b0eea18ec2fb860b0036058c30e8a2d0e4a137427185150a220efc38882830ea21cf414f805b04e50efe2fb801b049505ee31d860b02f61cf402d83bf09c6132c4c18750877f17dc19b81938036058a0bdc5fd0bee18ec19b860b003628d4360816300b2137427184e109d6132c2a1817b00e2260c1c383890736027425283bf032517f61b383650d8228d439e45f78d3617dc2fe836706ca28e22fec61d0bee28b434185410d15147614f896d0a3a00022fbc5f70c3a28b434d86830d3a0d242fe867105120cbc343868b053e19d400083bb097a14e41af45fd8bee1a7430e8a2d0d061a6c24f814b091a04e430c801f148a19fa2fbc6ef0bee17f4338c67f051e1a72300c6c5051e1b6a2fec5f70dde1874516869b0d0619fc142868b0d0e0d942a045f7948e127c246823904661a6c30c869d065617ec3388367078619d41db85a90b720e1c0d385f70a8917ee4bb861c8a830cac1a483b506be15041c345f7899628da2c4c14b093e0ac42fd85f70c0217f41dd80a1053e1622523c6ef0c3a28b424f814b091a04e434d86830cfe1864522c28305621a2c343829f0cea290e1e480b1077602842c44a418a3a09ca377c2490c3a1ddc34d824b0a1a13043774a398ce228d43434a2986e6063250bca1d02c5136628c84d892ef08d411b8239030e28a40c247778eee0cc4197867e8eef1c4419e869a8def08d411b80bf0389102606d84090de325dc07446ef945a1a0c1a4867506be0eec34546e9864a0ff234bca3d0d2e19fc36f8a41038e1c5c37e8651067e11bc3bb4697947a1ba433c86ef0d42072433e86f108e60b4434b46f1846a08cc11246ef8dd2288434946e9846a08cc52186e9038e1bbc37b82250de11dde11b823908060c8c0ba872d8012004406946f788de1bc651087008ddf0084516872d0eee0d2450b824a8dd328f451686f714721bc40108163067e137c26089a3084210041ff83db08da1ba416586ee9487008451e8a2d03961b8c378823f09be13041f989a2948319fc51fc1cb0dbd28f611a8237047228ee0df81bd064600440ba4a39846a08dc37186a30e5928de02c8070946b08d411c8a3386fa01ac0c64a17846e08cc28684c1142e0d82518c09d013e1b42517c49f091a0f240a582b10c7618ac3178623053e0eec2c44a2d846e08e4515c357008e05d2514c321001e05d2513c11b08f1283e02d8a0e944b0ed41c34a1980b601d227bc4f709a603a2507c4e3099601d2358c235046e032c1f381c4870b150c1c246ad899201c2354c23504722862337c2350472272230ec61d0cdd1a9e195897e8d470f740df464580b201d230eca0f0d4e) (ReplayFast.packedGroup 6 0x1b5203ac33106ce0c3c18880b70d9626dc352834b00e902de1b3834900eb1b4c187830d076a18042e182b90b8d015e003867d00321ad2018c01d0b0a0cc402b8513049600c202bc30d000e0c441b8827f0026015c0058019003a133403a8103019e192a018c00705061b1c00cc01d0b0a0cc4003830d0622012c27184cb0a2200641b8828304fe092c02b86130e150066003867d093a122c1e185850096138c265801d00321b0c0b38a3680330edc2e440078b0a001c0188019003a02dc0a6804b09c6132c05c874100b601c40b3c0a10ead02e62c28331003a012c26f84c1076e02e4355835e829b001c0188019016e00742c283310d9e1b7402580b986ca016c0b440b7851600742c283310c56012c27185110c5a092c05b870c8097007411f4019800e00c4025801f003218b4315828b0e1a161405bc6c700de053409d870b01620eec05080b88033006400f8585093a122c1e180b702ce1c54133861082cf18ac00f80190b0a127424583c3016e09c40b38248856f099c2f94167803201bc0a6813b04ce02c42ff81670c0509c638682670c0902de00c801f0c5602dc13887350e1a1814131871f0a3a1d1a138c06f029a04ec12487390162059c3a542498656007c00187070d8e1a9c1b2897f0a7e145426d82b704e9059e00c851d076a02e405085f904c61b2a05cc30f061a059a05bc715016e1842025c0b90d3e001c018828b00961a0431582cf0d21037614f863c809719dc00380b90d3e161412480dd00961d0a06ec0dd04930a2c34040dd80b61614197804b0eb6092c05089e480970cbc350804a817300c434483810c561614195849d09161a341e0897d01ba02e429f85450a2a14442fd824b053e1a04131868482d30c3427184e10996150c03a83890206199a0b3c591056a163206ec05b065625f44e8898281730cac18785ff0c0a180c02d8365076a25f429f851504ea0ad42f340b784ce1daa05ac72b136e1aca056c3730315012e186846d060e040c03a805b0d1100c632b80310cb20a7c32c806f0b0a12740a6848b02760c44521864a8063195c00385850caa012c056865300620a2c334403186220c3c4db864704c617c401880190c1a197402d803306560d9405a85390b12196205ac4bb0576136a056c585065e007c125850d098200cc1b0842113561982025c655015a194c2c2804b0be20994330404b803e0cbc188830f0caa26dc323805b006617bc18480310096092c336850b0a1a189427385150976130432e816904ea037405c836106be0da4253839c815b098c2f8806f0b0a12740a6848b02760c341458659015a19a41e0809f076a1642025c32d0062006402d824b0a16144c28684e70a2a131c260816902ce09d4138804b06c20d7c205808907360da404f842309fa0a8a003c58b0492198c32b866d000e0b443294033861e0c441a583490c8e26dc32a40078b0a1984003865d05d61964037814d02760c34188826104ce19542f880ad0d05001e02d830f061a26a41618323016e004413380b50be2195432c8019053e00cc00385170bed09262c5806f029a04ec18882490c0e18ac35686af04c2099c056869d0b16092430386ad0d5e0b343ad806f029a04ec13082670e5e02b42c186148d5f18ac3b782cd0eb91ab63158735059a1d0a355c30f06220d2c1a486af136e1c6a353c30f06220d2c1a486ab136e1c12124c62b0ebe1cec037814d02760924387874f0eca099c13080ad0d4d092603782490529162e2c586068d4313344f1469786e60e52303c06f0529162e2c587390eca18943ae830d06220bac3a58697013e1a8430346978e9601bc0a6813b061a0c4434b80ad0d43098c390829f0bbd162e0378625029a04ec13380ad0d421cd439985ff0d36027c18782b50b151a86037814d0276099c05682610c4a1a843af874f0d4f18242c187228d4301bc0a6813b04ce02b4130862506221a6c175869d8e8e181438f809f0b0f0a7c2c3469b861a171234bc30d0b1d1a3e05f81c28d17075c4af4583813e0a7c2c14665861e196a2c2c585061e1d9c32dc43505d118f601a834d04a1161632d85850e251836187830d058626a40088323016916163328779029a04ec3158761059a1dc43b3828d04c2099c31e8753015a1c9c306809f0b060a7c140873e8b070c3c18683110b060ad42c2465b8cb61de2343c11f01a1196e167865b0cc91a0e04f829f0b0919f618683110cf301ac1be827e8ce302fc335c3dd0385199e2278306801f003c041465b8c561d82320c30501a118ee01680d28c6302fc069462f848e07a2316c49d09160f2230fc6370c3e18f2315c30f061a188a312c3db1351188e06082c28c3f188c197824b0a1a130430f830f08420ba2311c0210c35187e197830f0622268c31689b712ca187a310c44d0202081a30ec9df06bd186601a81668c270284038439d82ce05a41ce8537881614da307c78d03961e22305c1f3134918064c08a248bab0cac2ea89cb02c517f602d80708bf7016c4b345f7869200cc12845f5888a11da2f5c34906c1176e20e85ea8a83097c01e826e84e712a41158273084d147e11a82330459131619f8402879b0cf4010824a862b10d41ff42738a0e15620bdc17b04e619f433c81c9062909ce33f82730c310cce1b3838884e70ccc139868e86670b3c18ac69314421a82139c6410052))) (q (ReplayFast.packedGroup 6 0x39c27381e1036e092405740f183ce03c41d781e30b7e16bc2e085cb0b5a04c41cb8155094e102c2a085cd1336166c20480e907e2134c1508557076e01ca078c1e70b9605444cf81e3075e109c2df85af01e204c6120857881e3102c06c822f0616129c2488489072e021c0aa82710a4a148c295852709ea154c2a7813109060e2407681ed036216cc2028205043a166c10585cd0ba603c421285c5076e0af417882f708b5109e25381e305a6063c27485af081607542798551084d14de1ed8400834f069c2bc45338132053a290c21f08ed13f6033818889f3015417385c702f1136e181856c834f16dc0d385a687a707cc0c343bd894616fc2d985af061610ec0d980d90a6d0e1e1c783c48703039c0f0415182a20f141c7815189fa05441adc5b10b9105460a885c8863313e41c44151875e122426d8151048e082c1c381e70bc213f41c083970b9616bc2df84a708160c2c18c8405133616cc2e985cd087605642b043198af205541d7838106520c620a8c38709b6079c2f084fd07020ca40a8815d06330e5c2e585af0b7e15e42cd82a1810e0acc185840b01b208bc25380e9077a1504268835b09e6148425f853307120a840f680f107a60c622f0c1e309b513f626d815f00aa13f215dc2bb0fc9174e1f785cc8b6315e40d585a689d313a42d844db89b617221dec4a707790b0e00980f30585136e26d817d0b6d136e02a84da85db0bcc17680fb05890ade2ad82b685730ae43f544db8b86136c1c3442787e6109a26dc3af02f20d0419f8489092e136c2dc45c7936e09aa2dcc54502f1136e21c826b05ce26da03bc0770af6136c2dc45c3835217222dac2550761151e063814e835316dc0d485a68a7f040407c82c689cb124424484cd843e11ea1c3c4cd0b920e1c1dc83b70652093406a892a870f0ca412680d5125a0eec49b416386ce0e1c29f854709d613944b481628b630d3430c45a9824207aa2cfc1b10456082c102453b818e14ea277c4ef09be058a2c8c01d099228da001c01d0006132626481628a37183c3ca42758a3609d22c6c1cb0f9d15862b084588b1713d41c44589936e26540ce458381f201322b9c2a905250bfe17f84748a970404104454582d607a2285c08f0a1507e609f81f9033915061f784a302aa14f637884268a7707d40e145198b3e0fb42f645178a32145a298c943076e251228cc3bb0772212228bc839076e20da266c4cd0b91145625183ef084d144e05087ba8a23099c007c43506890026004800e819f00a406744e989d2146412944cd899a0ee428844cd899a224a288c3b7110507e60fc80691371143e0fc818a8a17018c0ce443d82b6166a1b4c1ad0af90c661b4843d063113f618e831b132226141d840cf8236033c214c013010501de03b81ab035215d203bc5a5035a15ca039c40b0851000e03b800300e50ef61de84290aa6152a273c08b0339136e0d385a8899b0eec44244c7898e085410685b4898f16c410785bc87eb0fd41f985d28977030c0e044998c3a092a1afc34b06bd10560348188873710541cd4423803a17521fec32b0b110fb617e89ea87a300740b143cf865625f211fc01b047d0efe20a8a0c873b089411480f50411016602c853a8737038c00a825d05c50e6613d809105590e2620581d2870b018c02f81a087070f141bac28f015d0d8e07b82f086bb04f409a8124868f0dd413f430986020b1a072c49f092e0c3c07282e3008301040a742eb85d6027c05187c685d71e0c050879a85931e9404e87d48587034c09242bb9076072c40542b9901e072c42542b782ae03a2151c35713250a061d3832684e3021c159839905450926031818a83d712242488474831b12b421c417d835a15e20b4c02501a5059e1ee83fc8293047406840b7831a14f201ec3850a1d006601980070c560064348861b051e0a4434082cb0d31008603181888033001c05b8075006619942c283310292122c187813b09320c44134826f136e150401e834702ce078400c81690042091c0f4842113c105a637f81c70dc10066190833f093a122c237801882cf00a42498143017e19c400a80631312081a05bc007051e199431b40758c3e18a2019c0070b0a185c0198643066201d4334828f0ca60084125850d0982196432580b586620efa03ac64300ea1614198865902ce00cc33680b50a6213041da80b706b9059e1b283670cae19f4324407580ea0e0432180070c2e161424e848b061a0c440b38653051a198c142865705d60f0432c83b50bc20a7c32a82610cc1059e19880d58042285a05bc3190a860fb41c140b5861e0c341e783d10cba0b2432640578a8209a200fc0e90ab608aa00cc3c90729001e003867d0032015c141801f016a19ca00fc01f0d0102d634682830b0a1a044f48513099a28dc050867680eb189432e40578032190c02b8019000e1a542c2867d0ce601d434c80b50d020d9c195868d144a15142658997056d02d631582cb0d2101d633e867306ce0cac1408681003e092c2878543144a1a3202bc0190d3d00c600980d48033001c2c2803100ae006433480b500ea18ac3b140b5861e0c441a58349016901d61868311066202dc03a8363029b09fc05cc0130016034a05bc01d066213740b1407589d6136c0be83d5079e07ac37a86710ef5006600c864b00ae00c400c8585093a122c1e180750c56) (q (ReplayFast.packedGroup 6 0xe44201c4af13150e0620e83808773072c0e68808845b208c0e38812832305ac0d14163863a0c942014059845a1da434980590c6a1aa435f803b0e921b5c19b81910772058a02cc6d7045a1da4349801d0aae00ec11a82390906137427184eb0996016435f8a3314321cda116c6930aaa1c0411a8233045a154c3b645578aaa1c0411a82330206088a02cc19100b1155632f8693046a08dc4f881c70dd5154e11a82370396197c4f886ea8aa30c3c4e741c587c207122a7c0e7083a05ac0f0454788fe034a292c45b040a112420140a5804a1492043c0870149147e10e82468a3b007c1e4420f86360c8c201412f841e04ba261c0cb0bb50ce614a837105390cd619a832f0672254a0d9c3370986120a076c0ed046a06cc4d286a9052d06ce3628235046e08e428e85a30b4219444f881b30dbd03b63628235047208cc28f866f0a3a03b228fc6fd0cfe147c38b8651046a08dc4f88a3e8a3b00ec0c886b88a2b11fc0b44105820a1eaa27dc6990e9e161406a870f0a3a1c8c1318609047e13842a18515050a1cec1e784fa8a3b161428a80d50e1e0a1439d828f0ee61d3c28e85d48a2b001c31c44fb851e1dca21dc331047e272c2f5440b86560edc0d7412f887606cc097840b0aa21452279c4b7078504be27984fb025d0eb611c83ad094115063c0878703961dfa29ec3a1079103fe0af89fc81f703fc07d406580460192225c2e904aa112c158410182021134102414787b20f6c1eb814705c103ee07d80148a630aac15684970897051417242f582020bd2223c44708960c9a295c3a312d50a9624b82a505c900c600580308a4f12bc1e3406580ca0052292c0c1002905460af81508a470fdc1fc81b6882708dc20984a08a0f0e94251450592ae05d2281c1fb13e513be277819e8a030f840df43df87c60f7c25044ff859a21d227cc2cf111113d625b89c289df023c0c541af89de06ba1ecc3d907ae1282278c4450411139e207840d064d136e12a8a0289af0fdc0c6437186e209fa26ac3530941134e16582d11295134619f86e90729109e2138800897f0c6c1908394814b0acc05244ab86de0e52254c8c11175128e25983c8820b04143fa4073883a01ca241c33707a1120622184da877f03841df445b843e27e222cc34f064d03ae075855b047910f63f782cf0fcd0fee1fd8806884f201c16887f6884b0b540664089811216da211c28d08e908360cb820c81970f9c0654415921e244c48e891f0fa2108c4354409907e0b3c4144405919a035442a43fb8aaa1ff21f8c1ef05d105664da815909d90e2606083e883df0d3c2da412f871204bc0f743bd8a5e176a1d8c25505c90bae0ee817880c3127c24e8061137e05d2065c0cb058d035619e80d485930bac164439f893e1274061854681fb03f42c1439782ee078218cc907038e221a185c86911f6072c48c42bd85aa09aa150c34f04bd0a0648b83b7122909c60eb81788483072c408406180860182118c53107760ee44a7422f924a05e20f8c31b03e106a609a81a884570d2c45041f1863a0ec2030c49f0922127424481f080bf018402f814e843300ac0414217818e07d40de420d86ee06220f8c35502e904ce09989dc82a302344fe4085815e0a3c137401f810a05440f8801f010a079c0d341f1874601541e280af051e13e4137415182a217220e8c0bf1435073e14783c483630c8c19283b0820f0364205853c810b172c0a880850ade1722077c3dd09d9026e182839103d50226109820d0b2d021604480850136054400f85c9073e271c24885b70952055c2e6859b042e08ac280854f09fe13ec28284d50a0613c411485d3039e07440d880ef043216ca077c217087603bc0f88459020e0cdc2c8421984061054102415981fa0622044c5cb091202140af824702a2007c2e485a7074608c42df830b0112078c2d780d902b2266c10e859b0b66054c07781b30b16135a0acc3a30b7e0c2c0ac85cc835305140594159894616bc2058489072e14542a881590b66101410c4085803e02140d340ed8b4608342d240e98266091a042c5cb09120214202899b02a2007c1cb85c90b4e17341d1823103c60ef2042c5cb03c6007c24885790b4e166c2d78155010a08c410c80d90902128c07485cd09a213cc25f838901da03bc0d885b3043a08120a8c01f0352079c00f81a902a2172a0bec25505b905460be801f02a20c8c1d983250762057c2b384a703c608620a8c01f02a206a20e9c36d0729054624481d3003e05441cb822f133610141fd81bf0b96129c2d385b30b5e17342e98231036610ec06c840b0df20c62117c5cb094e074c10cc59b01e216ba0f6c3770041074e00f81e3035106de1d5828082fb16c400fc01f074a1722039c0e700e6176a098c2190b3103c606c840b02a60fcc29e407387ce078200fc0f10b6e12ac0be805500e607942d780d902ae022c059843d0426007a039c5cb01e216dc0be8055011612ac0a883ad07520c9c248849702620eec05980af026604d403d81b700e616ba098c15101e216dc0be813105d2172c02a808b075a0ea41938491092e02cc0578135036e16bc04580b3026602bc255807b00e60edc137828f128906de0b581e109ce06dc1244073881603640ab897500e605942a88559137213cc283859f03a504c624b8151075a0ea419380f10b6e05f40f4805502d6) (ReplayFast.packedGroup 6 0x6da309c8ed119a0b44473460d863e0e522f7c99f034506560ca861287cb0f942f744a189621282303c053009e005215ac1650569149607a85248baf0e841ac405d91aa22ac46e88d900ba22622dec09900e9010e19280428aa307340e4886287070e841e54215818e01d20eac551010d064e10a81650076064c25b815f02ee078c4e181330b4618520c9c21502ee02bc0998193124a07a40b889c703aa0e0c2eb807b00fe09bc4db86070029064e10a8177032602ba10ac05502f104c610a81310b7917be0fb81be8baf0e0c13545c5888a02b22cec49108f5085610a82130b3913de2f78228856b00ec15a423d82ae08f2223c2f90b89097612d825d088d03ee07d82ee89b326c42e340db89b2036c2eb40eb8832183206dc0db01d50dae42888d3039622ba14bc23500e9037618d89c080bb0dac02e829f148203720eac2970789064e1e281e50a0e064a026c0a90099036606c84f703a9143e1be829480d301a42874181830207cc315c41703c10e6e28d80a30575029e1cd8567077d0136053813b009918a60f581d08a97123c2a5462786da0e522a5c37f082d1136226854a8c4b0e4c1c684168c3f09ec4b545a3890a168a30eca2b02f1186e174826c8c330f64200831b083d181e16a80d10c0d185e0bc8a2b04d5185615a83e08c2725dc09b861285db0bb4160461389fa0c841f04611882e021a307c26b04de0b9c15045a1891e16841b78449064d15462a88419064d183612d8358857f0afc174460993da26da162c3dd073908260dd8209089a0b0214dc9a50535031606282c48c0f06a4066460582320582301ca030cf1105e20d8417064d111e22380fb05e51806256842d075a162a281c5030ac117fe22285608bfb10b421980868ab315640cf45fb86e60c9a2a0c0a101461502212c13f028a024c21289948bc7118c23580868b8307a42b0c42f086e021a07ec0fd040d154e1ac899285b709ac16d826e8a6714cc1ca4547827e04dc093453389ce074224cc46507b10cbe1978498832728ac0c9451583ae28aa0bac2b502e9115e05f80148297114422b88c48273264c23a40b18272052c05844c98142007426485148a5b0dcc1e94515803a17f2282c07b002909d61b2827486f322044a381cb12090d561aa81c084ff0de413f4501888e0bca27dc1cd100d0a5e1448552845b08b43f04043935e0dcc14b403f808600fc03a40e185c203840694409881213ec42082d1104913ee16582cd1055102620488468943111410e8478893b0e8c4b582af09f9086e03480748083057407a821b0245001e0038040869f001c1a74361800e0d82249c0070a01122e003853286db001c1b642c7800e0b1a230c00708c111fe0038546838b001c0e243ad800e0eb2209c0070a29017e003805e87bf001c1ef43d9800e0f621f0c0070a090f2e003841286ab001c1f04311800e2802187c0070bc5031600380c4806f001c01b430d800e14b215ac00706a90746003893a829f001c4b84143800e0f2a09dc00708fd021e00384a080eb001c0a7403386461002003c13b000d006619f8074800f021c0a1801909f6001c01986650dda074431b4087810e050c37d866d017e006427d8a1b000e18fa043c0870286006427d81cd0cf6190c05f80071436186a110c0bf0c750526009818a8287050c0e3801909f600cc00381490c35050e043813b8066006434384fa810f193c00c84fb000e0524313407586e611bc1ca40198066034403a869b05f2006410582f7093a04ec0a18311024a01bc04085790b7e173411085b7010e15842e440758032046c3158075000e18ca03ac30f061a170415a85c48033006434d82f90b9900660a182f70276049c0948493091611ec14784930916001c00c8a2700e9090612087ec8bf30e2c1c783268bef0e341c984e68887263417a42ff88860bfa2fac38103d117ce45888e30396214a26cc0d901d5011640387f303961f72020c04500810df6035837d03110ade04a801484a31364128423d81b60adc11e44d5805a28421a7c34f09a903ae0ab80ea85e30bc419c45a389220f22215c20b0b45051e187814681f303e421544d7874a0642206c40d09ad01861a880608b1300e42c445f182ba275a108c489042117be27882228863248c43681cb11fd10ae0da8208840b0814100837b00410d862158431094100f618b803c86970d2c1988360867b0cf419788588bd7213c4624105820a20022f3c4b3087117862488478820f055408345d58116064225ac4b51375174e0e688448627006c19b83128b9f072c47645c7904e21122d6c48f08ed0ee610d85ac845b0ee411645bb892e067a2dac7cd0f7e072c3dc40e98962087407484ec8b5b22b44dd45a7839a21822d2c66b0a5e031c06b4309861204922d1c5a3039a08b22d1c7ef03921f7a230c46908c21282163c3df058d168619f843886db0db41b784a08a67017c299451f8346067c09b851f0ab115be2b782468b3f21143f481cb1019144e28988808b33267c19383730341165e238829c8b2303842c1458b87ee0fe419343698b760da42e7428191820a022c2c4b10be9012e05a89cb0095160e20882e08ab30dcc2ac456f826e068a2b3c25b01c20b8415f83268ac312bc1e4455b890e125c1e44559815a061c03381a28aaf0e8c15045558116068a2a9c08d0a5513ae1b9824889bb)))) (q (q (ReplayFast.packedGroup 6 0x8dc06f80f505d218c4508841d0d921a3207ac1e902d618c42fa406b824601ac03e80290c1a03d40f1805106160ba450880e3025e095433d863d0b9216f41dd81c881eb0444084802903d218c450886ca80d71834091810b00d6078c02880b9077202b2035c10b0c1a048c0f48115052a2694035837d01ea05ac174868d09b602fc0ff8169057a0bc208ac30105d202e44d689fb0cae16ea085c60d02460cbc174810b022a25644ad82950be20ce44d68255054a0ac208ac60d0246042c0f1805102ba0cbc1748287060226b408a8233009e09940bb84130a62067404c41158c7a0c2c0e4826b04aa19ec35d85c88217048c19782e902160a5408a826b02ee1a0a08ac60d04aa28541b88a07038a131c33d84fe821707a4306810b022a0c044d686cb0cae09c2197c0b9024504be17284871375048e091828b04c20a0c09785e1045a130c0f4823309621284249412f82460ba41a0860d03a612ac34b812f03c608b40e08667037d04be25c81e9046e133a091c123065e078c116898d0811049e119815d024e04fc07a86650459048e174832f03c608cc091838d072611a42f68461045a26341fd412383c6048c143860d0885048e148828704660c14091815d008218342af866d0d1e17942c985af025e16ca197c32f03d2190c144822d0986249413281788c8704ac082836907e6084c4114105825604142cd432f83d20ba420e82370dae007c03b86430a9e05ac25c819f065e156236bc2e90dae084c3fa46d78ff60a4414383050246157c33d85bc8427166c10985b68987130c17446d5814602843c246d381760b92368c01f0ab201da0acc37302b22722367c17704dd1b360a4808689fb007c0cf8076835b15e42e481ad0b6d031e0e081bf018e269a0ccc19909f91b2e11b85a705d21a342a7841d01ce1b261d8803e8d8f121c2f64417882e0c9c0db817304ae0d620dec2150379174e40e85d30fd10b7612d82dc8757095c1d582aa8d8b03cc03646c3846e076c1b646c190760b34418461587ca085c30a4623856e06dc4b545018f3a027c3e440f78c4603dc28046bf8f421e7416687988d7b238c46f82cd11b51aee1dd85bc8d7300940b48a11017e0fa234ec4f901aa1a721dec1e90d1a0ef417441f783b607dc04346b7856e0ac230fc015056e187a35ac24509711ace3fb805106d51a6e34d812a842318440f4419d833a08440cf4443860e08b422181be8d6304d41724003800610ae06a842a80071e8c43987d3125e0cec04e80028d5f0ffc2d3407385d201cc0f446138c261a1c3ff46ad9176238c0e688528d57206c0e3880a8d5303543f746a78466078c328c3e102f1130e2ed865109851a961df81bc8127024c0ce468f8d1e206a2c7c59505f2163a30ec1e30c390726432886f03922252350c8df0fae02743d3469f932a068a21dc8d511d210ec3cd465f8cbe0fea101c20307f51a7646588d3059a233a08cc11904d51a6e06980bd02511a660bc81e514551a5631e84f88d070ba42fa868303d11a4e0ef81e88a03152431183230a0116f642e80d511a500fe01f81dd0b791a4616a89b68d1f202c0e4883a8d1b07942fac5f505d116ee0b58178824704fc09b8122837316ec0dc468982f207941f04389833e14a40ce84970922024c05f83888d0b215c06a88ce83c302e406980df017e07820dcc529033a05140dc80928bb30acc2ec467b8bca0fbc2c942b781220ada0e2c1c50d1e0c2a31ec67b01aa18f22f0c4890bc10c662f682e086170c6418546838aa2176a340c25505d119fe03680e28c7b219c47c81cb1219188606f81e085830b54160453f837e08b227fc87101aa243227cc4f90c7a13fa269c4d30a7d13fe27f887a8a7f24c4166893889f3224427c887687c7254449a82cf1291080e31080cb040608041f1853e85df03dc17745518aa2032a33ec88f01aa24ca2a8c6210a5d10c62a884308cf7071c0e680d5120118f616882cb11150c6631e83188aa3154444881c71215169e33d867d0392169a33ec909038e223a33dc92111fa072c43545ed891e125c24d81d4852f0a5c0e0437b869e0c9a0e2c81b0bda1f920a4c37b03fe05240e24679823e26ca10dc067043510a60068428889b11341be82f488a323144618451117d19de3d5809f0ff50cbe0ff808684970a9c149403d849600f419742c187be0b02339c28d04dd19b610a81c08a0b01fc282441f810e0d3c20f466b871a0c9a334c2fb0b1d199e06382068ccb08540e14663836e0aaa2f6c1cd107510f621e87e28bcb17b42ca82b30bc9154e0f585528b1b1f6c2c687bc885721fc1678886845b10ac1164661875e0a8208cc2af136d043e08c810f00e9197e4c680448cbb045c08680748c93237432488e88a97125c2a544c389860ba232cc0e305c2099417242158186085232bc97904ca176a32ac33f06da11741ca46538fee0b2c3fe46518ac614ba327c95d07ba0a5e06380c3052e06fa31bc637110119360d883d8837306e40f0464b84fe0d1c1e54649876a23aa323c93901aa2252321c62508c118fe34382948c7b07240e6885e88c3007c230463987f626c40224163867e058a306c3250c19173e42a85cf116518de06a89288c6b0dec1bb85fc88b30a841d3845882c7058c1ca4633919203544294479895a11e2308c2370c21010e190831d008518b624b849107d2) (q (ReplayFast.packedGroup 6 0x11cc1488605061208a206dc1e30cbe2844343869c817b0144027800302ee007c07580bd01b604640f3841108661b4409d84608233036c19f80bd000605dc027801f01d601442688465028e19aa06dc00300a202f4027805304d209540b488330c620de205ec051009e000c0bb826505ce02f4064c33f09a227dc200846f08ca17d41eb80da817b014402782e70b9202f42e583bb07e6191a05ec00302ee014402782e700d6032413285c905a602f4493892f113a13a41f981ab0af9032600f80770da217d40f9819e817b014c0f180bd142210aa05ec2bb131a035421e4051809e000c029855b00a20a243ff80bd07660b4c0bb82650191036e1ed830681931fc40cb8539097a094c3fc40bd867a214419888d080a3000c00f8177009e03ac29a84a303d2195c1c083e70bf1013e001805302ee071c0f38191009e09a40e28051081a12b4207833f085a117402c837a80a318342628118809f06440e381e703ca10840018053009e05dc132843502fe014431c80d10c62284418281c906d501460018177009e014c0e381e503ce06440bf843504ca1084024860d0d6602f4105822500a2036c50183990c0e27ec06483fb0d0e072206dc0db087501462f980510ff502f630680530d5a05a450183990c0e27ec0fd8631017a080426385ea83f7080c212417f886a10dc217801f05ea01dc36881fb06de11244f781a3033e05a409b817f061506460e38003009e08d413484350946007c2ad85a303ca064435c865e83930d2c27c41c784f6000c121826500a6072442a821702320cfc23789f7117a071c459421789a204620e4c00302ee090c132827b00b2007c0e281e3042e266c25880d1050e0cfc22e83d903920dea143c0f30b8e118c1cf4217803e12fc268869f042d09ee001824304ca014c027817707720ffc2ad832f03d2078426c859e84870ba4134423589660eb210bc12f0cfa0fbc2e541fb803e01dc0fd8460832f1fc41af880283230e3c2fc83a101e904662e786310ffd000e0018119019f09bc173826b03ca05e434c8a2d019e011c33085fe8233000c0f38191044a08d413782e704d607940bc869902320b744db827b032e140a0c8c00304d609bc173842f086e10d40f281790d32046416e8a2d008e26dc330828704ee1b341608694829b0c941ed8381063204d43174003800609ba087c1c70fe5000e00182b109a21174232833f05d210044fb832507ae0f6c08781e90886153c0f78610821f0ac4001833f05d210041ed83d713ee1344232846f0466126400f899b060e034412a8418805f007c0c88076800709bc1588003005e11ac08781e905d2107411b836d0bc609ac2dd81ee821f000c15881e3133603cc10e82e901a2053408780450d4a06fa087c4730466007c087414d84660b6416a841e819f09ac3048616800709bc001802f044a0ac425c82e903d20b5c18e826b02f216ec16a8255124a01dc22683df029a104a017c2b101e5000e01782b101e60ba413582d504aa102406880cf0206000c0b486bc800705a4001402f8562078c07986b504860ba4343826b05b6185c0bc82d9005e0f9410b830c86970f3428684c1072a134c165834b1346227a1cac3e30696268c45142d78562134434b839509560b5a230c01f00ee08e4043444380e60ba40f481dd05c90c1e12386b105d10bd600f80770472158216bc2b101e607a4361839c844f0954331410f88120b5c2f1402f847212fc1488227005e043a113c287044e0c1c15e82f4887716042ec85dc8233185c08c8178884b089429f42b1856209ac2838698856305e413583570bf209bc15885a30ab60e441ff868104d609bc348892507d10dee1b6837a881f10340c6840f072619aa20fc3fb08c2102220cc1690d56214a209c0cf0c7d07ee2ac81fb033d0f7e13582e905aa0fea1dcc4af075b155c1e4410f884a043a1cfc3df083d0b760d282dd04d50dc6022854105750d562c584e707590ce621d8854865f155c29a4301813a1ec2178c6a10daa140216ec5890c2d0ac629a83a50c390a960698a110da50a2605c8a110cb103264d880c884e302544ed425980fa15a2104c41905b907fe10e8584832b04fc0ca419986ee06620e4c4870c31029e18f80a6827712142d040c981920822094c96b02d103ce079806b025103ce079828f03fe04ac035824f024f034c05f85a681e703cc0358127085225542e9412781e60a2403581c9133618340f1812700a2169a093c06b03fe03cc14481c91336183409340f380d603cc094c0d10ba503ce0ff806b12b204ac138823302ba04a409d80f304b109c603586cf080a07160e289ef00ed06760ce861e84b3181c13740f781ee0c7c2a441ff80d607fc1458233080a174c2d3801f03c602fc1aa805108d218320ffc28b050e01ac0e4c405038a0abc03b41c582d218da07ac26501e90696135835702f105fe11c86cd092206641cf817e833b096435b41698b9215e415985be825f16ac2bf81ab0ba1048e09e81450cfd04562f081d28217068c2ac813f09d901ae091806b05160a3c130863b09aa0ba4068895b017a0b942ed8129091e125c24d815d0b8101ae091806b01a103d60bb835880d701ac4cd81230216044403e8109005203d2085c06b133601ac18289590bc207a408581910a1d042e0d280770b7a0fcc2e5406b824601ac06840f583d2) (ReplayFast.packedGroup 6 0x2e4119838902ee066c0b7829b0b710bf64e38002815b019c05642fb8c76000a17cc1d700890bde4e3825a85eb194c400427f823609fa109c283078103c624284af0739033e2bc80cf03c6064c067801f0baa170a067c5790b5e064c2e48103003e034407885cb03ce170c1098555014205dc1148223019e111415440f1894e03c2179c28f0326000a171c33f08ca0e3414b832685bf0c140f540ab85ae009401480aa82e705cc0b8899302750b3640087fd059a000216ec01f034201da11bc16f046d05660bc826302b10b6e4218001059a20f20eac1d50f3905ee06880a0807700ec0bd40078076001a16bc03b08fd08d601d8234838b00ec0e240cf8076033a0aac03b02a9065601d8194827700ec09d42d5807618a20dec03b037907de01d81f685a700ec34440bd807602f2165c03b0cc9085601d8214858f00ec3134073807601ca160c03b0c69031601d80c4857b00ec32e42b380761932158c03b0bc50aa601d85fc853f00ec2b0429b807614ca14bc03b069d0a4601d8492851300ec245428780760db202fc03b00bd09ee01d83d884eb00ec1f0425180760c4201bc03b006d074601d81d0829f00ec0a741438076050a043c03b010d01d601d80748473092414d423789de17ba119c03b0e5a026423f41fb8062062a0eac2f70f421afc168878b09aa1e5a0ccca0306fa0662050c81f10361f840ea878f047e075405088210f1e1f841da84df09820ff418b8312816b02d44e5848283ab075440a8267103902860fd80a1043701541ba40a183f61fd440d821b0f1e098c40b801f051e0a0c3d68819055602842c3421b814615e20fdc81503ab03543f040ed80aa098c00140b7807602da00ec8e10f8a214c454801d066e07ea058c337066223ca02cc9d304d500ee01d805901da19d202cc059092a123424d823304f602c4230414786ce051a0e7c2a9053106ce15b82ac820326941be81010c05062614f836504a105ee0f283e50ac1052618180ca809b05ec02640a7864a029a02dc33700b502f624280bc81df015413740198326006201fc237007d00f6195803c817b12440a440b784360622037c02d12c500660378239003201540aa406f93fe268200cc055067e1a5c00c806f015e27fc275813301de267a037c019067e1a5c037846508ba19bc1b98499010e07542fd83530c35020e04585ee80df0cfc256837308ba0d5405e8189002607944ae4017802e020c3be40498bca0be42c785df056617a2000c0010d5220aa000c04900021e5202dc05b090609d41b2820305f6051a024c807109601243db828f109a20ec3f7823f09c2150c1e782868093212c037809d009202dc41d80af077615ea05bc0b70d521edc415880710961fbc198883b078a1324141882e816f1aa40e7882a816b0cc41da896f0365000640380b50a7212f442586a91056098c416834910761fbc02580b70f6e000414f8287850a20ba05ac84b0d5220ac131882d069220ec3f780b5100d076e04f8508827f04fc09b812483230e3c2eb85f881cb12441b18346800f005400380e301ca076a0a5c45102960642140c8cd0596239213fc11d08f903b606a80ec82f700ec02cc0ed00de03540bd403b94460164246849b0872099c4e2803a84f7127c24683c884b70a3c001405994420162129c4470b9906661558199055902de05b80b484871fd427d87dc846b021c1b089d9025905360a68526845b121c2d6422b888a133210bc0770089081e190831d13b204e2034c24900d204920c2c18b030a0c841bb823903a1080e00e8a0f07a1080621a89f683f719144e8833283b70b8c16f8487091e0bcc16341c9803e282c03b41c5803e14ca0d5c4890b39065604381db092505fe182812a822b0a2c08a417582fe08ac49e416d860a11f2040c08101a105564d0808101a2033a09dc08703be05d206fc0df03d1033e0578081027605b40aa8195019d05b60aa816d02750656147828d08f905b60bc8999124a08b20aac1550276079c1118445095a033c147842282ab04ec0aa813302f211ac23182b502da088c0f4892509e205ac4ff416d8266057c4c886a682ab05e40c9815503ae07120aac179032607a40d581c4827705540fd813b02be078c1238991131e05e4099848514760654103413b83f6174c100842f086e07940fd81550276185c0bc816d03920ebc307413b8262064c147828d02761462100c22f02a907ee0aa822902f206ae0eb815f132206aa0aac1fb045a064c11484bf02be078c4c8815483f7064c0e2c1c5008907d633980ae83931b342ae41c78d8220d20e2c5170b9106d60eb82968357091430a4197857a0ba20a5c455029623da0c8c8ef08a623c20bfc349069a22920acc4751366154a0abc2ff04fe11d20aac1330ca10536244849108ed051e19b856b090504ee14084a88233090442640eb808e005206dc5cd05fa166a019c31b0065032619a8878817b056434b4073891e121432a406b86620cb4195889680a324fc43e81cb1205013e0ab81550b01000e0018177009e01440358073017a09a412d8163071a162a05ec33f09a227dc200846f08ca0532039c06b017a013c001805300e6104414487fe80e701ac05e80510c2603ca035c051009e000c0bb826505ce032402782e70006099405e805100a605dc03580db077a17d40f4807303ea18c432b81b5084e))) (q (q (ReplayFast.packedGroup 6 0x7040eb842907ba07040f9846703ee10a40f88093004605e2004c02b07ba003421481c1001211c4233845f08020f2c291829300ca183a015c00d006610a44aa83dd038208740f9846708be0d0c142802b0a96188c230803782d21fea019c00d07ba10a40e1402f88ce117c1e585230c95003e1ee829d068e0d0c0db400b80160b0a006c02f001e0034019899b085a18940f44033801e0034237846d006627544ad845d08ca271c4cd8087003e00dc1ed83f7007f017c17482e504c2000a01bc00f001a11742328087003e0a1c237846d025600cc4ea867112b60cfc4cd832706a228140f4843500bd00ce007800d08de11b409589c7006602fc17d4033801a0dcc22d80b9031500be17b800c8043119c22f8086801b00342938305001a003c1f589c7133600dc02880330042082c10f8467010e0074203802f032a05dc2fa87fe805f013c1b482730b6d0086028899b006e0c144e38547004200bc0f4402180a200dc182800d0076151c095800f13b2266c49289f703460d0c010855105e900ce4cd800f13b200cc4e3845f088a264c09585470686092416e803f0075014601b8305001a003c4e3899b095a0fe41fb822b00a2117c2208993046e01dc0f2829100750146007800d055100de007800d138e266c028817700a607a42dc81df03ba01dc0308343080a065c01b82e880c3271c4cd800f00a205dc00680530b7201dc0f481dd03be1a2c22d840102e60f6c233806100be0ba41308037876200da030c40107b6110c02fc9611179014e0bb842107f210b4154843503a20a8c0b780770671014605c872d001e0c1400689c7133605e402980a50c0e18c405d845b00a20fe421681d1030a0d640cf826304ae01dc01b405193b207a42fa818b0c56067c1a180770502239a00ec17905521a4a006c01d00a2003418281ab053a18ec0e78250801b0144007801d003e003402f806108e200ea030c00f07b606dc1a1829c80bf0524272852e801b003c00e85231336017c492800f003a017c1ee81b7068601441d38523075e05e400683d302fd003600783dd003e125c4ea81c3001a004c32c82e90809017e007801d074e148c1d783a3003e266c030805f036d01861a1803b08e20bd2028c01d001e018418f8343012a014404b811b00d1025e04a8051022e04840078523133615cc15e80c501ce07a204ac3af03da27540e180c3060a06ac2b982bc80d3003c291801f092e266c0f487ff05d2039c1d84061801e0ebc1d385230746266c0db83dd00a2046c02fc01f0ffe0f6c24b83f10885014600f81ab023a00ea01bc1690c6500764e3801d078a05a200ec30509ca00dc00f844f02060a644d2801c806f0c1400f8491092e003c4cd81ab09ca046c08b8037075201a430081e90b7205ac011850b037218841a1803f8a5e0bd201bc1ab022e04344e3803702f200fc0304037878a06c40d58117138e07b4086800f133605dc0118037051201440f48435028a06ac0868117006e008c00f807d01c60a8406280e500b901460f28050807f05e4175805f007d00ee3fa810f0fb9003e04d80ad012e0254007803b13360c140f580bd026e15140d140bd824a15140fc409b860a02f404b800f133607a404d80ad043e02544d981eb138e266c03b844f02060a7414c89a5003a05a413c824d049e067420b82bf089502f64e3809b133601dc01d87fe815b025c10f803b08d6118c0568497032a011404b809b043e003c4e3899b0da2151403b40ad812e026c23189c7133611ac230803b08e6000c1418481008a032c166409b8722026c2934097812a00ec0bf40958076271c4cd8095015a087c09080bd018214bc06f8077012e05a40e340df815a087c0608121007614bc16640c18076011405e80950076271c4cd8077012e047a05ec0ad012a003c01d89c713360af40f481d9005e0112056c2f702d902561c884af029a16a41e1405180fa037a007c00f0722266c4e3800f00a2079403b801f095a0e341c985f7038a0ac4043832302de042c05e80c680a300ec022803b060a07944c682cc801f0254217800f0182014418284ad01ea0562028c1e5095a02b418f81bf063a0ca406084030076271c0228103057204a412489a50b920edc2c6824100a2080c44b41298072047e0b482ba81830b7c4cd803b1416271c25680ad03ca0a4410b400f812a10bc25680ad138e266c00780c10392007c14f81d1087e110411b40f582de0b52060c4ad015a00ec060852f07f5030601d8044815b11142904095831a0c144d9403b812a02b401d818d012a0c1413f829d012a0c144cd81e9007607ac05689c7005a07840bb81e90a4e05e42dc807703ae173a01dc99b007607a406084d505d209842ed40c1812a0c1413f829c807702540b6803b0a22030201dc095060a07ac0b6803b138e12b410580ad04fe266c14e863b0026094405d80f502ae0a6207ac4d5012e072434c82e503aa16d42f9809f0aea08f42bb40c1815a063408f81eb01ea0b52056c6790459025617e8095138e00b41458391051e0a0c06080ad01e611e405c85c4818300b44e3899b02060b7417f80ad0bc204a2056c11305ad025617e8341051600b44e3899b07220e34147828312b2087c2358463015a066c12c809507560adc22b80c10c5a0a6c108419b815a0d04016819a85ff238c42987c511ae0cec101419b826e) (ReplayFast.packedGroup 6 0xec4119403d82360424014863100c20814006811d022201f4508872d007a08cc13b80fa80c300a431882e700be096c00680470236047408889cd001e052c26d85e50059017e2a781e880bb0c3c0de404381ee0bba01ec4c707fe0fd4129892280630894006822280430a2c01b401d803a008200cc5b9034d005e173825e801f00c400781e70032005a018c0190359005e1fa85cd0b9215e40d685cb094a078c08385ae801f006400784dd0359003e0068019003e08ec0f184b1006200f40ff8291001e05bc0bb8579002e0d1409c8043070a279c1cd40438192063c320877d0572146c02e8118802f078c007801f007a0064006857902ee12c401881ff052208ec02181a1011e08640688019031e005c02f404382ee007c148800d0032063c021824903f61df402fc2b90a360464035805d813a0edc0d787a8808700340c1821900b9003e0f1801f006200f400c819f034627bc03381ff031612c400f8291001a13cc0b4805f0086003c0bc405f82f2099c1bc403d8962007c28f801900060d0401884b1003e05bc0bb8993007a08740ca8003001a0a3c2bc805d81a20dc201ec0190062079c1c880f2806312c400f827b006211bc19f82470ade04dc0b785988063007c0f384b103c6003400c805d048e15bc09b8177034200c41c2842912ba03a44ec818a8063007c258827b00320034279857913a600c402f809d01a20182018c019001a15e422780310efa00f404e80618b921e441db8792807b1ecc3da87af076e00f202fc23b001a00640c780d10f661ed43d4801708150176238801f043a12c413d81e700ba274c4ec823880bb003400f859b02a6079c0f1819f02ca16bc06c85ca80570b042c54019811600ac00f80190a2e064c2e4405385f21fc201ac2ab036602fc316402782f605dc0068053004e0a3c01b812a804f02841318267004e18c45098913121e247443588fd123e105444d817512360cc41ea803503120a14488405384ce098c145828d0829014600686ae805b00b446e404f801a01ba025c3430a6d00b63fd8853008e238c025802d11920b4446f8687039a22ea025ca110ff6012c47188db009e0b3c464404f809608842f9404b8ff6011e068800d062900fe1c9803f008e198a01fca03009601dc0cc846f07ee0f5c1ed899d008e0ab40a2803e809711bc2328247026e0ab4023c283000500de02580030506013c01680d114220bbc01b82670af2094c17840378096000c0168037008e0d040688a1105060bbc05c860d0cc61a5c0278051022608cc294817704d9014634d895902ba094c16e88e6808f012c001802d05060d0401b80470c62156c0bb819104ce168c50880b907d20ffc2518507003e27ec02e4047805a0884136855b0b460a9402382e9074210d450883e8808f0a7c17440378096000c076834100a21a5c25f81d3095600dc2c481790c3a1a6402384b9027500de025800304c20a0c1a080510d2e00b402781230c1a09744d682e1090e160c26880ed01a2040c01b82ff059215e2028c04b0006098401683410716156c028872d065e159c06940518716012c001826101da013c0168341050605e40238051136e0eb429582af093a04dc28a80f10d360342028c17906ae0c9c2ad80b9014d013e12d804b8102268201dc85b039622da01cc07308ca09ec1714037806e0a3c137826b05b20b1a01bc0af00061834141822702d10046001828b01b60044001859b003e0a2c0d380d10a6a058c1f6812e8023000c147859b00220bc40674011803e000c141826702ee03b42ac8563128200444a687d902ea012a019c24302ce00ea017c0d10001006600c855c805703440ad80aa8047064c046808b029d004628980111119004e33b80a3060100462b886690b29003e03189f4801300244cc800f07f20042007c009001e0f7422281bf13320794008c055045d003e0078011001211ec02a820103e90046008800907ba006406381d7134202a40bc401187ba0024008864f05960764222807503fa03f4059801187ba00240088023018d00460a283dd002202dc16089f68023020c04581b4801f12b44fb400988e211bc007801100aa002414e4011801e004c137400f80260f74237845f0686003c200802b097607044c68583002201541a183dd05521164136402b87ba008e0f284008027117c233802300260f2c010841d05d1004e2388013138e00ac068805504020fe40cb801f05e900ae1a18200802711bc00940238d46087450f4013801e00242cb400f801211c41ee8343001e070c0df85a5002610040178298801f003c1ee83430742119c1e3400f801e02fc0f9834308ce117c0118021046a04b41bf827902d220ca011c3dd001e0044009821d068600344cf81b70132058410a400f87ba0d0c004847108ce0a6400783a10425003e238800907ba070414c8023068614ec006802b003e06dc00780d700de00da015c47107ba07041a1846708be0f2c103861080470d0c00483dd08e2119c22f802b056a008a015c1f306860024233845f07ba00ac14b841b06b2007c1d081b7089e05a43e288e110a6051c454402b87ba0d0c004847100470c9c13e829880130f7400684290382119c22f800900460fe41c1402380120f741c38400801300340198429043a07cc23889550056002401c856500ee032c17a400980120034019842907ba)) (q (ReplayFast.packedGroup 5 0xe7407c8607045d00460098011002b0a0c00140138516000a008c00105e60a54000801102f20e3c259853d03ce0bcc2ad85a30016001c006803704ce04ac16285e680230004251801f0b460bcc003800d032605dc001828300420a2c2b688010026163a005c00b00020e2c0c389ff000e0e3c00681930ab6000c010828b008204ac296801103ca128c00f804880230d7400683ff03d218ac1cb81650032014a005c00300160d0400083a5000e003400881e909ae05ac09b81450ab21534010828f030226f2008c4f50001002e2838000800f001c00581e7005d002e000800b0946000c003802103260d0400882290065002e001800700420a3c00f828b0051001e1c880018046000401c802c8003000c14183410002001c145800b0c1a12ac0b1802105da0b6a005c02302d2008c001800b007e0052005c023000e002c0d68034801703b40018283055e1872003c00304c2008c003802702d1001e32d80018006008c1418001000e09842988168800f00040018341000e0a2c12782db006e03841c686c6800f008c000800700060d044ec812d02fa05a2003c00100060a0c1a082e70b22160c104813d026a0514145824f051e001c005814300da0b6c015869680030004173802303ce06b401e400180061354011804b009a164c1f98000807b000c3ff804f0079013612a80268093011450f87fe8087022422281308027004c3c5403d800600843ff402f87fe00ba01cc00f06b500be1fa802e8007000c011c05502aa010c21a803d00121174232833f00aa064c1c6821b04d60a5c171803907ae0ba401181ef01fe017a021c055010900f60c98162805308a40824027800600561a0828304e20ab415581990cc6024400f802703a6093c00a83bf037600a401ac00d01a21ffa014c2e9001a079c111402780060d0408a4017806a005c08d84b4802f00d400b811d022200a450882d70172034c2c8803d001a083c021804904b6009c134824b00ad009e014863102360d0c0138525098d012601a811100520b5c01e800d041e005c50880d30b2201244ca826c809300d4088803d001a083c08482d280870424088804d01160b4a01ec0170052046c0934035802e00a4318811b00a1005e030803d05d2046c08e8109141200f403e8063086a09fc0148631023604740888017050a098412680f7008600d4119800f005a0124218401780c604741498435086e00a4318811b0222091c50882d70e5a005c1328177020213f434e401784d60694153801680c7046c08e81091412096a01ec047007a01e40268154807b0b9c01e406185e60f1201ec11b00520184088803d00fa091c24380e31422) (ReplayFast.packedGroup 4 0x180010015000e0048001000600b4002801110b1001600380051005002e00682310c91002600585c9001e0022003c0010006002c003802c800b0004002801307d6073400a85b50f82088434387c305a21f2200ac0130396000c00b8221002a22d200bc0130006120c2708543039a0fac06a836b11721a1c342814100b6229c30588c68027000c009804711ea005605a802c8027011c3e6400391d62014001804711ed000e001879f100a00940094003802a1f2c42d80b111e608fc27184cb000600b200ac0051009004e318803a801316c44e3801300aa05544d080150452117c004807b026605e427b820d0039005602a8155032626440f38151048a187415980588027034402a81550026057c4c881e703c62664099817901ba09d2009c9a100aa05540008013051a005c219801502f5005e02a822f0026268402a8179026606a40aa804b03d203340b885048027268402a8179026606a403d807f02aa004c07780eb086a005c11780cc802f01540aa80ef086a065a00ac131008611ea009c05504d5000e00d809f0006076a008c3b5001b1724005c0010789001e1da85c8800b005c0684003800a01c2000c007002a000c147800b000200341458021027e1b14095801107fe0d742d1801303c612dc0ae851d00ba0112009c1e90062)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15706 : (runProg 6 (evenMask 217) (s15706,get4 s15706 0) p15706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h44 h48 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106 h112 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4297 u22 22) u48 48) u86 86) u112 112)
  have u81 := (R (R (R (R Z4298 u22 22) u48 48) u86 86) u112 112)
  have u33 := (R (R (R (R Z4299 u22 22) u48 48) u86 86) u112 112)
  have u97 := (R (R (R (R Z4300 u22 22) u48 48) u86 86) u112 112)
  have u12 := (R (R (R (R (R Z4948 u22 22) u48 48) u76 76) u86 86) u112 112)
  have u84 := (R (R (R (R (R Z5204 u20 20) u22 22) u48 48) u86 86) u112 112)
  have u42 := (R (R (R (R (R Z5399 u22 22) u48 48) u86 86) u106 106) u112 112)
  have u10 := (R u42 (R u26 (R u12 Z475 12) 26) 42)
  have good : Claims4 f s15706 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7091 u10 10) u88 88),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1494,(R (R Z3015 u90 90) u106 106),(R Z6002 u104 104)⟩,⟨⟨(R u102 Z288 102),(R (R (R Z7273 u44 44) u82 82) u104 104),(R u102 Z288 102),(R u102 Z288 102)⟩,(R u102 Z1955 102),(R u63 Z3235 63),(R Z6196 u82 82)⟩,⟨⟨(R u79 Z660 79),Z7596,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u102 Z2383 102),Z3615,(R Z6514 u44 44)⟩,⟨Z1064,Z2753,(R (R Z4855 u48 48) u112 112),Z6718⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7126 u10 10),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1542,Z3071,Z6042⟩,⟨⟨Z369,(R Z7365 u44 44),Z369,Z369⟩,Z2001,(R u127 Z3263 127),(R Z6230 u82 82)⟩,⟨⟨Z717,(R Z7726 u44 44),Z717,Z717⟩,(R u113 Z2530 113),Z3680,(R Z6584 u44 44)⟩,⟨(R Z1179 u88 88),(R u127 Z2837 127),(R (R Z5314 u22 22) u86 86),(R Z6805 u88 88)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7162 u10 10),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1630,(R u127 Z3152 127),(R (R Z6102 u10 10) u82 82)⟩,⟨⟨(R u65 Z441 65),(R (R Z7519 u88 88) u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z2130 u97 97) u106 106),Z3320,(R Z6338 u116 116)⟩,⟨⟨(R u79 Z749 79),(R (R Z7823 u44 44) u104 104),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u113 Z2573 113),Z3811,Z6624⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2906 u104 104) u116 116),(R (R (R (R Z5404 u22 22) u48 48) u86 86) u112 112),(R Z6948 u88 88)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7222 u44 44) u82 82),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u100 Z1846 100),Z3211,(R (R Z6152 u10 10) u44 44)⟩,⟨⟨(R u79 Z551 79),(R (R Z7550 u88 88) u104 104),(R u79 Z551 79),(R u79 Z551 79)⟩,Z2238,Z3491,Z6412⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z2671 u20 20) u36 36),Z3873,(R Z6664 u116 116)⟩,⟨Z1393,(R u113 Z2953 113),Z5829,(R (R Z7042 u10 10) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7096 u10 10),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1499,(R u63 Z3024 63),Z6016⟩,⟨⟨(R u15 Z320 15),(R Z7279 u82 82),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u102 Z1960 102),(R u127 Z3250 127),(R Z6204 u82 82)⟩,⟨⟨Z702,(R Z7626 u44 44),Z702,Z702⟩,Z2401,Z3620,(R Z6542 u104 104)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2778 u22 22) u38 38),Z4880,(R (R Z6731 u10 10) u82 82)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7133 u10 10),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1552 u86 86) u90 90),(R (R Z3096 u28 28) u44 44),Z6064⟩,⟨⟨Z390,(R (R Z7404 u88 88) u104 104),Z390,Z390⟩,Z2019,(R u63 Z3271 63),Z6250⟩,⟨⟨Z721,(R (R Z7749 u44 44) u104 104),Z721,Z721⟩,Z2541,Z3686,Z6594⟩,⟨Z1191,(R u127 Z2847 127),(R (R Z5324 u22 22) u86 86),(R (R Z6884 u10 10) u82 82)⟩⟩,⟨⟨⟨Z141,(R (R Z7170 u10 10) u116 116),Z141,Z141⟩,Z1712,(R u127 Z3163 127),(R Z6112 u10 10)⟩,⟨⟨(R u65 Z450 65),(R (R Z7524 u88 88) u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z2135 u97 97),Z3375,(R Z6366 u88 88)⟩,⟨⟨(R u79 Z753 79),(R Z7837 u116 116),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u49 Z2597 49),Z3826,(R (R Z6634 u44 44) u104 104)⟩,⟨(R u26 Z1295 26),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R (R Z5412 u22 22) u48 48) u86 86) u112 112),(R Z6955 u88 88)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z7241 u82 82) u104 104),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R u100 Z1865 100) u104 104) u116 116),Z3217,(R Z6164 u10 10)⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R (R (R Z7558 u44 44) u88 88) u116 116),(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44)⟩,(R (R (R Z2291 u76 76) u106 106) u112 112),Z3505,Z6426⟩,⟨(R (R Z941 u17 17) u20 20),(R u49 Z2717 49),Z3881,(R Z6682 u44 44)⟩,⟨(R u92 (R (R Z1443 u76 76) u90 90) 92),Z2961,(R (R Z5863 u48 48) u112 112),(R (R (R Z7048 u10 10) u44 44) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7105 u10 10),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1510,(R u127 Z3050 127),Z6024⟩,⟨⟨(R u79 Z341 79),(R Z7289 u82 82),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u102 Z1970 102),(R u127 Z3254 127),(R Z6212 u82 82)⟩,⟨⟨Z708,(R Z7707 u44 44),Z708,Z708⟩,(R u127 (R u79 Z2447 79) 127),Z3639,(R Z6558 u116 116)⟩,⟨Z1130,(R u102 Z2793 102),Z4895,(R (R Z6745 u10 10) u116 116)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7152 u10 10) u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u63 (R u15 Z1573 15) 63),Z3109,(R Z6074 u104 104)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z7494 u88 88) u104 104),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,(R Z2028 u104 104),(R u127 Z3294 127),(R Z6282 u116 116)⟩,⟨⟨(R u15 Z741 15),(R Z7756 u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u49 Z2545 49),Z3765,(R Z6602 u104 104)⟩,⟨Z1235,Z2855,(R (R Z5352 u22 22) u86 86),(R (R Z6894 u10 10) u104 104)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z7205 u82 82) u88 88),(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R Z1788 u33 33) u36 36),Z3194,(R Z6130 u10 10)⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z7528 u88 88) u116 116),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,(R u42 Z2153 42),Z3432,(R (R Z6374 u88 88) u104 104)⟩,⟨⟨Z758,(R Z7850 u116 116),Z758,Z758⟩,(R u113 Z2633 113),Z3858,(R (R Z6642 u104 104) u116 116)⟩,⟨(R (R u26 (R Z1314 u10 10) 26) u28 28),(R u49 Z2921 49),(R (R Z5416 u22 22) u86 86),(R Z6987 u44 44)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z7247 u82 82),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R (R Z1893 u33 33) u38 38),Z3222,(R Z6174 u82 82)⟩,⟨⟨(R u15 Z622 15),(R Z7563 u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2344,Z3566,(R Z6438 u116 116)⟩,⟨(R u84 Z951 84),(R u113 Z2732 113),(R (R Z4764 u48 48) u112 112),(R Z6692 u116 116)⟩,⟨Z1471,(R u26 Z2980 26),(R Z5960 u10 10),(R (R Z7054 u10 10) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7120 u10 10),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u26 Z1519 26),(R u127 Z3061 127),(R Z6034 u82 82)⟩,⟨⟨Z349,(R (R Z7315 u44 44) u88 88),Z349,Z349⟩,(R (R u102 Z1974 102) u104 104),(R u127 Z3258 127),(R Z6220 u82 82)⟩,⟨⟨Z713,(R Z7717 u104 104),Z713,Z713⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3649,Z6570⟩,⟨Z1171,(R u63 Z2814 63),(R (R Z5077 u22 22) u86 86),(R Z6800 u88 88)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7156 u10 10) u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u127 (R u79 Z1599 79) 127),(R Z3118 u116 116),Z6088⟩,⟨⟨(R u1 Z426 1),(R Z7512 u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,Z2095,(R Z3316 u112 112),Z6310⟩,⟨⟨(R u79 Z745 79),(R Z7767 u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u49 Z2549 49),Z3793,(R Z6612 u44 44)⟩,⟨Z1277,Z2875,(R (R Z5370 u22 22) u86 86),(R (R Z6903 u82 82) u88 88)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u100 Z1798 100),Z3199,(R (R Z6144 u10 10) u104 104)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z7541 u44 44) u88 88),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,Z2223,Z3463,(R (R Z6390 u88 88) u116 116)⟩,⟨(R u15 Z766 15),(R Z2645 u116 116),Z3864,(R Z6650 u104 104)⟩,⟨(R u92 Z1370 92),(R u113 Z2943 113),(R (R Z5728 u48 48) u112 112),(R Z7027 u44 44)⟩⟩,⟨⟨⟨Z275,(R Z7255 u82 82),Z275,Z275⟩,(R u102 Z1900 102),Z3226,(R Z6182 u82 82)⟩,⟨⟨(R u79 Z656 79),Z7578,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u42 Z2354 42),Z3579,Z6447⟩,⟨(R (R (R u84 (R Z1019 u82 82) 84) u88 88) u116 116),(R u113 Z2743 113),(R (R (R (R Z4795 u22 22) u48 48) u86 86) u112 112),(R Z6708 u116 116)⟩,⟨Z1481,Z3002,(R Z5976 u88 88),(R (R Z7086 u10 10) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z7092 u10 10) u88 88) u116 116),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1495,(R (R Z3016 u90 90) u106 106),(R Z6004 u104 104)⟩,⟨⟨(R Z294 u86 86),(R (R (R Z7275 u82 82) u104 104) u116 116),(R Z294 u86 86),(R Z294 u86 86)⟩,(R u102 Z1956 102),(R u63 Z3247 63),(R Z6198 u82 82)⟩,⟨⟨Z671,Z7610,Z671,Z671⟩,Z2384,Z3616,Z6534⟩,⟨Z1065,(R Z2774 u38 38),Z4877,(R Z6726 u44 44)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7127 u10 10),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1547 u86 86) u90 90),Z3082,(R Z6046 u88 88)⟩,⟨⟨Z372,Z7366,Z372,Z372⟩,Z2002,(R u63 Z3265 63),Z6234⟩,⟨⟨Z718,Z7729,Z718,Z718⟩,(R u113 Z2531 113),Z3682,Z6588⟩,⟨(R Z1180 u88 88),(R u127 Z2840 127),(R (R Z5315 u22 22) u86 86),(R Z6841 u104 104)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7163 u10 10) u44 44),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1644 92),(R u127 Z3153 127),(R (R Z6104 u10 10) u82 82)⟩,⟨⟨(R u65 Z446 65),(R Z7520 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z2131 u97 97) u106 106),Z3352,Z6344⟩,⟨⟨(R u79 Z750 79),(R (R (R Z7824 u44 44) u104 104) u116 116),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u113 Z2575 113),Z3813,Z6628⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z2907 u88 88) u116 116),(R (R Z5405 u22 22) u86 86),(R Z6949 u88 88)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7223 u82 82),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u100 Z1848 100),Z3212,(R Z6156 u10 10)⟩,⟨⟨(R u79 Z555 79),(R (R Z7551 u88 88) u104 104),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2240,Z3495,Z6414⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),Z2700,Z3874,Z6668⟩,⟨(R u92 (R u84 Z1425 84) 92),(R u113 Z2955 113),(R (R Z5833 u48 48) u112 112),(R (R Z7043 u10 10) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7100 u10 10) u104 104),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1500,(R u63 Z3025 63),(R Z6018 u116 116)⟩,⟨⟨(R u79 Z334 79),(R Z7282 u82 82),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u102 Z1967 102),(R u127 Z3251 127),(R (R Z6206 u82 82) u104 104)⟩,⟨⟨Z704,Z7629,Z704,Z704⟩,(R u63 (R u15 Z2421 15) 63),Z3632,(R Z6544 u104 104)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u102 Z2782 102),(R (R Z4890 u48 48) u112 112),(R (R Z6734 u10 10) u88 88)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7136 u10 10),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u63 (R u15 Z1563 15) 63),Z3100,Z6066⟩,⟨⟨(R Z400 u88 88),(R (R Z7406 u44 44) u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,(R Z2024 u104 104),(R u63 Z3273 63),Z6256⟩,⟨⟨Z722,(R (R Z7751 u104 104) u116 116),Z722,Z722⟩,(R u49 Z2542 49),Z3688,Z6596⟩,⟨Z1192,(R u127 Z2849 127),(R (R Z5326 u22 22) u86 86),(R (R Z6887 u10 10) u88 88)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z7171 u10 10) u116 116),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R (R Z1735 u33 33) u36 36) u38 38),(R u127 Z3164 127),(R (R Z6116 u10 10) u88 88)⟩,⟨⟨(R u65 Z452 65),(R Z7525 u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u42 Z2141 42),Z3378,(R Z6368 u88 88)⟩,⟨⟨(R u79 Z754 79),(R Z7841 u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u49 Z2598 49),Z3828,(R (R Z6636 u44 44) u104 104)⟩,⟨(R u26 Z1297 26),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R (R Z5413 u22 22) u48 48) u86 86) u112 112),(R Z6957 u88 88)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7243 u44 44) u82 82),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R u100 Z1867 100) u104 104) u116 116),Z3218,(R Z6166 u10 10)⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R (R Z7559 u44 44) u88 88),(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,Z2300,Z3517,(R Z6430 u44 44)⟩,⟨(R u84 Z948 84),(R u49 Z2719 49),Z3884,(R Z6684 u44 44)⟩,⟨Z1447,Z2965,(R (R Z5869 u48 48) u112 112),(R (R (R Z7050 u10 10) u82 82) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7106 u10 10),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u26 Z1512 26),(R u127 Z3051 127),Z6026⟩,⟨⟨(R u79 Z343 79),(R (R Z7290 u82 82) u116 116),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R u102 Z1971 102) u104 104),(R u127 Z3255 127),(R (R Z6214 u44 44) u82 82)⟩,⟨⟨Z709,(R (R Z7713 u44 44) u104 104),Z709,Z709⟩,(R u49 Z2509 49),Z3641,(R Z6560 u116 116)⟩,⟨Z1154,(R u102 Z2796 102),(R (R Z4899 u48 48) u112 112),(R Z6746 u10 10)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z7153 u10 10) u44 44) u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u127 (R u79 Z1589 79) 127),(R u92 Z3110 92),Z6080⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z7496 u44 44) u88 88),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,Z2040,(R u127 Z3295 127),Z6288⟩,⟨⟨(R u79 Z742 79),(R Z7762 u44 44),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u49 Z2546 49),Z3767,(R Z6604 u104 104)⟩,⟨(R u26 Z1236 26),Z2859,(R (R (R (R Z5359 u22 22) u48 48) u86 86) u112 112),(R (R Z6898 u10 10) u116 116)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R (R Z1789 u33 33) u36 36),Z3195,(R Z6132 u10 10)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z7530 u88 88),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,Z2189,Z3437,(R (R Z6376 u88 88) u104 104)⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z7852 u116 116),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,(R u113 Z2634 113),Z3860,(R (R Z6644 u104 104) u116 116)⟩,⟨(R Z1364 u28 28),(R u49 Z2930 49),(R (R Z5417 u22 22) u86 86),(R Z6994 u104 104)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z7250 u82 82) u104 104),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,(R (R Z1894 u33 33) u38 38),Z3223,(R Z6176 u82 82)⟩,⟨⟨(R u79 Z646 79),(R (R Z7564 u88 88) u116 116),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2345,Z3572,Z6442⟩,⟨(R u84 Z952 84),(R u113 Z2733 113),(R (R Z4784 u22 22) u86 86),Z6696⟩,⟨Z1478,(R u42 (R u26 Z2981 26) 42),(R Z5964 u82 82),(R (R Z7082 u10 10) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7121 u10 10) u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1529,(R u127 Z3062 127),(R Z6036 u82 82)⟩,⟨⟨Z353,(R Z7348 u44 44),Z353,Z353⟩,(R u102 Z1975 102),(R u127 Z3259 127),(R (R Z6222 u82 82) u116 116)⟩,⟨⟨Z714,(R Z7718 u44 44),Z714,Z714⟩,(R u113 Z2525 113),Z3661,Z6572⟩,⟨Z1174,(R u63 Z2815 63),(R (R (R (R Z5084 u22 22) u48 48) u86 86) u112 112),(R (R Z6801 u44 44) u88 88)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7157 u10 10) u104 104),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1606,(R u63 Z3128 63),(R Z6090 u116 116)⟩,⟨⟨(R u65 Z434 65),(R (R Z7515 u88 88) u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,Z2102,Z3317,Z6314⟩,⟨⟨(R u79 Z746 79),Z7768,(R u79 Z746 79),(R u79 Z746 79)⟩,(R u49 Z2550 49),Z3794,Z6616⟩,⟨Z1280,Z2878,(R (R Z5371 u22 22) u86 86),(R (R Z6912 u44 44) u82 82)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7213 u82 82) u88 88),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u100 Z1799 100),Z3203,(R Z6146 u10 10)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z7546 u88 88) u104 104),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,Z2224,Z3467,(R Z6394 u88 88)⟩,⟨(R u79 Z786 79),Z2652,Z3866,(R Z6652 u104 104)⟩,⟨(R u92 Z1371 92),(R u113 Z2946 113),Z5729,Z7036⟩⟩,⟨⟨⟨(R u102 Z277 102),(R Z7256 u82 82),(R u102 Z277 102),(R u102 Z277 102)⟩,(R u102 Z1901 102),Z3227,(R Z6184 u82 82)⟩,⟨⟨(R u79 Z657 79),(R Z7581 u104 104),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2358,Z3589,Z6448⟩,⟨(R (R Z1046 u17 17) u22 22),(R u113 Z2744 113),(R (R Z4796 u22 22) u86 86),Z6712⟩,⟨Z1482,(R Z3012 u106 106),Z5994,(R (R (R Z7088 u10 10) u88 88) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7093 u10 10) u88 88),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1496,(R (R Z3017 u90 90) u106 106),Z6008⟩,⟨⟨(R u15 Z308 15),(R (R Z7276 u82 82) u104 104),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u102 Z1957 102),(R u127 Z3248 127),(R Z6200 u82 82)⟩,⟨⟨Z691,(R (R Z7613 u44 44) u104 104),Z691,Z691⟩,(R u102 Z2394 102),Z3618,Z6536⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z2775 u22 22),Z4878,Z6727⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7131 u10 10),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1548 u86 86) u90 90),(R Z3093 u28 28),Z6050⟩,⟨⟨Z377,(R (R Z7389 u44 44) u116 116),Z377,Z377⟩,Z2015,(R u63 Z3266 63),(R Z6240 u88 88)⟩,⟨⟨Z719,(R Z7730 u116 116),Z719,Z719⟩,(R u113 Z2534 113),Z3683,(R Z6590 u116 116)⟩,⟨Z1181,(R u127 Z2841 127),(R (R Z5316 u22 22) u86 86),(R (R Z6864 u44 44) u104 104)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7166 u10 10) u44 44),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1645 92),(R u127 Z3154 127),(R Z6106 u10 10)⟩,⟨⟨(R u65 Z447 65),(R Z7521 u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z2133 u97 97) u106 106),Z3357,(R Z6362 u88 88)⟩,⟨⟨(R u79 Z751 79),(R (R Z7825 u44 44) u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R Z2593 u82 82) u116 116),Z3816,(R Z6630 u104 104)⟩,⟨(R Z1287 u81 81),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R (R Z5408 u22 22) u48 48) u86 86) u112 112),(R (R Z6952 u88 88) u104 104)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7224 u82 82) u116 116),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u100 Z1853 100),Z3214,(R (R Z6160 u10 10) u116 116)⟩,⟨⟨(R u79 Z556 79),(R (R Z7552 u44 44) u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2241,Z3496,Z6418⟩,⟨Z917,(R u49 Z2706 49),Z3875,(R Z6676 u44 44)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R u113 Z2956 113),(R (R Z5834 u48 48) u112 112),(R (R (R Z7046 u10 10) u82 82) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7102 u10 10) u44 44),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z1501 26),(R u127 Z3045 127),(R Z6020 u116 116)⟩,⟨⟨(R u79 Z335 79),(R (R Z7283 u44 44) u82 82),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u102 Z1968 102),(R u127 Z3252 127),(R (R Z6208 u82 82) u104 104)⟩,⟨⟨Z705,Z7696,Z705,Z705⟩,(R u127 (R u79 Z2443 79) 127),Z3633,Z6548⟩,⟨(R Z1075 u81 81),(R u102 Z2787 102),Z4891,(R Z6735 u10 10)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7144 u10 10),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u63 (R u15 Z1569 15) 63),(R u92 Z3101 92),Z6068⟩,⟨⟨(R Z401 u104 104),(R Z7490 u88 88),(R Z401 u104 104),(R Z401 u104 104)⟩,(R Z2025 u104 104),(R u127 Z3291 127),Z6262⟩,⟨⟨Z723,(R Z7752 u104 104),Z723,Z723⟩,(R u49 Z2543 49),Z3756,Z6598⟩,⟨Z1202,(R u127 Z2850 127),(R (R Z5346 u22 22) u86 86),(R Z6890 u10 10)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z7172 u10 10),(R u84 Z173 84),(R u84 Z173 84)⟩,(R u102 (R u100 Z1750 100) 102),(R u127 Z3166 127),(R Z6120 u10 10)⟩,⟨⟨Z455,(R (R Z7526 u44 44) u88 88),Z455,Z455⟩,(R u42 Z2142 42),Z3380,(R Z6370 u88 88)⟩,⟨⟨(R u79 Z755 79),(R (R Z7843 u44 44) u116 116),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u49 Z2610 49),Z3830,(R Z6638 u104 104)⟩,⟨(R u26 Z1306 26),Z2912,(R (R (R (R Z5414 u22 22) u48 48) u86 86) u112 112),(R Z6958 u88 88)⟩⟩,⟨⟨⟨Z244,(R Z7244 u82 82),Z244,Z244⟩,(R (R (R u100 Z1869 100) u104 104) u116 116),Z3220,(R Z6168 u10 10)⟩,⟨⟨Z618,(R (R Z7560 u44 44) u88 88),Z618,Z618⟩,Z2342,Z3536,(R Z6432 u44 44)⟩,⟨(R u84 Z949 84),(R u113 Z2727 113),Z3885,(R Z6686 u44 44)⟩,⟨Z1466,(R u42 Z2977 42),(R (R Z5870 u48 48) u112 112),(R (R Z7051 u10 10) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z7118 u10 10),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u26 Z1513 26),(R u127 Z3056 127),Z6028⟩,⟨⟨(R u79 Z344 79),(R (R Z7291 u82 82) u116 116),(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R u102 Z1972 102) u104 104),(R u127 Z3256 127),(R (R Z6216 u44 44) u82 82)⟩,⟨⟨Z710,(R (R Z7715 u104 104) u116 116),Z710,Z710⟩,(R u49 Z2510 49),Z3642,Z6564⟩,⟨Z1167,(R Z2801 u86 86),(R (R Z4900 u48 48) u112 112),(R Z6747 u10 10)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7154 u10 10) u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u127 (R u79 Z1595 79) 127),(R u92 Z3113 92),(R Z6082 u44 44)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z7498 u88 88) u116 116),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,(R u42 Z2084 42),(R u127 Z3297 127),(R Z6296 u88 88)⟩,⟨⟨(R u79 Z743 79),(R Z7763 u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u49 Z2547 49),Z3769,Z6608⟩,⟨Z1273,Z2871,(R (R Z5362 u22 22) u86 86),(R Z6899 u10 10)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u100 Z1796 100),Z3196,(R Z6136 u10 10)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z7534 u44 44) u88 88),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z2217,Z3456,(R Z6380 u88 88)⟩,⟨(R u15 (R u12 Z763 12) 15),(R u113 Z2635 113),Z3861,(R Z6646 u104 104)⟩,⟨(R Z1366 u28 28),(R u49 Z2932 49),Z5485,(R (R Z7017 u44 44) u104 104)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z7251 u82 82),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R (R Z1896 u33 33) u38 38),Z3224,(R (R Z6178 u82 82) u88 88)⟩,⟨⟨(R u79 Z647 79),(R (R Z7565 u88 88) u116 116),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2347,Z3575,Z6444⟩,⟨(R Z969 u81 81),(R u113 Z2738 113),(R (R Z4788 u22 22) u86 86),(R Z6702 u116 116)⟩,⟨Z1479,(R u42 (R u26 Z2984 26) 42),Z5970,(R (R Z7084 u10 10) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7123 u10 10) u44 44),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1530,(R u127 Z3063 127),Z6038⟩,⟨⟨Z365,(R Z7355 u104 104),Z365,Z365⟩,(R (R u102 Z1976 102) u104 104),(R u127 Z3260 127),(R Z6226 u82 82)⟩,⟨⟨Z715,(R (R Z7724 u44 44) u116 116),Z715,Z715⟩,(R u113 Z2526 113),Z3663,(R Z6574 u104 104)⟩,⟨(R Z1176 u88 88),(R u63 Z2821 63),(R (R Z5087 u22 22) u86 86),(R Z6802 u88 88)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7158 u10 10) u44 44),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1627 u28 28),Z3149,(R Z6092 u116 116)⟩,⟨⟨(R u65 Z437 65),(R (R Z7517 u44 44) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,Z2121,Z3318,(R Z6322 u104 104)⟩,⟨⟨(R u79 Z747 79),(R (R Z7788 u44 44) u116 116),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u49 Z2551 49),Z3800,(R Z6618 u116 116)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2880,(R (R Z5372 u22 22) u86 86),(R Z6915 u82 82)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z7214 u82 82) u88 88),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u100 Z1800 100),Z3208,(R Z6148 u10 10)⟩,⟨⟨(R u15 Z524 15),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u15 Z524 15),(R u15 Z524 15)⟩,Z2236,Z3488,(R Z6396 u88 88)⟩,⟨(R u79 Z787 79),(R Z2668 u36 36),Z3868,(R Z6656 u44 44)⟩,⟨(R u92 Z1375 92),(R u113 Z2947 113),(R (R Z5747 u48 48) u112 112),(R (R (R Z7039 u10 10) u82 82) u88 88)⟩⟩,⟨⟨⟨(R u102 Z282 102),(R Z7270 u82 82),(R u102 Z282 102),(R u102 Z282 102)⟩,(R u102 Z1907 102),Z3228,(R Z6190 u82 82)⟩,⟨⟨(R u79 Z658 79),(R Z7583 u44 44),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u42 Z2367 42),Z3613,Z6494⟩,⟨(R (R Z1048 u17 17) u22 22),(R u113 Z2745 113),(R (R Z4797 u22 22) u86 86),(R Z6713 u10 10)⟩,⟨Z1490,(R Z3013 u90 90),Z5998,(R (R Z7089 u10 10) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z7094 u10 10) u88 88),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1497,Z3018,(R Z6012 u44 44)⟩,⟨⟨(R u15 Z309 15),(R (R Z7277 u82 82) u104 104),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u102 Z1958 102),(R u127 Z3249 127),(R Z6202 u82 82)⟩,⟨⟨(R Z692 u10 10),(R Z7617 u104 104),(R Z692 u10 10),(R Z692 u10 10)⟩,(R (R Z2397 u106 106) u112 112),Z3619,Z6540⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z2776 u22 22) u38 38),(R (R Z4879 u48 48) u112 112),Z6730⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7132 u10 10) u44 44),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1551 u86 86) u90 90),(R (R Z3094 u28 28) u44 44),Z6060⟩,⟨⟨Z380,(R Z7401 u88 88),Z380,Z380⟩,Z2016,(R u63 Z3269 63),Z6242⟩,⟨⟨Z720,(R Z7734 u104 104),Z720,Z720⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3684,(R Z6592 u116 116)⟩,⟨Z1190,(R u127 Z2846 127),(R (R (R (R Z5323 u22 22) u48 48) u86 86) u112 112),(R Z6865 u104 104)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7169 u10 10),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1656 u88 88),(R u127 Z3162 127),(R Z6108 u10 10)⟩,⟨⟨(R u65 Z449 65),(R Z7523 u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z2134 u97 97) u106 106),Z3359,(R Z6364 u88 88)⟩,⟨⟨(R u79 Z752 79),(R (R Z7826 u44 44) u104 104),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2594,Z3817,(R Z6632 u104 104)⟩,⟨(R u26 Z1293 26),(R (R Z2909 u88 88) u104 104),(R (R Z5409 u22 22) u86 86),(R (R Z6954 u44 44) u88 88)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7238 u82 82),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u100 Z1859 100),Z3216,(R Z6162 u10 10)⟩,⟨⟨(R u79 Z557 79),(R (R Z7557 u44 44) u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u100 Z2276 100),Z3498,(R Z6422 u104 104)⟩,⟨(R (R Z940 u17 17) u20 20),(R u49 Z2707 49),Z3880,(R (R Z6680 u44 44) u116 116)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R u113 Z2958 113),(R (R Z5857 u48 48) u112 112),(R (R Z7047 u10 10) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7104 u10 10) u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u26 Z1507 26),(R u127 Z3049 127),Z6022⟩,⟨⟨(R u79 Z340 79),(R (R Z7286 u44 44) u82 82),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u102 Z1969 102),(R u127 Z3253 127),(R Z6210 u82 82)⟩,⟨⟨Z707,(R Z7700 u44 44),Z707,Z707⟩,(R u127 (R u79 Z2446 79) 127),Z3635,Z6556⟩,⟨Z1129,(R u102 Z2791 102),(R (R Z4894 u48 48) u112 112),(R Z6737 u10 10)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z7151 u10 10),(R Z87 u82 82),(R Z87 u82 82)⟩,(R u63 (R u15 Z1572 15) 63),(R u92 Z3107 92),Z6070⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z7491 u88 88),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R Z2027 u104 104),(R u127 Z3292 127),Z6264⟩,⟨⟨(R u15 Z731 15),(R Z7753 u104 104),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u49 Z2544 49),Z3763,Z6600⟩,⟨(R (R Z1204 u20 20) u22 22),(R u127 Z2852 127),(R (R (R (R Z5348 u22 22) u48 48) u86 86) u112 112),(R Z6891 u10 10)⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),(R (R Z7204 u82 82) u88 88),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,(R u102 (R u100 Z1751 100) 102),Z3177,(R Z6128 u10 10)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z7527 u88 88),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R u42 Z2144 42),Z3397,(R Z6372 u88 88)⟩,⟨⟨(R u79 Z757 79),(R (R Z7846 u44 44) u116 116),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u113 Z2632 113),Z3854,(R Z6640 u104 104)⟩,⟨(R (R u26 (R Z1311 u10 10) 26) u28 28),(R u49 Z2920 49),(R (R Z5415 u22 22) u86 86),Z6969⟩⟩,⟨⟨⟨Z247,(R (R Z7245 u82 82) u116 116),Z247,Z247⟩,(R (R (R u100 Z1870 100) u104 104) u116 116),Z3221,(R Z6170 u82 82)⟩,⟨⟨(R u15 Z621 15),(R Z7562 u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2343,Z3546,Z6434⟩,⟨(R u84 Z950 84),(R u113 Z2731 113),Z3886,(R Z6688 u44 44)⟩,⟨Z1470,(R u26 Z2978 26),(R Z5882 u10 10),(R (R Z7052 u10 10) u82 82)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7119 u10 10),Z35,Z35⟩,Z1516,(R u127 Z3057 127),(R Z6032 u10 10)⟩,⟨⟨(R u79 Z346 79),(R Z7292 u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R u102 Z1973 102) u104 104),(R u127 Z3257 127),(R Z6218 u82 82)⟩,⟨⟨Z711,(R Z7716 u104 104),Z711,Z711⟩,(R u49 Z2514 49),Z3644,Z6566⟩,⟨Z1168,Z2806,(R (R Z5076 u22 22) u86 86),(R Z6796 u88 88)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z7155 u10 10) u104 104) u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u127 (R u79 Z1598 79) 127),(R u92 Z3116 92),(R Z6084 u44 44)⟩,⟨⟨Z406,(R Z7499 u88 88),Z406,Z406⟩,(R u42 Z2089 42),(R u127 Z3299 127),Z6298⟩,⟨⟨(R u79 Z744 79),(R Z7766 u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u49 Z2548 49),Z3773,(R Z6610 u44 44)⟩,⟨Z1274,Z2872,(R (R (R (R Z5369 u22 22) u48 48) u86 86) u112 112),(R Z6900 u10 10)⟩⟩,⟨⟨⟨Z194,(R (R Z7211 u82 82) u88 88),Z194,Z194⟩,(R u100 Z1797 100),Z3197,(R Z6140 u10 10)⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z7539 u88 88) u104 104),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,Z2218,Z3460,(R (R Z6382 u44 44) u88 88)⟩,⟨(R u15 (R u12 Z764 12) 15),(R u113 Z2636 113),Z3863,(R Z6648 u104 104)⟩,⟨(R u92 Z1369 92),(R u113 Z2940 113),(R (R Z5639 u48 48) u112 112),(R Z7018 u104 104)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R Z7253 u82 82),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,(R u102 Z1899 102),Z3225,(R (R Z6180 u82 82) u88 88)⟩,⟨⟨(R u79 Z648 79),(R Z7566 u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2348,Z3578,Z6446⟩,⟨(R u92 (R u84 Z1004 84) 92),(R u113 Z2739 113),(R (R Z4793 u22 22) u86 86),(R Z6706 u116 116)⟩,⟨Z1480,Z2992,(R Z5974 u88 88),(R (R Z7085 u10 10) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7125 u10 10) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1536,Z3068,Z6040⟩,⟨⟨Z366,Z7364,Z366,Z366⟩,Z1978,(R u127 Z3261 127),(R Z6228 u82 82)⟩,⟨⟨Z716,(R Z7725 u44 44),Z716,Z716⟩,(R u113 Z2527 113),Z3670,Z6580⟩,⟨(R Z1177 u88 88),(R u127 Z2834 127),(R (R Z5187 u48 48) u112 112),(R Z6804 u88 88)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7159 u10 10),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1629 u28 28),(R u127 Z3151 127),Z6100⟩,⟨⟨(R u65 Z440 65),(R Z7518 u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,Z2125,Z3319,(R Z6330 u44 44)⟩,⟨⟨(R u79 Z748 79),Z7817,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u113 Z2572 113),Z3810,(R Z6620 u116 116)⟩,⟨(R (R Z1283 u81 81) u90 90),Z2884,(R (R (R (R Z5393 u22 22) u48 48) u86 86) u112 112),(R Z6946 u88 88)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7220 u82 82) u104 104),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1817 u97 97),Z3210,(R (R Z6150 u10 10) u44 44)⟩,⟨⟨(R u79 Z550 79),(R (R Z7548 u88 88) u104 104),(R u79 Z550 79),(R u79 Z550 79)⟩,Z2237,Z3489,Z6410⟩,⟨(R u79 Z792 79),(R (R Z2670 u20 20) u36 36),Z3869,Z6660⟩,⟨(R u92 Z1376 92),(R u113 Z2952 113),(R (R Z5828 u48 48) u112 112),(R (R Z7040 u10 10) u82 82)⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R Z7272 u82 82) u104 104),(R u102 Z286 102),(R u102 Z286 102)⟩,(R Z1923 u97 97),Z3229,(R Z6194 u82 82)⟩,⟨⟨(R u79 Z659 79),Z7584,(R u79 Z659 79),(R u79 Z659 79)⟩,(R u102 Z2382 102),Z3614,Z6496⟩,⟨Z1063,Z2750,(R (R Z4798 u22 22) u86 86),(R Z6714 u82 82)⟩,⟨Z1491,(R (R Z3014 u90 90) u106 106),Z6000,(R (R (R Z7090 u10 10) u44 44) u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15706 ok15706)
