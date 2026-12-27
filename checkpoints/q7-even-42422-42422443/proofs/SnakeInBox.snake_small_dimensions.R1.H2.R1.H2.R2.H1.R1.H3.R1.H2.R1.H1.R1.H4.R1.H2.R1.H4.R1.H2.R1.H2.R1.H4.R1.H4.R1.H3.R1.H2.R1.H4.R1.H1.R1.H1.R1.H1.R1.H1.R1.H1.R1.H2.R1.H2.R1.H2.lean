import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s29325 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212585238552) (lf 57349) (lf 57349)) (node (lf 819750800901554310) (lf 14362001448) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 1004418175020449804) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880247) (lf 127550328864788) (lf 16577880247) (lf 16577880247))) (node (node (lf 2885902347) (lf 117661435977814) (lf 2885902347) (lf 2885902347)) (node (lf 8929061901273685835922) (lf 131953610063926) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549291054346977304) (lf 860288695843356722) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2105473) (lf 7231952437086679138354) (lf 2105473) (lf 2105473))) (node (node (lf 14161207443) (lf 963882480107700240) (lf 14161207443) (lf 14161207443)) (node (lf 94300641405253634983526424) (lf 112162266153012) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1990887) (lf 108858899685446) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 1098979471933669432) (lf 3359031) (lf 3359031))) (node (node (lf 12684861581) (lf 8855401009271242670104) (lf 12684861581) (lf 12684861581)) (node (lf 614467) (lf 1008919579651211342) (lf 614467) (lf 614467)) (node (lf 1126030764498567338) (lf 7231970430594467725324) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3539297))) (node (node (node (lf 1597575) (lf 123156241842216) (lf 1597575) (lf 1597575)) (node (lf 102816082649227) (lf 1135009369000722472) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 107764957872148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056315) (lf 828753596270444582) (lf 2056315) (lf 2056315))) (node (node (lf 1206980094371930122) (lf 123156242038880) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 103916265447603) (lf 983104) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224371956382669815962) (lf 909832140437930040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 9002920932959310135346) (lf 3187075) (lf 3187075))) (node (node (lf 5838921751) (lf 10200875032) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 8265123228703135580212) (lf 103916399583387) (lf 103916399583387)) (node (lf 893029) (lf 7248535632) (lf 893029) (lf 893029)) (node (lf 3547567) (lf 945859283089244220) (lf 3547567) (lf 3547567))) (node (node (lf 1826971) (lf 95667980976156) (lf 1826971) (lf 1826971)) (node (lf 8412634141899923931268) (lf 1008919579919646798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943791) (lf 1044912086612508684) (lf 16040943791) (lf 16040943791)) (lf 3342701))) (node (node (node (lf 2617368583) (lf 1671363) (lf 2617368583) (lf 2617368583)) (node (lf 11745419407) (lf 131955086458920) (lf 11745419407) (lf 11745419407)) (node (lf 14698602707) (lf 134155384815636) (lf 14698602707) (lf 14698602707)) (node (lf 68727329366077) (lf 1044926379995037734) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5301739535) (lf 810727101253877776) (lf 5301739535) (lf 5301739535)) (node (lf 101717107859607) (lf 16913105020) (lf 101717107859607) (lf 101717107859607)) (node (lf 1679517) (lf 1044957721713770556) (lf 1679517) (lf 1679517)) (node (lf 3277077) (lf 7305793459875714990136) (lf 3277077) (lf 3277077))) (node (node (lf 48932092846101) (lf 119856968712216) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064504349) (lf 1008908577555349562) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577798375) (lf 134153237332056) (lf 16577798375) (lf 16577798375)) (node (lf 3490127) (lf 1044942872669519940) (lf 3490127) (lf 3490127))) (node (node (lf 6509830161) (lf 900818891990007836) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 963883578008715342) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986896947) (lf 97862440861716) (lf 7986896947) (lf 7986896947)) (lf 3539321))) (node (node (node (lf 10268844165) (lf 1008906383028650038) (lf 10268844165) (lf 10268844165)) (node (lf 63225878470707) (lf 100067638165556) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426915254343) (lf 1044957720237375526) (lf 65426915254343) (lf 65426915254343)) (node (lf 909407) (lf 828755795830571050) (lf 909407) (lf 909407))) (node (node (lf 1187857) (lf 123154966773776) (lf 1187857) (lf 1187857)) (node (lf 35737953558553) (lf 138554572243056) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450596896) (lf 107758515585092) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3227941) (lf 8560199078488010473528) (lf 3227941) (lf 3227941))) (node (node (lf 12550627467) (lf 1008889885857677336) (lf 12550627467) (lf 12550627467)) (node (lf 138551150149788) (lf 138552156323904) (lf 138551150149788) (lf 138551150149788)) (node (lf 131957033582820) (lf 747674509326467084) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178841) (lf 127550597431376) (lf 3178841) (lf 3178841))) (node (node (lf 1315106070263562244) (lf 981896879422521372) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 12175328519691862294538) (lf 122607492390962) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727597867061) (lf 909830483788398612) (lf 68727597867061) (lf 68727597867061)) (lf 112163273441296)))) (node (node (node (node (lf 155655) (lf 89620667170844) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 983080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 76973062479884) (lf 1695823) (lf 1695823)) (node (lf 1112522164304265398) (lf 134148204101652) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11476770955) (lf 131955087138928) (lf 11476770955) (lf 11476770955)) (node (lf 4094074931) (lf 13691732026) (lf 4094074931) (lf 4094074931)) (node (lf 67626072694859) (lf 1004410480989077554) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658067521) (lf 8560118010396182773810) (lf 8658067521) (lf 8658067521))) (node (node (lf 945853788618670227) (lf 7896134284241535614992) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12416630936) (lf 1135006070465888308) (lf 12416630936) (lf 12416630936)) (node (lf 1925315) (lf 111057050402890) (lf 1925315) (lf 1925315)) (node (lf 3277113) (lf 882808888305942588) (lf 3277113) (lf 3277113))) (node (node (lf 221199) (lf 8855419023669752184856) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 981902379933450326) (lf 1663171) (lf 1663171)) (node (lf 1639378441600868458) (lf 846753703007846412) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3342691))) (node (node (node (lf 1597587) (lf 11677491246) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 123151745286184) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192721) (lf 122609103093780) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255135803) (lf 828753598149492774) (lf 8255135803) (lf 8255135803))) (node (node (lf 112710479093899) (lf 138551552344184) (lf 112710479093899) (lf 112710479093899)) (node (lf 103366442524850) (lf 14362935382) (lf 103366442524850) (lf 103366442524850)) (node (lf 1794253) (lf 122607895248952) (lf 1794253) (lf 1794253)) (node (lf 3293443) (lf 1044932977064869938) (lf 3293443) (lf 3293443))) (node (node (lf 14429659287) (lf 927825091356852248) (lf 14429659287) (lf 14429659287)) (node (lf 138001260109995) (lf 1008906378532094006) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443580645) (lf 115461539430482) (lf 16443580645) (lf 16443580645)) (node (lf 3260741) (lf 1044938474891575356) (lf 3260741) (lf 3260741))) (node (node (lf 1564815) (lf 10469507100) (lf 1564815) (lf 1564815)) (node (lf 56630151012359) (lf 1008923977966157910) (lf 56630151012359) (lf 56630151012359)) (node (lf 8855513644349823500462) (lf 846767993437601812) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506545))) (node (node (node (lf 1171591) (lf 14362894422) (lf 1171591) (lf 1171591)) (node (lf 16174669969) (lf 1008923970718318632) (lf 16174669969) (lf 16174669969)) (node (lf 14698569875) (lf 1004403883113906214) (lf 14698569875) (lf 14698569875)) (node (lf 139105067245757) (lf 1044926379995103270) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5301723143) (lf 112159850037264) (lf 5301723143) (lf 5301723143)) (node (lf 135801968418983) (lf 138552290541646) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 891820484734795844) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 882806687940509752) (lf 3424537) (lf 3424537))) (node (node (lf 12416393367) (lf 138548666662936) (lf 12416393367) (lf 12416393367)) (node (lf 68723839311925) (lf 9298167921729048674362) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911015) (lf 1099005860212703327) (lf 16040911015) (lf 16040911015)) (node (lf 3260753) (lf 1098986069003436100) (lf 3260753) (lf 3260753))) (node (node (lf 10805780625) (lf 918836589034422300) (lf 10805780625) (lf 10805780625)) (node (lf 8486466154191170060422) (lf 1008919574282502222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846332147) (lf 846777889042399252) (lf 16846332147) (lf 16846332147)) (lf 3391869))) (node (node (node (lf 83572548485252) (lf 1135009371618508858) (lf 83572548485252) (lf 83572548485252)) (node (lf 102816619602099) (lf 113261777895476) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164807) (lf 1099000915765919782) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105583) (lf 846770193803214890) (lf 2105583) (lf 2105583))) (node (node (lf 1225023081257508876) (lf 810727102059282448) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 66524279136281) (lf 819750793988456494) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 107759388057668) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 101160975990840) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 1008916277895102488) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 123153356161088) (lf 516151) (lf 516151)) (node (lf 131957033566408) (lf 6789203536828359393292) (lf 131957033566408) (lf 131957033566408)) (node (lf 3359067) (lf 115455969394770) (lf 3359067) (lf 3359067))) (node (node (lf 25841275035655) (lf 8265105201110486532124) (lf 25841275035655) (lf 25841275035655)) (node (lf 113813212455051) (lf 105012755857420) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104664576181) (lf 1044938474622779412) (lf 139104664576181) (lf 139104664576181)) (lf 107212584583192)))) (node (node (node (node (lf 1106053) (lf 107212853674012) (lf 1106053) (lf 1106053)) (node (lf 7046897705) (lf 112162266054696) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465358) (lf 122606686879764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528305946681) (lf 6789203551122010554406) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11476885643) (lf 1008919579315667022) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 138550948364346) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765696389844702937114) (lf 122607492595762) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8657969249) (lf 846774591849726002) (lf 8657969249) (lf 8657969249))) (node (node (lf 10182728842672787832836) (lf 8855401004873196158992) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 32439015923739) (lf 1008916279774150708) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 1044957722653294666) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277117) (lf 909830484728037436) (lf 3277117) (lf 3277117))) (node (node (lf 1319067) (lf 9298167903037351002136) (lf 1319067) (lf 1319067)) (node (lf 178125514752004) (lf 1008926176720978010) (lf 178125514752004) (lf 178125514752004)) (node (lf 7584211023) (lf 945832893065330700) (lf 7584211023) (lf 7584211023)) (lf 3260777))) (node (node (node (lf 4630618117) (lf 12214362166) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 113263120072744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271053890756624) (lf 122609640030228) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16846315739) (lf 8560136018197622521894) (lf 16846315739) (lf 16846315739))) (node (node (lf 7526974222789667537028) (lf 6715299469142098378768) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134153036562613) (lf 1638520) (lf 134153036562613) (lf 134153036562613)) (node (lf 14698520733) (lf 882810542942093372) (lf 14698520733) (lf 14698520733)) (node (lf 3195149) (lf 7231970454783723536440) (lf 3195149) (lf 3195149))) (node (node (lf 14429642887) (lf 98966247473176) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 1008916279908368438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 1044957723190165586) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 891820484265033796) (lf 3211591) (lf 3211591))) (node (node (lf 2214830105) (lf 117658213859356) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106338197510) (lf 1008926176989413466) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380161132323209296) (lf 828755793682972692) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3309941))) (node (node (node (lf 11208351879) (lf 16107462768) (lf 11208351879) (lf 11208351879)) (node (lf 16107552912) (lf 100067235512366) (lf 16107552912) (lf 16107552912)) (node (lf 2007251) (lf 1004411579695415334) (lf 2007251) (lf 2007251)) (node (lf 17249050813) (lf 1098969576329019430) (lf 17249050813) (lf 17249050813))) (node (node (lf 11745239183) (lf 98965710602256) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925142) (lf 14362280022) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 1004413780731969604) (lf 778319) (lf 778319)) (node (lf 3359007) (lf 7453376419664914595896) (lf 3359007) (lf 3359007))) (node (node (lf 3959660571) (lf 819738699360550936) (lf 3959660571) (lf 3959660571)) (node (lf 103916399665309) (lf 131954818023488) (lf 103916399665309) (lf 103916399665309)) (node (lf 1908841) (lf 134155384815724) (lf 1908841) (lf 1908841)) (node (lf 3195219) (lf 111057922883658) (lf 3195219) (lf 3195219))) (node (node (lf 1368227) (lf 112160655540252) (lf 1368227) (lf 1368227)) (node (lf 15638012103) (lf 981902374564741206) (lf 15638012103) (lf 15638012103)) (node (lf 16577880243) (lf 101160438923284) (lf 16577880243) (lf 16577880243)) (lf 3539325))) (node (node (node (lf 109961364504710) (lf 138549404860480) (lf 109961364504710) (lf 109961364504710)) (node (lf 133602810945683) (lf 12080578612) (lf 133602810945683) (lf 133602810945683)) (node (lf 1108007568553951382) (lf 882798991828877354) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056431) (lf 882798990822244394) (lf 2056431) (lf 2056431))) (node (node (lf 1187981) (lf 109960826978320) (lf 1187981) (lf 1187981)) (node (lf 31339638497305) (lf 1135002771931004974) (lf 31339638497305) (lf 31339638497305)) (node (lf 942187) (lf 1099000917779185732) (lf 942187) (lf 942187)) (node (lf 3522857) (lf 945857082723811384) (lf 3522857) (lf 3522857))) (node (node (lf 10478020867438799962132) (lf 1008918476918358040) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564847) (lf 117661436018774) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 7231952416195958210572) (lf 7315742795) (lf 7315742795)) (node (lf 3539291) (lf 134148204101720) (lf 3539291) (lf 3539291))) (node (node (lf 56628540203047) (lf 11677319208) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416439435) (lf 860290892316508172) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980549813) (lf 107758045659156) (lf 16980549813) (lf 16980549813)) (lf 89620398735384)))) (node (node (node (node (lf 1597573) (lf 10939269160) (lf 1597573) (lf 1597573)) (node (lf 1342104577880973322) (lf 109963377033256) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1071978770998051014) (lf 105015708942356) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 113643749955258445950812216) (lf 6936804525309719674918) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1155085) (lf 1008926176385433690) (lf 1155085) (lf 1155085)) (node (lf 4094074901) (lf 14362001472) (lf 4094074901) (lf 4094074901)) (node (lf 14698569883) (lf 1004406083345154104) (lf 14698569883) (lf 14698569883)) (node (lf 17249050849) (lf 9002857882564526833714) (lf 17249050849) (lf 17249050849))) (node (node (lf 10182836931263069331460) (lf 85772107743256) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 94905178124558541550600218) (lf 1008918478797406260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 122609640030288) (lf 7047258181) (lf 7047258181)) (node (lf 3440961) (lf 103361341423676) (lf 3440961) (lf 3440961))) (node (node (lf 1826977) (lf 837755296490520604) (lf 1826977) (lf 1826977)) (node (lf 13758963909) (lf 1135030264822464608) (lf 13758963909) (lf 13758963909)) (node (lf 16175194343) (lf 1098955282677628940) (lf 16175194343) (lf 16175194343)) (lf 3195245))) (node (node (node (lf 1155205) (lf 1597504) (lf 1155205) (lf 1155205)) (node (lf 11142328850567594819598) (lf 13422755880) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 7248535572) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846119099) (lf 882796792335859750) (lf 16846119099) (lf 16846119099))) (node (node (lf 918820095555379332) (lf 684626316250775568) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 93696104730989123407757334) (lf 14631403610) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980385997) (lf 1004418178241675324) (lf 16980385997) (lf 16980385997)) (node (lf 3326221) (lf 846777890921480248) (lf 3326221) (lf 3326221))) (node (node (lf 31337759301653) (lf 13423018008) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548349) (lf 8855401025763917086774) (lf 1548349) (lf 1548349)) (node (lf 7449927719) (lf 127558314950744) (lf 7449927719) (lf 7449927719)) (node (lf 3162443) (lf 107758045757508) (lf 3162443) (lf 3162443))) (node (node (lf 2214797329) (lf 10469965852) (lf 2214797329) (lf 2214797329)) (node (lf 127007486189767) (lf 138552156323960) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990771) (lf 1098971775351734292) (lf 1990771) (lf 1990771)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 112163273687086) (lf 13356032135) (lf 13356032135)) (node (lf 32439284441139) (lf 13691633710) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 1004418176765280294) (lf 1761367) (lf 1761367)) (node (lf 1056863) (lf 6936804527508742930474) (lf 1056863) (lf 1056863))) (node (node (lf 11745222791) (lf 13422952464) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558581) (lf 131956428636256) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 945863686705791044) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 891813888537444408) (lf 3490079) (lf 3490079))) (node (node (lf 10537361547) (lf 819738703118647320) (lf 10537361547) (lf 10537361547)) (node (lf 138551150198964) (lf 117661435084864) (lf 138551150198964) (lf 138551150198964)) (node (lf 13282196222757368004648) (lf 76971182817292) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3342675) (lf 1044950569250865232) (lf 3342675) (lf 3342675))) (node (node (lf 6778429481) (lf 112163609083932) (lf 6778429481) (lf 6778429481)) (node (lf 50033081278475) (lf 1008926171352268890) (lf 50033081278475) (lf 50033081278475)) (node (lf 9224480056519836713138) (lf 101162317971476) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559))) (node (node (node (lf 1812045835) (lf 123158725419104) (lf 1812045835) (lf 1812045835)) (node (lf 6863008549520194945170) (lf 13423263798) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348761) (lf 105014769680426) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023615) (lf 1044928579018293290) (lf 2023615) (lf 2023615))) (node (node (lf 3422724115) (lf 981894679593959440) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023593) (lf 9297978767246163886132) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990885) (lf 1004418178912763974) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 101162318233656) (lf 3457327) (lf 3457327))) (node (node (lf 12684861595) (lf 8043708241229526974488) (lf 12684861595) (lf 12684861595)) (node (lf 11806492703664705601568) (lf 13691846776) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943787) (lf 828739303156154380) (lf 16040943787) (lf 16040943787)) (lf 3440993)) (node (node (lf 10847144907794660253702) (lf 524328) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8634004080183119200394) (lf 1004411577950584844) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147479) (lf 5906235412) (lf 8121147479) (lf 8121147479)) (lf 927848735823216664))))) (node (node (node (node (node (lf 90117) (lf 89620666974236) (lf 90117) (lf 90117)) (node (lf 1035927981531652258) (lf 14630469672) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13758980237) (lf 105012756414476) (lf 13758980237) (lf 13758980237)) (node (lf 16577781975) (lf 7248478228) (lf 16577781975) (lf 16577781975))) (node (node (lf 5033517067) (lf 119860459233370) (lf 5033517067) (lf 5033517067)) (node (lf 1482805) (lf 12214796342) (lf 1482805) (lf 1482805)) (node (lf 1549304248486510616) (lf 1004403883919212594) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8658067577) (lf 7305739413381651562546) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013756563) (lf 1008918476381487120) (lf 12013756563) (lf 12013756563)) (node (lf 101717107974297) (lf 927840484519837748) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892547) (lf 122608834936902) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 882808886426894396) (lf 3424567) (lf 3424567))) (node (node (lf 846764701413228684) (lf 963853891194765336) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 680003) (lf 1080977173689270350) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 846753701128798220) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162467))) (node (node (node (lf 1204363) (lf 13087211560) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 13422297128) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192783) (lf 107758515421204) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389615707) (lf 7748461264554416341030) (lf 8389615707) (lf 8389615707))) (node (node (lf 1206980094170578948) (lf 123158389522528) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134702591025331) (lf 16912449600) (lf 134702591025331) (lf 134702591025331)) (node (lf 1843419) (lf 101161445752888) (lf 1843419) (lf 1843419)) (node (lf 3219847) (lf 945853783786258482) (lf 3219847) (lf 3219847))) (node (node (lf 10268893331) (lf 819738698689347608) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393259) (lf 109963377115190) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564549) (lf 14966161488) (lf 7852564549) (lf 7852564549)) (node (lf 3178821) (lf 1044938474623008828) (lf 3178821) (lf 3178821))) (node (node (lf 1237135) (lf 98966515908636) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 1080977173957705806) (lf 1630279) (lf 1630279)) (node (lf 16040911055) (lf 9003056020057410568204) (lf 16040911055) (lf 16040911055)) (lf 3285391))) (node (node (node (lf 2617434119) (lf 13825761358) (lf 2617434119) (lf 2617434119)) (node (lf 16040452263) (lf 13691191336) (lf 16040452263) (lf 16040452263)) (node (lf 16309215443) (lf 860285396503117862) (lf 16309215443) (lf 16309215443)) (node (lf 14020102025499227619388) (lf 91266713518118) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3154239499) (lf 819734300642836496) (lf 3154239499) (lf 3154239499)) (node (lf 135802102669479) (lf 123159127523406) (lf 135802102669479) (lf 135802102669479)) (node (lf 2072733) (lf 105015977803836) (lf 2072733) (lf 2072733)) (node (lf 3293461) (lf 7453367412465659838520) (lf 3293461) (lf 3293461))) (node (node (lf 10330428900450345598996) (lf 123155503644696) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860085) (lf 1135009369000771642) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257863) (lf 134148203995224) (lf 15638257863) (lf 15638257863)) (node (lf 3178833) (lf 107759388000324) (lf 3178833) (lf 3178833))) (node (node (lf 6510092321) (lf 918833290499489820) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489772093634) (lf 9298122896727891165262) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255332403) (lf 1044932977064558612) (lf 8255332403) (lf 8255332403)) (lf 3187075))) (node (node (node (lf 13490069637) (lf 1008913531129298998) (lf 13490069637) (lf 13490069637)) (node (lf 11289668611578937106450) (lf 102266661453876) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 65426915254295) (lf 105014501408806) (lf 65426915254295) (lf 65426915254295)) (node (lf 115457138689183988937637950) (lf 8560118005998136262698) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1225023080250851340) (lf 131951059927056) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 66524816023607) (lf 16912449656) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471083827036192) (lf 122608700555332) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3260709) (lf 909828287046959160) (lf 3260709) (lf 3260709))) (node (node (lf 14698111115) (lf 83570937298968) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 963883575726948416) (lf 1564735) (lf 1564735)) (node (lf 1080992019110461640) (lf 747674509863337996) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211609) (lf 1099005860212703312) (lf 3211609) (lf 3211609))) (node (node (lf 160535408967684) (lf 1135019266753396764) (lf 160535408967684) (lf 160535408967684)) (node (lf 99740291233317385788735498) (lf 122608700391487) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724918087124272316468) (lf 103359462211604) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 1008913528579162128)))) (node (node (node (node (lf 548871) (lf 112163273539612) (lf 548871) (lf 548871)) (node (lf 3825541159) (lf 16912449576) (lf 3825541159) (lf 3825541159)) (node (lf 44535523139655) (lf 1098983321835044876) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528440295513) (lf 6789167522324991524902) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13624254603) (lf 13691805816) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299827) (lf 123157785346106) (lf 64325524299827) (lf 64325524299827)) (node (lf 50033349713947) (lf 1004411580500721714) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658034801) (lf 828760195219259442) (lf 8658034801) (lf 8658034801))) (node (node (lf 29139004465171) (lf 927820696129224720) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416614552) (lf 112163609280564) (lf 12416614552) (lf 12416614552)) (node (lf 1925283) (lf 1004418179181199434) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 891816086218522684) (lf 3359035) (lf 3359035))) (node (node (lf 778267) (lf 981868289704280088) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 1008923977697722454) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517284) (lf 882782498147827724) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178857))) (node (node (node (lf 7158066364012550996100) (lf 12080930868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944579064422562) (lf 8053588008) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1513271053890756686) (lf 6375997460) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980599027) (lf 7231970444888118886438) (lf 16980599027) (lf 16980599027))) (node (node (lf 86321394720901) (lf 5756068777307456864272) (lf 86321394720901) (lf 86321394720901)) (node (lf 1098981675520925874) (lf 14631370842) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 2072795) (lf 1044940129259290680) (lf 2072795) (lf 2072795)) (node (lf 3318163) (lf 1098976173398622258) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 1008889885857480728) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 100063611715638) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638241477) (lf 115455096979538) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 9003056046445689634876) (lf 3293509) (lf 3293509))) (node (node (lf 1826959) (lf 13423050780) (lf 1826959) (lf 1826959)) (node (lf 56630687883271) (lf 1080981572004216918) (lf 56630687883271) (lf 56630687883271)) (node (lf 1974385) (lf 91264834125844) (lf 1974385) (lf 1974385)) (lf 3178869))) (node (node (node (lf 1237127) (lf 14631067738) (lf 1237127) (lf 1237127)) (node (lf 1425552) (lf 1135024762163740712) (lf 1425552) (lf 1425552)) (node (lf 16309182611) (lf 860290894061338662) (lf 16309182611) (lf 16309182611)) (node (lf 16980598973) (lf 91266713583654) (lf 16980598973) (lf 16980598973))) (node (node (lf 5301985295) (lf 963849490866176016) (lf 5301985295) (lf 5301985295)) (node (lf 135801968320663) (lf 119861129461846) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 1004411581708681284) (lf 794719) (lf 794719)) (node (lf 3490073) (lf 8560172056890246201400) (lf 3490073) (lf 3490073))) (node (node (lf 12416458905) (lf 918833290231054360) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311901) (lf 13691846720) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781959) (lf 1099005867393450088) (lf 16577781959) (lf 16577781959)) (node (lf 3293521) (lf 1098987168515063878) (lf 3293521) (lf 3293521))) (node (node (lf 15100813465) (lf 8264979100320919928860) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 1080977168320561230) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662547) (lf 882806686598234132) (lf 16443662547) (lf 16443662547)) (lf 3416479))) (node (node (node (lf 900803498022584452) (lf 123156241842240) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 100617462112403) (lf 117659824472116) (lf 100617462112403) (lf 100617462112403)) (node (lf 118211661586583) (lf 828755794152849450) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105567) (lf 846770194340085802) (lf 2105567) (lf 2105567))) (node (node (lf 9731956877) (lf 900818891184701456) (lf 9731956877) (lf 9731956877)) (node (lf 35737953542185) (lf 918834391219093550) (lf 35737953542185) (lf 35737953542185)) (node (lf 942181) (lf 122608700719172) (lf 942181) (lf 942181)) (node (lf 3309863) (lf 1044936275599687736) (lf 3309863) (lf 3309863))) (node (node (lf 33537051025429) (lf 109961364307992) (lf 33537051025429) (lf 33537051025429)) (node (lf 516143) (lf 1135030259721961536) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 801717704855011340) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 1098993765584830546) (lf 3391835) (lf 3391835))) (node (node (lf 56628003282983) (lf 963856090218020892) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314784459) (lf 122604941901836) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443662517) (lf 103361341259796) (lf 16443662517) (lf 16443662517)) (lf 10939990040)))) (node (node (node (node (lf 1138821) (lf 1134996726765027356) (lf 1138821) (lf 1138821)) (node (lf 1333122668064743462) (lf 927840484519739432) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 100949364644900102929432590) (lf 122606955347988) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926621024345) (lf 6936777503711955402790) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 13624369291) (lf 113262784872526) (lf 13624369291) (lf 13624369291)) (node (lf 4094107701) (lf 1638464) (lf 4094107701) (lf 4094107701)) (node (lf 104576584825607806998102042) (lf 1044957721042681906) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8657969217) (lf 846774592386596914) (lf 8657969217) (lf 8657969217))) (node (node (lf 10182836931263069331474) (lf 981863891657768976) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 67623924949035) (lf 1080973873812209716) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876069) (lf 111057922941002) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 8560199080687033729084) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 1080947481506611224) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 119860190183514) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584210991) (lf 76971720179724) (lf 7584210991) (lf 7584210991)) (lf 3309929))) (node (node (node (lf 172037) (lf 12483584058) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 117661166649384) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 12818513940) (lf 1728595) (lf 1728595)) (node (lf 16846315707) (lf 846767996659007526) (lf 16846315707) (lf 16846315707))) (node (node (lf 918813498284261508) (lf 684626312492679184) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499191) (lf 16913072252) (lf 1499191) (lf 1499191)) (node (lf 1843405) (lf 1004410481660166204) (lf 1843405) (lf 1843405)) (node (lf 3244301) (lf 7305757431078695960632) (lf 3244301) (lf 3244301))) (node (node (lf 14429905047) (lf 100065759117336) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 109963377573942) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274567) (lf 122609640243282) (lf 7047274567) (lf 7047274567)) (node (lf 3227975) (lf 909834882237677636) (lf 3227975) (lf 3227975))) (node (node (lf 2214830097) (lf 119857237147676) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 1080987069562355808) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194345) (lf 846770192460890132) (lf 16175194345) (lf 16175194345)) (lf 3342709))) (node (node (node (lf 13355835527) (lf 1335416) (lf 13355835527) (lf 13355835527)) (node (lf 16107552912) (lf 102266258800686) (lf 16107552912) (lf 16107552912)) (node (lf 16443400389) (lf 1004413778718703654) (lf 16443400389) (lf 16443400389)) (node (lf 16980549821) (lf 6789203553321033809962) (lf 16980549821) (lf 16980549821))) (node (node (lf 13892722831) (lf 100065222246416) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651826838) (lf 138552827412566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 107757508788287) (lf 1843423) (lf 1843423)) (node (lf 3408159) (lf 891813886658396216) (lf 3408159) (lf 3408159))) (node (node (lf 6107144219) (lf 918834389742698520) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021045) (lf 13422755904) (lf 139100906021045) (lf 139100906021045)) (node (lf 66528037642281) (lf 828739301008375820) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227987) (lf 1098989367538155594) (lf 3227987) (lf 3227987))) (node (node (lf 1400995) (lf 927827290380304412) (lf 1400995) (lf 1400995)) (node (lf 15638012101) (lf 8855446079352376918102) (lf 15638012101) (lf 15638012101)) (node (lf 16846315731) (lf 945857082320945172) (lf 16846315731) (lf 16846315731)) (lf 3359103))) (node (node (node (lf 109961364504708) (lf 138546787147840) (lf 109961364504708) (lf 109961364504708)) (node (lf 102816619585683) (lf 138550545711156) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553853078) (lf 1004410480452206634) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056383) (lf 7453376411968333201450) (lf 2056383) (lf 2056383))) (node (node (lf 10805715085) (lf 112159850233872) (lf 10805715085) (lf 10805715085)) (node (lf 66524279119913) (lf 963880283097710638) (lf 66524279119913) (lf 66524279119913)) (node (lf 13060808272824844976194) (lf 1004413780866187334) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3162411) (lf 8560235107285029503032) (lf 3162411) (lf 3162411))) (node (node (lf 10478020867438799962124) (lf 1080976070956417048) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11806208975238779568160) (lf 119860459274330) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742763) (lf 7305739392490930634764) (lf 7315742763) (lf 7315742763)) (node (lf 3318163) (lf 1099005860212736104) (lf 3318163) (lf 3318163))) (node (node (lf 56628003266567) (lf 12080021544) (lf 56628003266567) (lf 56628003266567)) (node (lf 129207314768011) (lf 882810539720867852) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443547829) (lf 1098986069003108372) (lf 16443547829) (lf 16443547829)) (lf 107212584779800)))) (node (node (node (node (lf 1138823) (lf 13086752808) (lf 1138823) (lf 1138823)) (node (lf 1342130966965370923) (lf 112162400288808) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 999912930287337614) (lf 122607894986772) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 113643491687329514818043960) (lf 7231952430489609371686) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9887580933094851559428) (lf 1080983768276009050) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7852236853) (lf 14630469696) (lf 7852236853) (lf 7852236853)) (node (lf 16846119115) (lf 882810542673657912) (lf 16846119115) (lf 16846119115)) (node (lf 17248952545) (lf 882803388868755506) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237015) (lf 702645109048705048) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 7896134304032744914996) (lf 103916399648939) (lf 103916399648939)) (node (lf 860261) (lf 6376063056) (lf 860261) (lf 860261)) (node (lf 3473729) (lf 1098981670956695612) (lf 3473729) (lf 3473729))) (node (node (lf 1269911) (lf 85766202261532) (lf 1269911) (lf 1269911)) (node (lf 15369576645) (lf 131954818089072) (lf 15369576645) (lf 15369576645)) (node (lf 16175194319) (lf 1044912086343942156) (lf 16175194319) (lf 16175194319)) (lf 3244397))) (node (node (node (lf 1613957) (lf 1638563) (lf 1613957) (lf 1613957)) (node (lf 11745452199) (lf 113263388508200) (lf 11745452199) (lf 11745452199)) (node (lf 12470404365078690807826) (lf 14966161428) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9298289549712696230074) (lf 8560172046994641551398) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1171471) (lf 85771570872336) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 15034056800) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101173917) (lf 105015977639996) (lf 15101173917) (lf 15101173917)) (node (lf 3457297) (lf 8560136028093227171896) (lf 3457297) (lf 3457297))) (node (node (lf 48929945346069) (lf 13691453464) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738222026805) (lf 1008906380142968886) (lf 35738222026805) (lf 35738222026805)) (node (lf 7986798663) (lf 12818677848) (lf 7986798663) (lf 7986798663)) (node (lf 3195211) (lf 1044942872669454404) (lf 3195211) (lf 3195211))) (node (node (lf 4362346521) (lf 138548935098396) (lf 4362346521) (lf 4362346521)) (node (lf 113812943986823) (lf 8043744299713359953998) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852679251) (lf 828760191729549332) (lf 7852679251) (lf 7852679251)) (lf 3449251))) (node (node (node (lf 10268844167) (lf 112162266177588) (lf 10268844167) (lf 10268844167)) (node (lf 32439150206995) (lf 117659421818926) (lf 32439150206995) (lf 32439150206995)) (node (lf 48934106587207) (lf 105014501244966) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007735) (lf 7231952432688632627242) (lf 1007735) (lf 1007735))) (node (node (lf 13892706439) (lf 13691387920) (lf 13892706439) (lf 13892706439)) (node (lf 31339772813353) (lf 15033368672) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843297) (lf 945863680263340100) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 9002902921859335503928) (lf 3522847) (lf 3522847))) (node (node (lf 12550643867) (lf 112160387104792) (lf 12550643867) (lf 12550643867)) (node (lf 1135011022429913244) (lf 123158993305664) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 132506789404873) (lf 1098955282677137420) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359063) (lf 127550328864848) (lf 3359063) (lf 3359063))) (node (node (lf 160532187643908) (lf 927851484870721564) (lf 160532187643908) (lf 160532187643908)) (node (lf 12175328519692063694914) (lf 1080987063925211232) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2007157) (lf 1098979471933243412) (lf 2007157) (lf 2007157)) (lf 3539327))) (node (node (node (lf 2885787659) (lf 123158725681248) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273753084066) (lf 13691699254) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526426882073) (lf 122606955724842) (lf 66526426882073) (lf 66526426882073)) (node (lf 1958111) (lf 1098971775352045610) (lf 1958111) (lf 1958111))) (node (node (lf 5570207763) (lf 109960827437072) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023577) (lf 918836590645035060) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876163) (lf 122608834773062) (lf 1876163) (lf 1876163)) (node (lf 3506479) (lf 1098979471933505592) (lf 3506479) (lf 3506479))) (node (node (lf 103914654638221) (lf 8265069170114444247064) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664705568800) (lf 138552156946556) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846250187) (lf 8560117989505461846028) (lf 16846250187) (lf 16846250187)) (lf 3473761)) (node (node (lf 10847144912192706764806) (lf 1638440) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8634058123378647646346) (lf 76972189941772) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147447) (lf 127550328799252) (lf 8121147447) (lf 8121147447)) (lf 1008895936929988632))))) (node (node (node (node (node (lf 155653) (lf 10940022812) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 15033172008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758931085) (lf 122604942458892) (lf 13758931085) (lf 13758931085)) (node (lf 16577781943) (lf 134148203937812) (lf 16577781943) (lf 16577781943))) (node (node (lf 9597722763) (lf 123158994116704) (lf 9597722763) (lf 9597722763)) (node (lf 3825639475) (lf 12482773050) (lf 3825639475) (lf 3825639475)) (node (lf 1549304248956297240) (lf 1004406082942500914) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 8658067569) (lf 828760193340211250) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161240211) (lf 1080976070419546128) (lf 14161240211) (lf 14161240211)) (node (lf 101717040857240) (lf 1008905279020466228) (lf 101717040857240) (lf 101717040857240)) (node (lf 1892515) (lf 1098987168514957382) (lf 1892515) (lf 1892515)) (node (lf 3473719) (lf 882808886963765308) (lf 3473719) (lf 3473719))) (node (node (lf 270351) (lf 9298122867041077215256) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 113263120416846) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314408036) (lf 846753701665669132) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195235))) (node (node (node (lf 1335435) (lf 138549404860456) (lf 1335435) (lf 1335435)) (node (lf 129204361715851) (lf 13690732584) (lf 129204361715851) (lf 129204361715851)) (node (lf 53331750412305) (lf 122608700391444) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615675) (lf 828753596807315494) (lf 8389615675) (lf 8389615675))) (node (node (lf 1206980094371930116) (lf 1135030264486920288) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 134702859460787) (lf 1671368) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101288653) (lf 1004418177973239864) (lf 15101288653) (lf 15101288653)) (node (lf 3252619) (lf 1044932977064804402) (lf 3252619) (lf 3252619))) (node (node (lf 10268893319) (lf 83567179005976) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 112162400370742) (lf 138001394393243) (lf 138001394393243)) (node (lf 958565) (lf 134148203995216) (lf 958565) (lf 958565)) (node (lf 3195205) (lf 103361341489212) (lf 3195205) (lf 3195205))) (node (node (lf 1564823) (lf 100066027552796) (lf 1564823) (lf 1564823)) (node (lf 56630687948871) (lf 113263388852302) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911023) (lf 1098955282677858316) (lf 16040911023) (lf 16040911023)) (lf 3457393))) (node (node (node (lf 4764917767) (lf 13826023502) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971407) (lf 113257751363624) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 1004400584578973734) (lf 14430134419) (lf 14430134419)) (node (lf 14020102025499227553852) (lf 1098969576328790054) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5301723147) (lf 79169132494864) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669463) (lf 131955220676686) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980222109) (lf 1098983325056270396) (lf 16980222109) (lf 16980222109)) (node (lf 3326229) (lf 882806687403638840) (lf 3326229) (lf 3326229))) (node (node (lf 84628054252200188107210772) (lf 131951596797976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570860061) (lf 1008918479200059450) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 134155384815704) (lf 15638257831) (lf 15638257831)) (node (lf 3211601) (lf 1044942872938086468) (lf 3211601) (lf 3211601))) (node (node (lf 10805813401) (lf 9297969746852769595420) (lf 10805813401) (lf 10805813401)) (node (lf 7896134315035445444742) (lf 8265123242996786741326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7718199347) (lf 97863783038996) (lf 7718199347) (lf 7718199347)) (lf 3219847))) (node (node (node (lf 13490135173) (lf 107214598504502) (lf 13490135173) (lf 13490135173)) (node (lf 11289920813158069854226) (lf 12080119860) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 103366625961301253300994070) (lf 122606687453222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105595) (lf 828755797172748330) (lf 2105595) (lf 2105595))) (node (node (lf 10035389081661512728588) (lf 9664659472) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 31339772715033) (lf 9297969756748374245422) (lf 31339772715033) (lf 31339772715033)) (node (lf 140752589668512) (lf 1044957722250641476) (lf 140752589668512) (lf 140752589668512)) (node (lf 3309861) (lf 9002920936257845018680) (lf 3309861) (lf 3309861))) (node (node (lf 14698373275) (lf 112163609051160) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 113257751363648) (lf 532543) (lf 532543)) (node (lf 128108541542600) (lf 6789167508031340363788) (lf 128108541542600) (lf 128108541542600)) (node (lf 3277145) (lf 134148204101712) (lf 3277145) (lf 3277145))) (node (node (lf 1368103) (lf 7896134290838605381660) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 12818571352) (lf 120410416455883) (lf 120410416455883)) (node (lf 13724936101522781798452) (lf 945859281344233492) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 107212048367632)))) (node (node (node (node (lf 155659) (lf 1008913529384468508) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 98960341893160) (lf 7046766631) (lf 7046766631)) (node (lf 61028331806795) (lf 1098955282677751820) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528306077785) (lf 6936741474914936373286) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11476787339) (lf 138552156905596) (lf 11476787339) (lf 11476787339)) (node (lf 3557187605) (lf 131953878499386) (lf 3557187605) (lf 3557187605)) (node (lf 12765570287405265141786) (lf 1004418177570586674) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8658034785) (lf 9002839868166017318962) (lf 8658034785) (lf 8658034785))) (node (node (lf 29139004497941) (lf 8043744265628499492880) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 927851486481334324) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 111063492919370) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 8560181066288524214332) (lf 3391803) (lf 3391803))) (node (node (lf 188431) (lf 8855446045267516456984) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 1080981571735781462) (lf 1613893) (lf 1613893)) (node (lf 1639378441600868452) (lf 882782498684698636) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3211625))) (node (node (node (lf 1409392645) (lf 12080144436) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981793255562) (lf 138546787123240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513262256791076880) (lf 14965932052) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980599019) (lf 846767994779959334) (lf 16980599019) (lf 16980599019))) (node (node (lf 112710479126669) (lf 684626310882066448) (lf 112710479126669) (lf 112710479126669)) (node (lf 134152768102578) (lf 15034024032) (lf 134152768102578) (lf 134152768102578)) (node (lf 1794205) (lf 1044957721445335096) (lf 1794205) (lf 1794205)) (node (lf 3326211) (lf 9003056040948131495986) (lf 3326211) (lf 3326211))) (node (node (lf 14429642899) (lf 83570937102360) (lf 14429642899) (lf 14429642899)) (node (lf 138001260044443) (lf 1135007169977516086) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443547845) (lf 122609640079442) (lf 16443547845) (lf 16443547845)) (node (lf 3342661) (lf 1098981670956924988) (lf 3342661) (lf 3342661))) (node (node (lf 8191210140627507527822) (lf 13691486236) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504854511682) (lf 117661435363414) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129722695761) (lf 91265370996756) (lf 62129722695761) (lf 62129722695761)) (lf 3195253))) (node (node (node (lf 1368199) (lf 15033720928) (lf 1368199) (lf 1368199)) (node (lf 1966254) (lf 123153356161064) (lf 1966254) (lf 1966254)) (node (lf 8929206034056095482002) (lf 1004406082137194534) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249050869) (lf 1098969576328855590) (lf 17249050869) (lf 17249050869))) (node (node (lf 9731956875) (lf 1008885487810969616) (lf 9731956875) (lf 9731956875)) (node (lf 7010591510958326464662) (lf 123159664394326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 909834889686761540) (lf 778331) (lf 778331)) (node (lf 3490077) (lf 882806689282687032) (lf 3490077) (lf 3490077))) (node (node (lf 101165808427158) (lf 7896017195049270280216) (lf 101165808427158) (lf 101165808427158)) (node (lf 68723570810909) (lf 113263120072768) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781927) (lf 134153237332076) (lf 16577781927) (lf 16577781927)) (node (lf 3342673) (lf 111056580640842) (lf 3342673) (lf 3342673))) (node (node (lf 15100813457) (lf 9297996768450533867548) (lf 15100813457) (lf 15100813457)) (node (lf 128106595147973) (lf 1135020364117508174) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443662515) (lf 891813885987192852) (lf 16443662515) (lf 16443662515)) (lf 3441021))) (node (node (node (lf 109960827551876) (lf 10939727936) (lf 109960827551876) (lf 109960827551876)) (node (lf 133602945179827) (lf 123157382692916) (lf 133602945179827) (lf 133602945179827)) (node (lf 1108007568553951430) (lf 860288695306485802) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105535) (lf 8560136020396645777450) (lf 2105535) (lf 2105535))) (node (node (lf 1187983) (lf 819734301314039824) (lf 1187983) (lf 1187983)) (node (lf 35737953542169) (lf 8264961095818015064110) (lf 35737953542169) (lf 35737953542169)) (node (lf 876647) (lf 1098986074036666436) (lf 876647) (lf 876647)) (node (lf 3424553) (lf 101162318168120) (lf 3424553) (lf 3424553))) (node (node (lf 18143888187405) (lf 927853683625541656) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 138546787582016) (lf 1564859) (lf 1564859)) (node (lf 7449976939) (lf 9002812825677532119052) (lf 7449976939) (lf 7449976939)) (node (lf 3440987) (lf 127550597431384) (lf 3440987) (lf 3440987))) (node (node (lf 30239321546759) (lf 8265123215508996046876) (lf 30239321546759) (lf 30239321546759)) (node (lf 129206375243915) (lf 1004393985764278284) (lf 129206375243915) (lf 129206375243915)) (node (lf 16980549861) (lf 1098981670956531732) (lf 16980549861) (lf 16980549861)) (lf 13087473688)))) (node (node (node (node (lf 1204357) (lf 1335336) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1008905279020367912) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 105015306240020) (lf 131405532717255) (lf 131405532717255)) (node (lf 66527500640313) (lf 801731998506172454) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13624500363) (lf 1008923975214694486) (lf 13624500363) (lf 13624500363)) (node (lf 3825639445) (lf 1671232) (lf 3825639445) (lf 3825639445)) (node (lf 14698569931) (lf 1098983324385181746) (lf 14698569931) (lf 14698569931)) (node (lf 8657838145) (lf 8560136024794692288562) (lf 8657838145) (lf 8657838145))) (node (node (lf 10182836929063844724740) (lf 1008885489422041104) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94902964506261946789871642) (lf 1135017069340753972) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315726437) (lf 1099000918181838922) (lf 7315726437) (lf 7315726437)) (node (lf 3375425) (lf 103359999246396) (lf 3375425) (lf 3375425))) (node (node (lf 1319055) (lf 1134990677303558168) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 1080987069293920352) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449731119) (lf 1044912086343876620) (lf 7449731119) (lf 7449731119)) (lf 3342697))) (node (node (node (lf 4630683653) (lf 12482797626) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810471) (lf 123158724870184) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026216531) (lf 14965997588) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846250203) (lf 9002857875967457067046) (lf 16846250203) (lf 16846250203))) (node (node (lf 918820095555379338) (lf 918817896531165200) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339772796967) (lf 13826097230) (lf 31339772796967) (lf 31339772796967)) (node (lf 2072801) (lf 1004411581171810364) (lf 2072801) (lf 2072801)) (node (lf 3260685) (lf 7453331383668640809016) (lf 3260685) (lf 3260685))) (node (node (lf 7896026202252887867526) (lf 102264782405656) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150619963546) (lf 112162400829494) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274535) (lf 1099000918718709842) (lf 7047274535) (lf 7047274535)) (node (lf 3293511) (lf 909834882774548548) (lf 3293511) (lf 3293511))) (node (node (lf 4362346525) (lf 123155772080156) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 123158993502304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17248952553) (lf 909820588183601172) (lf 17248952553) (lf 17248952553)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 1597560) (lf 11208417415) (lf 11208417415)) (node (lf 1966224) (lf 11677466670) (lf 1966224) (lf 1966224)) (node (lf 2007237) (lf 122606687223846) (lf 2007237) (lf 2007237)) (node (lf 1153060609606975676) (lf 6936777505910978658346) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11745222795) (lf 102264245534736) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 123159932829786) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 107758515519556) (lf 1827035) (lf 1827035)) (node (lf 3440927) (lf 891813887195267128) (lf 3440927) (lf 3440927))) (node (node (lf 6107389979) (lf 7600878297068635340824) (lf 6107389979) (lf 6107389979)) (node (lf 139100905971869) (lf 138551887888448) (lf 139100905971869) (lf 139100905971869)) (node (lf 13282196226605860044900) (lf 846753699786293260) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277139) (lf 1098989367538319434) (lf 3277139) (lf 3277139))) (node (node (lf 1466531) (lf 1008892084880932892) (lf 1466531) (lf 1466531)) (node (lf 127556839325892) (lf 1080981566367072342) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846315699) (lf 101160975794196) (lf 16846315699) (lf 16846315699)) (lf 3383707))) (node (node (node (lf 1138699) (lf 13691846851) (lf 1138699) (lf 1138699)) (node (lf 133602945163411) (lf 102266795671606) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798001593970114710) (lf 1004411579963850794) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023663) (lf 909820589123387434) (lf 2023663) (lf 2023663))) (node (node (lf 1319057) (lf 79172890787856) (lf 1319057) (lf 1319057)) (node (lf 66524279119897) (lf 1008916279371497518) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892581) (lf 108858027147334) (lf 1892581) (lf 1892581)) (node (lf 3244331) (lf 945857084065988664) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186381) (lf 112160387563544) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806492703664705601592) (lf 123158994157664) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7181262891) (lf 7453313345080875483148) (lf 7181262891) (lf 7181262891)) (lf 3375457)) (node (node (lf 56628540137479) (lf 12214255656) (lf 56628540137479) (lf 56628540137479)) (node (lf 8634058124478226456770) (lf 882782499154460684) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135041812513980596) (lf 1098987168514752532) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 112161126023192)))) (node (node (node (node (lf 1204359) (lf 13423108136) (lf 1204359) (lf 1204359)) (node (lf 1342130966160039946) (lf 100063611633704) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1071978770998050958) (lf 105015977410580) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 113643749955258445145505848) (lf 7305739406784581795878) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9887580933094851559428) (lf 119859854639194) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325524299797) (lf 15033172032) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855819) (lf 1004410481391730744) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304157569248) (lf 9002893911361545863218) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 3691192343) (lf 7895909108658213191704) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648923) (lf 8265069185507607035956) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852630117) (lf 14965997648) (lf 7852630117) (lf 7852630117)) (node (lf 3506497) (lf 945859281747066940) (lf 3506497) (lf 3506497))) (node (node (lf 1269903) (lf 963856087935942684) (lf 1269903) (lf 1269903)) (node (lf 15369609413) (lf 963883583645859918) (lf 15369609413) (lf 15369609413)) (node (lf 16175194287) (lf 76973062422540) (lf 16175194287) (lf 16175194287)) (lf 3260781))) (node (node (node (lf 13221601413) (lf 1638595) (lf 13221601413) (lf 13221601413)) (node (lf 11745452175) (lf 117661435084840) (lf 11745452175) (lf 11745452175)) (node (lf 12470512451469747699730) (lf 134153237331988) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2072701) (lf 945847186716491814) (lf 2072701) (lf 2072701))) (node (node (lf 1140973575) (lf 900805697044971536) (lf 1140973575) (lf 1140973575)) (node (lf 101717107957911) (lf 16107798640) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980385949) (lf 122608163684412) (lf 16980385949) (lf 16980385949)) (node (lf 3490065) (lf 846777892263657528) (lf 3490065) (lf 3490065))) (node (node (lf 31338296188949) (lf 113259898847256) (lf 31338296188949) (lf 31338296188949)) (node (lf 35738222026781) (lf 112162668806202) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 7248535640) (lf 6912794663) (lf 6912794663)) (node (lf 3244363) (lf 107759387934788) (lf 3244363) (lf 3244363))) (node (node (lf 6509830169) (lf 6862999529118679597084) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 8265105228598277226574) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852679219) (lf 846774590507466772) (lf 7852679219) (lf 7852679219)) (lf 3473785))) (node (node (node (lf 13490069639) (lf 1135006070465912884) (lf 13490069639) (lf 13490069639)) (node (lf 63225878454323) (lf 123156980039726) (lf 63225878454323) (lf 63225878454323)) (node (lf 65426915254355) (lf 122606687289382) (lf 65426915254355) (lf 65426915254355)) (node (lf 974959) (lf 7453313361573549899818) (lf 974959) (lf 974959))) (node (node (lf 13892968591) (lf 113259361976336) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136309) (lf 138553498501216) (lf 66524279136309) (lf 66524279136309)) (node (lf 70925010280529) (lf 1004418178778546244) (lf 70925010280529) (lf 70925010280529)) (node (lf 3178789) (lf 909828285167910968) (lf 3178789) (lf 3178789))) (node (node (lf 12550627475) (lf 927825091357048856) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198940) (lf 131955086458944) (lf 138551150198940) (lf 138551150198940)) (node (lf 132506789388489) (lf 6789149493632830849036) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424599) (lf 7248478288) (lf 3424599) (lf 3424599))) (node (node (lf 160535408967720) (lf 1008916278163537948) (lf 160535408967720) (lf 160535408967720)) (node (lf 12175256455500754599946) (lf 122606687084582) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727597867123) (lf 882808885621522452) (lf 68727597867123) (lf 68727597867123)) (lf 1335363))) (node (node (node (lf 5033271307) (lf 13423370360) (lf 5033271307) (lf 5033271307)) (node (lf 8929043885775664726162) (lf 117659958689846) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769369) (lf 1044957720505810986) (lf 66526963769369) (lf 66526963769369)) (node (lf 1958079) (lf 1098971775352274986) (lf 1958079) (lf 1958079))) (node (node (lf 5570453523) (lf 1135017066924834832) (lf 5570453523) (lf 5570453523)) (node (lf 66524279021593) (lf 9297996781644673400884) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876131) (lf 1044943972181205062) (lf 1876131) (lf 1876131)) (node (lf 3162419) (lf 1044936275868319800) (lf 3162419) (lf 3162419))) (node (node (lf 10805813389) (lf 927825094175735832) (lf 10805813389) (lf 10805813389)) (node (lf 565315) (lf 963883583377424462) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 828739304498331660) (lf 16846250155) (lf 16846250155)) (lf 3490145)) (node (node (lf 100617059360903) (lf 1671208) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 122604942393356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986667575) (lf 7248412692) (lf 7986667575) (lf 7986667575)) (lf 1008913529116033048))))) (node (node (node (node (node (lf 90119) (lf 837759151358033948) (lf 90119) (lf 90119)) (node (lf 1035927981061849222) (lf 16107044904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713499443340) (lf 1044957718492545036) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577650871) (lf 1099005860212703252) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403029131) (lf 131955086876784) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 13423296570) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 882810542271004722) (lf 1794139) (lf 1794139)) (node (lf 8658067553) (lf 828760193877082162) (lf 8658067553) (lf 8658067553))) (node (node (lf 14161436819) (lf 112159850692624) (lf 14161436819) (lf 14161436819)) (node (lf 12416630964) (lf 1080962874132135988) (lf 12416630964) (lf 12416630964)) (node (lf 1990891) (lf 1099000917913403462) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 8560172059089269456956) (lf 3506487) (lf 3506487))) (node (node (lf 221207) (lf 8265123213309972791320) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 1135020369217814606) (lf 1630403) (lf 1630403)) (node (lf 1639371844329750628) (lf 8560136003903971360780) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3309923))) (node (node (node (lf 1597579) (lf 11678277678) (lf 1597579) (lf 1597579)) (node (lf 129205167022219) (lf 113254932676648) (lf 129205167022219) (lf 129205167022219)) (node (lf 62127843434513) (lf 122608834625556) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255332443) (lf 8560118003799113007142) (lf 8255332443) (lf 8255332443))) (node (node (lf 86321394720907) (lf 1135039058432458864) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702859493557) (lf 13826064462) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101288605) (lf 105015709204536) (lf 15101288605) (lf 15101288605)) (node (lf 3285391) (lf 1098976173398556722) (lf 3285391) (lf 3285391))) (node (node (lf 12282175639) (lf 112160386908184) (lf 12282175639) (lf 12282175639)) (node (lf 102816351084699) (lf 927841584031465526) (lf 102816351084699) (lf 102816351084699)) (node (lf 827461) (lf 134155384815696) (lf 827461) (lf 827461)) (node (lf 3227973) (lf 1098981670956761148) (lf 3227973) (lf 3227973))) (node (node (lf 1826967) (lf 102265050841116) (lf 1826967) (lf 1826967)) (node (lf 47834057990151) (lf 981902380201885782) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040714415) (lf 828753594659684372) (lf 16040714415) (lf 16040714415)) (lf 3482023))) (node (node (node (lf 4765048839) (lf 14362632278) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 981902372551442472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309248211) (lf 860288695038050342) (lf 16309248211) (lf 16309248211)) (node (lf 16980599029) (lf 945847187119161382) (lf 16980599029) (lf 16980599029))) (node (node (lf 3154239495) (lf 109960826781712) (lf 3154239495) (lf 3154239495)) (node (lf 100617327796375) (lf 13825409102) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266031079580) (lf 1099000917242314812) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 3375385) (lf 7748515317645549535288) (lf 3375385) (lf 3375385))) (node (node (lf 10330573028833030774806) (lf 10201530392) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 35738221977629) (lf 1135019268766662714) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911047) (lf 127558314983528) (lf 16040911047) (lf 16040911047)) (node (lf 3244369) (lf 9003056050843736145988) (lf 3244369) (lf 3244369))) (node (node (lf 10805813393) (lf 837755296893321244) (lf 10805813393) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 981897976518230094) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577896691) (lf 1098976173398310932) (lf 16577896691) (lf 16577896691)) (lf 3375485))) (node (node (node (lf 13490135185) (lf 102265520652346) (lf 13490135185) (lf 13490135185)) (node (lf 11289920815357093109778) (lf 13423247412) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 103367511432038939215052822) (lf 1098983323579875366) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105591) (lf 9002839863767970807850) (lf 2105591) (lf 2105591))) (node (node (lf 1225023081257508878) (lf 138548129792016) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 66524279136297) (lf 6863008546213539004462) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 107764958199876) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 945857082321141816) (lf 3326245) (lf 3326245))) (node (node (lf 8043618171440365453450) (lf 963880281621315608) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 1135020364117164096) (lf 516155) (lf 516155)) (node (lf 131957033582792) (lf 6936741460621285212172) (lf 131957033582792) (lf 131957033582792)) (node (lf 3293529) (lf 1044950569250914386) (lf 3293529) (lf 3293529))) (node (node (lf 30239724216359) (lf 927827293198991388) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509478091) (lf 127558314950719) (lf 129206509478091) (lf 129206509478091)) (node (lf 16980549875) (lf 103359999082516) (lf 16980549875) (lf 16980549875)) (lf 878287699444989976)))) (node (node (node (node (lf 9518817189505810874372) (lf 1080953531236483100) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 57728185999399) (lf 109963242799144) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028331806791) (lf 105014500835348) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528306077753) (lf 765703201487142950) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624270987) (lf 1008919577168183374) (lf 13624270987) (lf 13624270987)) (node (lf 7852171315) (lf 12483231802) (lf 7852171315) (lf 7852171315)) (node (lf 12765696389844703002650) (lf 105015306551346) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8658034753) (lf 7231970451485188653106) (lf 8658034753) (lf 8658034753))) (node (node (lf 83417800140907063963435012) (lf 8265105194513416765456) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064487979) (lf 963880283500363828) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990819) (lf 122609103208522) (lf 1990819) (lf 1990819)) (node (lf 3522875) (lf 891816087560699964) (lf 3522875) (lf 3522875))) (node (node (lf 86441664369572614215221262) (lf 1008889887468552216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 178127595151426) (lf 117661166927958) (lf 178127595151426) (lf 178127595151426)) (node (lf 1957999) (lf 891789697402585100) (lf 1957999) (lf 1957999)) (lf 3228009))) (node (node (node (lf 106501) (lf 12215148598) (lf 106501) (lf 106501)) (node (lf 1053944578863022218) (lf 13691846696) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271052884099088) (lf 115455096930324) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980598971) (lf 846767995316830246) (lf 16980598971) (lf 16980598971))) (node (node (lf 702640716170477700) (lf 83572547584016) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134153036538034) (lf 16107765872) (lf 134153036538034) (lf 134153036538034)) (node (lf 16980336845) (lf 1099000916973879352) (lf 16980336845) (lf 16980336845)) (node (lf 3178765) (lf 1098976173398786098) (lf 3178765) (lf 3178765))) (node (node (lf 12282159239) (lf 95667712540696) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 963880283634581558) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 134155989721284) (lf 1044950569250971730) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162439) (lf 891820483728162884) (lf 3162439) (lf 3162439))) (node (node (lf 1318945) (lf 113260167282716) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 1135024767532761174) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13577380161132323242088) (lf 1098969576328445972) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277173))) (node (node (node (lf 1630343) (lf 15033983072) (lf 1630343) (lf 1630343)) (node (lf 16107552912) (lf 98967723868206) (lf 16107552912) (lf 16107552912)) (node (lf 1728709) (lf 1004410480183771174) (lf 1728709) (lf 1728709)) (node (lf 141304224719037) (lf 1044926380263669798) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9731956871) (lf 79172890591248) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 131955757547606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 909834883244310596) (lf 778327) (lf 778327)) (node (lf 3522845) (lf 9002893914660080746552) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 8264952076524132401176) (lf 1269787) (lf 1269787)) (node (lf 11658630518499585720348) (lf 123158724870208) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15503777959) (lf 134148204101727) (lf 15503777959) (lf 15503777959)) (node (lf 3162451) (lf 1098989367538090058) (lf 3162451) (lf 3162451))) (node (node (lf 1008894837687255184) (lf 109961632284700) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13490512069) (lf 8265123247394833252438) (lf 13490512069) (lf 13490512069)) (node (lf 16577880275) (lf 909828284765110292) (lf 16577880275) (lf 16577880275)) (lf 3506557))) (node (node (node (lf 109961364422788) (lf 13087211584) (lf 109961364422788) (lf 109961364422788)) (node (lf 133603213615283) (lf 131953475846196) (lf 133603213615283) (lf 133603213615283)) (node (lf 999917328870719638) (lf 882810541734133802) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056439) (lf 7453367404769078444074) (lf 2056439) (lf 2056439))) (node (node (lf 10805715085) (lf 819734305072136208) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023605) (lf 9297978763947629002798) (lf 66524816023605) (lf 66524816023605)) (node (lf 942183) (lf 1098986069003329604) (lf 942183) (lf 942183)) (node (lf 3457321) (lf 1098979471933440056) (lf 3457321) (lf 3457321))) (node (node (lf 33537050976269) (lf 963882480644571160) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 113263389507662) (lf 1564855) (lf 1564855)) (node (lf 8255283307) (lf 6936804511016068513804) (lf 8255283307) (lf 8255283307)) (node (lf 3490139) (lf 1099005860212703320) (lf 3490139) (lf 3490139))) (node (node (lf 30239724199943) (lf 9298167905236374257692) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314800843) (lf 860288693293219852) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104664461493) (lf 107757508788244) (lf 139104664461493) (lf 139104664461493)) (lf 878301993096364056)))) (node (node (node (node (lf 1335429) (lf 548904) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 100059853537320) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813078204559) (lf 122607492284436) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955258445950943288) (lf 9002812839971183280166) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7453250302387237781643) (lf 1008926174237950042) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852204085) (lf 13825065024) (lf 7852204085) (lf 7852204085)) (node (lf 16846119123) (lf 1099000916571226162) (lf 16846119123) (lf 16846119123)) (node (lf 17249050865) (lf 846774593728774194) (lf 17249050865) (lf 17249050865))) (node (node (lf 10182836931262867980292) (lf 1080943083460100112) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550665754) (lf 963882482523619380) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 115455096930384) (lf 7852597349) (lf 7852597349)) (node (lf 3408193) (lf 1044938474622943292) (lf 3408193) (lf 3408193))) (node (node (lf 1564833) (lf 10469310492) (lf 1564833) (lf 1564833)) (node (lf 1459221259480481796) (lf 123158725066848) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194347) (lf 76973062357004) (lf 16175194347) (lf 16175194347)) (lf 3178861))) (node (node (node (lf 565253) (lf 1335360) (lf 565253) (lf 565253)) (node (lf 11142328850567594852366) (lf 131954818023464) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618214931) (lf 127558314950676) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846250171) (lf 882796791798988838) (lf 16846250171) (lf 16846250171))) (node (node (lf 918820095354028164) (lf 8264825971336519286800) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407855638) (lf 14362968150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843357) (lf 103360469008444) (lf 1843357) (lf 1843357)) (node (lf 3293453) (lf 846777890384609336) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 10201071640) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 927841586850152502) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449927751) (lf 127550328922200) (lf 7449927751) (lf 7449927751)) (node (lf 3342663) (lf 945863679390908484) (lf 3342663) (lf 3342663))) (node (node (lf 6509830173) (lf 131951865233436) (lf 6509830173) (lf 6509830173)) (node (lf 118211393167559) (lf 131955086524528) (lf 118211393167559) (lf 118211393167559)) (node (lf 140753663541480) (lf 93463857414164) (lf 140753663541480) (lf 140753663541480)) (lf 3375481))) (node (node (node (lf 13355901063) (lf 16912769148) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 13423198254) (lf 1466419) (lf 1466419)) (node (lf 16376283332) (lf 945860936248999974) (lf 16376283332) (lf 16376283332)) (node (lf 1056887) (lf 9002812842170206535722) (lf 1056887) (lf 1056887))) (node (node (lf 13892706443) (lf 9664200720) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 131956025983066) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 122608700489796) (lf 1827031) (lf 1827031)) (node (lf 3473695) (lf 8560181064089500958776) (lf 3473695) (lf 3473695))) (node (node (lf 10537361555) (lf 8264961083723387158552) (lf 10537361555) (lf 10537361555)) (node (lf 103916332548252) (lf 113263388508224) (lf 103916332548252) (lf 103916332548252)) (node (lf 13282160193960349040680) (lf 882782497342128140) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293523) (lf 115454627168336) (lf 3293523) (lf 3293523))) (node (node (lf 3557105669) (lf 1134992876326354972) (lf 3557105669) (lf 3557105669)) (node (lf 1663051) (lf 9298239994716249522262) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 1044936275599491092) (lf 16309182643) (lf 16309182643)) (lf 3408255))) (node (node (node (lf 1006739467) (lf 117661167542358) (lf 1006739467) (lf 1006739467)) (node (lf 133603213598867) (lf 12214337590) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769431) (lf 93464864358442) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023647) (lf 8560199070791429079082) (lf 2023647) (lf 2023647))) (node (node (lf 1204243) (lf 112163608985616) (lf 1204243) (lf 1204243)) (node (lf 35737953443865) (lf 900819993112264756) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925349) (lf 122608834707526) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 1044936275599753272) (lf 3359023) (lf 3359023))) (node (node (lf 10537361549) (lf 7896134288639582126104) (lf 10537361549) (lf 10537361549)) (node (lf 96718788228421268288241696) (lf 131955087179888) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943819) (lf 828739302619283468) (lf 16040943819) (lf 16040943819)) (lf 3408225)) (node (node (lf 10847144912193109426215) (lf 12482723880) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 8043708269824413548682) (lf 1004410478438940684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023543) (lf 1098989367538040852) (lf 2023543) (lf 2023543)) (lf 112163273506840)))) (node (node (node (node (lf 1335431) (lf 119857706909736) (lf 1335431) (lf 1335431)) (node (lf 1342130966965346314) (lf 102258876825640) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1071978770998018190) (lf 122608163454996) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 113643749955257345633878072) (lf 7453313359374526644262) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1206973497100812292) (lf 1135026963804553306) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7852171285) (lf 16107044928) (lf 7852171285) (lf 7852171285)) (node (lf 120410684874907) (lf 1004411580903374904) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 9002902918560800620594) (lf 3162371) (lf 3162371))) (node (node (lf 5838675991) (lf 8264843990133075312664) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393267) (lf 8265105214304626065460) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693637) (lf 127558314950736) (lf 7315693637) (lf 7315693637)) (node (lf 3522881) (lf 8560235109484052758588) (lf 3522881) (lf 3522881))) (node (node (lf 1564827) (lf 1134992876326158364) (lf 1564827) (lf 1564827)) (node (lf 13758931077) (lf 981897982155374670) (lf 13758931077) (lf 13758931077)) (node (lf 16040943823) (lf 1098955282677694476) (lf 16040943823) (lf 16040943823)) (lf 3309933))) (node (node (node (lf 1105927) (lf 1671331) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 123158993305640) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668770955282) (lf 134148203995156) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926889558125) (lf 91265371340838) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3154255887) (lf 9664004112) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669491) (lf 1671288) (lf 135802102669491) (lf 135802102669491)) (node (lf 2072781) (lf 1044940129527726140) (lf 2072781) (lf 2072781)) (node (lf 3178773) (lf 9002857885863061717048) (lf 3178773) (lf 3178773))) (node (node (lf 48930482233365) (lf 117657945423896) (lf 48930482233365) (lf 48930482233365)) (node (lf 68723839311931) (lf 927843783054721082) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040927463) (lf 14966161496) (lf 16040927463) (lf 16040927463)) (node (lf 3457359) (lf 1098986069003206724) (lf 3457359) (lf 3457359))) (node (node (lf 4362346513) (lf 810733699129049116) (lf 4362346513) (lf 4362346513)) (node (lf 118210990497927) (lf 8855401038958056620110) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986896979) (lf 97861903990804) (lf 7986896979) (lf 7986896979)) (lf 3506553))) (node (node (node (lf 13490135175) (lf 112163273752630) (lf 13490135175) (lf 13490135175)) (node (lf 32439284424723) (lf 11677925422) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106587159) (lf 1044926379995160614) (lf 48934106587159) (lf 48934106587159)) (node (lf 974943) (lf 828755795293700138) (lf 974943) (lf 974943))) (node (node (lf 7600842263877932630150) (lf 119856431841296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558569) (lf 16107110512) (lf 35737953558569) (lf 35737953558569)) (node (lf 12987084341976450662432) (lf 107764958036036) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3195173) (lf 909828285704781880) (lf 3195173) (lf 3195173))) (node (node (lf 14698111123) (lf 963853888912883736) (lf 14698111123) (lf 14698111123)) (node (lf 1135011022429913244) (lf 13691191360) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1080992019110461640) (lf 6936723446222775697420) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490135) (lf 134148203937872) (lf 3490135) (lf 3490135))) (node (node (lf 160535408869380) (lf 1135017067730141212) (lf 160535408869380) (lf 160535408869380)) (node (lf 12175328513094792527882) (lf 105014501302310) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727329415221) (lf 891816085010481172) (lf 68727329415221) (lf 68727329415221)) (lf 10939924496))) (node (node (node (lf 2885804043) (lf 113263389466702) (lf 2885804043) (lf 2885804043)) (node (lf 8929061900174174208146) (lf 123157516910646) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549304248956297302) (lf 1098983323848310826) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9445859000902036996286) (lf 6936804531906789441586) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013723795) (lf 927853683088670736) (lf 12013723795) (lf 12013723795)) (node (lf 94300641436780481776877608) (lf 109963242897460) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1925351) (lf 1044957722384859206) (lf 1925351) (lf 1925351)) (node (lf 3309875) (lf 9003056044246666379320) (lf 3309875) (lf 3309875))) (node (node (lf 12684894365) (lf 8265105198911463276568) (lf 12684894365) (lf 12684894365)) (node (lf 581699) (lf 981897981886939214) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 9002839847275296391180) (lf 15772246187) (lf 15772246187)) (lf 3514795)) (node (node (lf 127005875364007) (lf 13825065000) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980293) (lf 945860934504169484) (lf 13758980293) (lf 13758980293)) (node (lf 16577880279) (lf 134148203872276) (lf 16577880279) (lf 16577880279)) (lf 1080971123154092056))))))
set_option maxRecDepth 524288 in
private def p29325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ac28840b5816a004c05c420583a208127f8c08b07f13e060e88f809fdf14a42b04189831203927f6c1530921107626c80dd08393fae04583fa9fcf132c0e18fd309c23f5638e877d8efe1df27e9c1c306f53f463148155062d3f2e1b686371f93165c33f4fbf8bae041c13e4fbd852203e408b4ef185ee0b94592479b8a3607823aac53d008e0eca355c0910a0a140c27f823102ba00aa005c00b1dee14ac2948ec91df600dc3558fc88dd30a6c0f146ab80163bdc37286ab0e5614ac3aa46a18d421ba40fc46f381c2093a363c62f0cfd1a9e0c080b6887f3f64370428b8eb61f54363400b9f963bec27e84fb09f213d4653828b0036008c03a800b09de13c42dd85bd1de23a1c7ea8ec91df21a9c76f8095011639846bc802f1f921b7435086e90de6087c21f830d1c4a0a0410682b303f6011c76a83cf079211ac23482d28d4f0a2c7ea8ec91df20e6c35346a58e4e16b4352879b0b0d3e2e39787228017002c77c438f86fa0e3a005c28b1f961544289852f00160e042b886a7079e3ba476a85ad0a66161c42dc4f30f2e1f0c3c146a78ae23e2a005cfcb05163bec76f808b1af200bc0058e25087e1bcc35086dd1f9110fe1458edf012a39842b98075003613f427a821d04660812005c28b011635e401780951cc215cc2a88fcb0a5e01d4011801b1df6144c27e84fb09f213d429a820d03be1b7435086e90de61e0c10f84f3061a002c1bf81fb1daa0acc1e783c705020fa4743828f055a216a145cfcb1df6144c27e84fb09ee0a2c7ea8ec900763be40158dd500663f9c7de8e250a6a3f4436e86e30d421a9c3c1843f070215c42794fbd9f963bec14584fd09f63f4c7ea8ec9007600ac7f38dd500663be428984f709ea3ef47df82051cc208cc2b981e30dba1b8c35086a70de60874041843f9dbe0ffc21f4fe78b7616f477881071d0d3ef66ea80331f963bec7e9851303c21b84352879b1faa3b2477c8fe71baa00cc7e58efb05163f4c28981e10dba1a843c186f30dc61a9c27e84fb1faa3b2401d802b1df213d46548fbd1cc215cc7f58edf0702020c279821d0a6608cc76a8209079e0f242228fb29fd713ec27b843f887e0fea7dec28b09fa13d47de4fe9805e078a7f3c3ff1dd23b7c7f2c5ad1fc715c42c34fe1807203c40594fd5806e3f2c77d8513072e1cac35586e5006e3f221cbc37d072d3f3e2b985869f8707140a6428b9f8600bc6bc8ef905163f5475c428b9f9e39847e1804f1daa14cc0268e25007e00742b980031f963bec28984fd09f2083414d81dd0dba1a8437486f30dfa07ec10f828b05660c341408e869f9f01347128fcb1df6144c106829b1f9e07727efc3931fbb162c7edc7271fb31ed43cd4fc39f8601347e88e249faf16ac1274fd5809601240088ca719523f52077c17b01de02ba7eac0f1015e05ec0ba81ac9fa70a7c6ea4fd18a2608340ef4fc3803a00fc0278ed51f863b2477c86dd0d421e0c37986e9009a3894299837f00223f2c77d851309fa13e410681fb05663f3c730857309e616f47438281061a087c03d80831af23b7c078840101653f0e37286ab0e560dfc7e14fcf89ee13f40278ed50a66013471286dd0d421ba401f820d03f208cc1164fcd8c8217927e5cfcb1f9a14b476480371df2144c27e84fb09ea329c65481e303be0a0c1068e25009a3efc10382051cc209046ea828d05323a1c75c82c71fa200ac08181ad01ea3f3a7e8c57306fa144c27e84f9002a00e413f8d79061a01ec7e34fc19f821bca7e7c4fd09f600ac0348273029a07141ab4fbf89fa13d41068fbe9f9b14b4764803706fa144c1c98ef900ea006c2968ec9006e144c27e84f50e461cac35086ab0de61b940ef820d1c4a081411d82331f2a39827e5c6e50d561cac29687559d9200dc1be8fc2887f1d5421f4fc99f6a37527e3c21f0de61a8439183969f8b181c09982d09f87144c1cb47398e723f063e187229f7f38947dec23b04093e2e77c852b1dee144c27a807507023ba42d68fbd0b0e3e2c1ef4fbd804e006c204840b078e3b527ddc523006a0e5a7dcc5d50c7209fa7dbc0fb022d3ed6292829f03c53ece303813308e1121e0db818f09be1b443ea8774887f121c24a8ef1070616ec07d843e9f63078c7d7c1171f5b1b8c360c7a30d811b4e0c7876b0f961b4a7d5c7390f861aba7d4c03d07411efe08f85f9028e1874365877f0f7d3e9e1b4811d0bf60ae430e87010faa1eda039c089015d01c6039801100e13e9626984e49f430e247d0458d8a8a0b0402a82068b13163427485889f4715c42c54fa18afe02541fc4f9f89da155a7cec089047608b220ec5a708393e6e2de82649f33136420e47358ee61cd27c4cf890de53e3e3e187388e5f1a84397428b800a0a2c7c74f978f861bca7cac57304393e4e09481ac9f231a9c3aa478d8a660ec2351c6a30f193e3e18785bd04cd1cc635187309f1b162c7c5c7391f131f0c3cb4f878f861ba237ac7b50de93e163bd86bb8f4e1aea098c12d026200aa7c1c12f025600aa092c125024600aa7c0c059040d3dfe26a83e508390de61b283789efb3df417782d905d628727becf7d16560b6c5154f7d85ba0bcc50b4f7b92ea2ed423c8bac9ef33dec7bc8297050a3a627bdc2931ef53de67bc8f7b85360a247464f799cfe0a3c75f4f779d7616b475e439186fa0e427bac1c306ed) (ReplayFast.packedGroup 6 0x3e140734fed83963e927f3c12702993f7e024804b03593f2635486d89f7b063c3c34fb58b36107a7d3c039015e3e7600d80689eeb166c2db4a17876e11ca411c0c101cd1fce34384de8fd3041c2eb827e8fb70754819427586de09d2243c4cb090d1f661be8fde8faf0dbc81547d583a240da3dfc47b0f7d1f4e1748fa68f970d947f347c989aa40f23e2c371142d18b63168fc88f871fa441142e58fe60b923ddc36520151ed62668fec8f1b0dfc3c647a780663ed2077c03901dd1dfe01a8fbc8ee7074c7ce437b86ca0dea11bc36b046d0f8e1c083e289c3132c27043ad86fe0eb21d9c37f07650ae61b482b884730dac11c43df87020f7a3b7c3651ee90dde1b2837686eb0d941ba437386ca0dca390c035072110f61c1843c875f0dfc1d743b186fe0ec21dac37f076910e61c1843888770e0c21d448d899a1232248c4cd0921104626884108dab1c8436a471f8e421c7a387c7210e1d1bc639086f0831f1dfc0c746cd8efe1b323a0c77f0e811c4e3bf876e8d7b1dfc35e46cb8efe1b2a007c713001d1b9e38986e68d731c4c35c46a98ee61aa23b3c7730ecd1d2e3b9874a8d6f1dcc35b47578ee61d5a3d2c7a70f491cfe3d3873e8df31e9c37c46ef8f4e1bba3aec7bb0eb91ebe3e587c88ed71f2c3b5470d8f961c323c2c7d50f091ab63ea86ac8ed31f543b4475b8faa1d6a385c7d50e151c063ea87008f471e8c3d747658f461d92388c7a30e211c263d187088e8f1ed43a3473d8f6a1cf2359c7b50d651d8e3e287628e8b1f143a247838f861e0a34fc7c30d3d1d3e3e1874e8cc71f6c33147898fae198a3c3c7d90cc51e163e9866289e71e1427947838f0613ca36dc78909e51b663c384f2831f1b640c746d78dae063a36ac6db031d1b4636a818e8d5b1b440c7400f8d5a003a354c6a9001d1a7e34f800e8dd31474374431586ce0c5218bc367062d0c661b3831889271334249448f899a123a232c4cf08c9119e26784668827134420943dd87020f721f0c38107c10f6e1c083da89bf132c26f504983a64122821c1c3208540ee1b6903a89cb134c272503183a240c280bc4d7202d258e0e98962a05b0db48164ff58a9e3fd2804c1c120113f4e34a8fd2a02b15d480a4ff387123fca7fcc5d71ff13fae1c48fea9f770df47dd505f8a423fa27dcc1d51f713f461b38fd09fe30e247f8475586fe1d527d4c3851f51091e1b8824688431364210422983a608a2116c1d3045908ae0e9822a87430e141d043fd87120ff21fbc38907ed0fd61c483f48837136420d441989b2106220fc4d9083d0b3e1b782ce85a70dbc16942d586de0b5219bc36d066d0cc61b68330865f0db4197420783a2081a101c1d1040508260e88208845f074c117427983aa09e213ec1d504f911361c5844c8403074410043c9870e0f2223ac4d708e911ce26b847288e3135c23842cd86de0b32168c36f05a10a060ea828084f7075413d427f83aa09fa118c1d304610f2e1c383ca878f0e1c1e343c3870e0f0a1e2c38707890fe61c483f887f70e241fd446d89ae11b2237c4d708dd3dfe2cd8f7e894313542505045870e4112813c1d3204d3ece26b8fb29f7f07547df4fc586de3f122c6c1d10b19417629485f4a0b7051482cc7790d931eec3645057806a0e5a806d00d072d415607d8394a0a714a42b090518a0217d2376c7bb0dd91d7e3bf875e8e071eec381504f84763962826c15b0305412e01a85e3072e1cac3d85049847a023411650478d861ec2822c0590a9e0f2a06cc0d901aa00aa821c4cb0d2a137a820c129145540fe0da833d02a205c281ec163019a06b2367c7210d9d28760e18a1ca07718bc1984a1784460cc2271c4cb09c525462a28564924b16642cb851092470dbc09382cc90371de43dcc7bb0f711fce3f9881b124a0b8c491481b85f60ba450b47f385fa0b9c17c89508fd31fcc3f482fb10351fce17e82f90fe52cae2a28560925b14442b080b91f910e561be8035022a40341ca42e585ca24b2547c38b070a115a4acc959137128ae26b8603077a11ca437c1cb0299208e411886f05ee200250ec4cb0d2a137c7ea837892c70e242bf851092b32a8419e8a8e86670db419942e585ca0bdc1708a1c85cb28ac1728b2a925b256449682df12c540e600c802100d140de8179030a06b00740345033850200ac1108161066940c60268206a05f15342a4867ea05b18bc1994fc98d2e3f22815c2d3024e04bc037502983a21514101433586da0cd2813c57f012a08ba812c6830bc2190a811c07b0ae6026c80cd019203940862d285a10a21407e22d8482a03b01ec10f44e58d36139280dc47b08f22e5a80ccf970d5d405e0948470872700c41c950158106087a7e3c51f0ae60df403d80311f8d1cae3b9872aa02703ec019829f1f6a40467d681148d871dcc361500f8b6a16cc33f500d8e5a1b1638986c48c7713fc280863a9f03153c7c0500b8d120dda804c4cb0d2210a4270500786fa0e4e28f8392a00b14842b9807b1fd20874801cf970db940062de80f9022a099437e86be9fff0e1c26c84d707951bf63e186fc9ffb14942908f489ff73fec79e85231ec93fee28e851f1e7d3fe6083844c856f0da415b4fd386ca3f4a7fbc38700a603741e54ff585763e0213ac02b1f0609d41684ff381160fda47fc429084623fa37bc7150c571f5437b40b98c5a)) (q (ReplayFast.packedGroup 6 0x45828b6c07b00fa31bc8af8ccc8db31cd436c516b8e5e1c8c1cb516986e2092a8b3c5070be9459601b9163a1a20782104c27b04f2140400e8208a27f0db41b78ced227e321a8b0c07b013d457e1b6837122bb15fc04a82308ebf1d7c3c35159a172155a631c5730f0525be7bd8ba921fa25ba061cc630185455e2ba83dea2ab25d48a5d14b16693dee22c8f7b08ee11ec4b8514b85c20ba45af514988fa2f3a814c517052240a2896c51b21761e6a5ecc47917b122c645882e3116540a62de8af08f1b1b74397878c9fd71d5c37246a98d521b92633c54f00b20822631c36f06e240a2607c01b0161030e0618c0e98b71b7437286e11f1e1adc7ec83df013e109c2c34c578506310e2938c42989701f437286b70145311e28d8c43806e2f7e86881e296db14cc1d64b43892a3faa506c04f0791030e8ab8b430dba1bf437187a3141a0a0c01986e50d86045c08a8c6301862db463340c3818606d45068283229217942f1834b0d120bec6258377188e1c641508703188644341324b6d8066455c506828316861b943618115022e1b7437e80c318b6050462382a70546312c621833d04ce17142288c56968700cc6318a0d0506078a596d01103c52bc630685e290e705a48a5470786e244b2061cc63181e00cc506828303c61b948aa8c6722b2030a063c3551351030e3618a0d050600cc8ab8117022a06c45ef836d06c60dbc1b885f116da21cc5a18b2d15e244340a8811d0e0e063c06380c30d5145668aa8c67141a0a0c607803303c61b94361915706da045408b91591896456e1a28a84a2b328341538c470282316a8aaca0d0506303c01981e30dc61e8c37286c322ae0dbc8a4915514ed45262de91491885455e07d80f918ae454c6215155941a0a0c2f18033022a45541748c46a2ab00cc506828306de045409b8308a2a70db41b79151820e175c140514f87a6453601d83a0a29718f41ae514986da0dbc2dc85bb0502041c62b514783b645164df809ea28703c4125513986da0dc489c5141822a411c2f1513f8b9a09ea89ec33d15f944ee03d80a2a03b0c3c4e2c573203926fe35986e0937b26fc4de833f138944e60448228a26f00cc08a8fad03c144d601b8390a257171407e843ca253050408a4a0da256310c8948a0ca267078c898c5e3225f1e8c371512ba25628361b78a0d14c1318e2908c62a25b16dc1264a0da25a0dbc5388307188e0b8c1738a0ca25b44a4621912b851a303a894c36d06de09ec2e68c0f053e319a893c36f06e244960268200a2470d243dd512186ce18943c247018e021c52853c037071e429c0ef50bd8baa42f288fcdd1053e3bba138c2710212172c156511d8bce17b4810511b89be206c30f502b83361282208c0cb0821033e343902a819b0334067802a82af05640ab911980c2016c0155117a0ea0dea88ac1510c4a0c5a889c60505a944462fe81210571443e7c1802b04d60b425cdcb9b08462e124b3c47d08ee11b44b3510d85d204742fd82b8a217442c77e86111ee5442e30686151e0144264b49107a0362e2a832c55320c944160998474a15706f48555103837a051a880d101171e11f44b3510188ee11e44b550ff8bf2186287ec47d1ef5040608281010359265622484c6930b265423b8984a1f7110423650f98d1a06f423e90aaa1bb056c1a8818297970db40ad81ac922f23d42128b6492272f1c2128912922b08b42cf90dc9217242c5ed8917084a2f2a485c90b0852109c5e4490b922a108c48550978b4e037420f470d8e1a1c5a839c1c320e523ee31490968ad32e5c47d84251709159e2b384f50ad106260d986bd0d9a062287bc0c10366109485890f59f0a0392863d0c701c943ce01c80ae8da3110423841438da21b240a150f18afa08ba877c12b05991cfe39f877aa1db04cc23950eb825211ca815c4df2056190a0c6c18d01cd43a60af81aca1cf04a450b50e580620e5c04f90e38d721cb2834d069072d43863518724a14342841bd50bf86da42fa86fcfdf00d143762bf8f98a1b7073427250d98866115a22fc71302a6188c0c7845f091d435e1db83d4a1ab1dac3bb50d386f205cc366871ca1a3429c1cb50cf82ae060a866c15702b200aa865c11d028d43260d682c7048d431e35d86d6a18b028c861c58b0d721e82860c5ff0cfd10462ca8410a17f18cc19990bd8ba219fa11bc595046d42ee2ac90b98d461b7a85bc637066942d634f86dd03c5421e1a59086a16719d412350b18d0e1382857c77b0d7602fc073431982a2189418c4f9389ae3e4a322c3790c8a42b63d78716a0e3070c83850ab89c642a682c8146a14f1b9c39650a59f0a138a851c37721431b2c0a3509f9f060b4a84ec6390941426e22084a0a133049c16847d18c66057413b83368d9f1b3c3e8509782aa124284ac399080d424e09382d2a1231514847c04d040906260c48172a11b16742db508b8a8a0812844c11f028d421e3448378a10b153c1e4508382a642063118490a0ff148483ed05f087e162a83dc3b7083e19d42395079836a1a4c1bc5077839a3e9283ac6bd0e3941ce34a8378a0e31a541bc906f9faa1382836c5290ac941ae3d285b0816f022c05b50698d3e1c8a833c7a909c51b2e365871ca0cb16442d847a98efa1ea2831c595047141862a29030a07b3e4439450378c46123a819c5ab04a940ae3d78776a017) (ReplayFast.packedGroup 6 0x116c67f87c789ae13643e351c981f20a4408a47c7809e0f3c1e243ab8f8e34c48e383ab186d471e26b84d509b20fdc1fa80232317141c22643ab9a8e0eac1ff8ce48757471c603802d09ae13541c487c71a623fe464980f909b20df41d583fd004611342e58d4b07260a448c5872c8757147c1be898918fa15cc8e38c07005a01ec26b84d507121f1c6988ff9192603e448784ff0a0e113400e83931f8e3ffc391872d19fe1a7c36283ab022a09743c151c789ae13541c487c71a623fe464980f909b23fcc6a3840119ca147c828c035072e1cb4362828d02291f1e48784d509b21f1c603808b07fa13fc5cdc4d709b234e47c691c88f8f1f1c61b498b861a0d7a4c4c4d509b2261604a857f07f925ee141863d06b525e62e6827e8f8f351c3e3802d01f60e0c4878d3908b633fc08891cf0d820f3c394839319c91f1e064890f034e135c0cc84d902de33043e38d4b0ca634e40a6845b054e33fc7c687cd89ea41423e3c1690866243c3e38d3908b633fc8e783cf19ca0a7c8ec47c78bb6134c26a863d098e0ffc22b478597362e5a064c0c91a710f0e00d80ae8193032448784d709b21e141c28455089e10141ff8399186e352c4c58d31180e351c68887cd070610dc22d802d00fa15c428e8cff07860f14298803f1f911e164878ce50f0a352c4c585230f8e11dc400838f0e521e8c3e685e308ae135c26a8ff919260a4461b47cd89ae135421a85bd1a623fe464947c799ca1e146a58523130a18f426984d709aa1ff48e58283186e115c1ca8ff9238d1e166728985121e2f9c26984d70992135426c85db08a230dc698803501f6116c22e8cff208a31848ee87210e461cb439487271f0e1b1435c87651fb204541a6897912f6261c24286230d0640943e687c70f721e1430b85950a720bcc16e81f692f3339401a80c909ae135426c89791a22100c68f8f8d1a8e301c27f851f07fa025463e857322c210a42c3497989b2135c672837d121e19ec33584d51a3e16dc7c68d470a62147c2b88783086a25e42118988a3bb00d408886c10e521c824c2c9850193347c33d866b09a616dc064897123b7108c4b940c989b225b2062c0c501921a7a4c2c4bf09a6264426b89851a71474626991d09317134c26a8987121e262c69c51d989ae135401a85231f761cb439486c50f4604542f280f701f616e42268d30a3af0a9c1ac51d586360d628e9c4d709aa47028e8cf7b1a71473e26b84d509b20f0c1e284ff00360ff28e6c31b06ad262e23b898aa08f03e42de85250066045482385e4a39726444a785e1131d472622d8cfe846f032c11b51c781f2324a484c4d709b22422835c1b70b6213825c6c48112ff1d8c392490fa0d6243a480c4d71202135c26c8911084a2e72488c4d309ae2ea238dc71b06f516c63d485b0921f24444bf49099212134c26b84d9121d244668f84d309ae1364488890f977a2f4c2138b8b00ce243a488cd1f09ae1364484c911084610a45be80671211244626b84d9177e10945c68067122125fe26984d709b225dc4bf906b1302108c68f506b8cf619ac2db471ba0d61c6a856d0ad0c85441e26984d708fa441a8e2c3d500dd470e23d8b1ea3830e2c7fc51bf856609928dec29f03c12fb65fc904517d946ee02783c4a373019c12a51b78c72059419a46458d12188c32251b58a3e302a2e1c5c30c4a099a842c059210946ce1a9902c8d8f1a5c36350e1a1c2155a3abc6c30eae045423d843ca363011c0fc51af8a8a46428d6c23b0409316e03e857118b546ae2a183c6822f045c36086b4a353141c11751a78cea16da8d2c85b232d468e306847e9f630a640b78fb0a34318342aa519f89fe08128cec57f07f5466e28a9175217342e40ef519980fa027a8cbc5ad0b0d465603e857107bd464e14e8d4d02de1ec43618fb6a3230aec103518f8a6615628c6c2bb04f9462e3628114a023404482f51798bde1952882c60722093e3602783ca983301f42b88f8d07bd1b6e8bc8be918860a0c36d4c158a4e00dc0f146db8a4e00dc1cb872d0dce1b6c60c8c148db70a3436d518986de0c1a869c6fd0db932060da90d290e71b9437186c30f46045c43985e49833149c01b836f03c60a0c142830718311b6e293803706de0e5c39686e703c60a541838c8083e3030c1b6837103e207bc36d869f0ad601d4118518794c6299419e89a2a30b0cfc53251838e3e1f025a1c403168546063e0871f06f545fe347837aa2fb0d2c548517b82d20d5a03fc07f0082003a8bbc5f106b9458e1e883c897d32fa4293852119cd2fa65f491689fb7006c0594c7f802a008c0584c0b872e3f6c2c34bff872e40f421e4be997d22ffc8bc80c3006e082c14a916297ff45e463f8bff17d303c45f44bff806e454c0788bff17de45ec605829f22ee1e9a8bdc36d06de1734151827aa2ef16ec07d86dd0dca1b8c3a786c30f4610f47db81150bc617940d886830f7d3f3614f913e9a9b16ec7e64c7fa2f231fc5f48037018614d410683970e4a1a8c8bb855698ff45e463f803701860834868879a98ff45e401b80c30a6a08341b6836f06e20a0c14f827904f6008c2dc85070b9a08c463f81df06fa1b743c185731a9945e65f98371228545de2d5837101e20942383c1dd087f10fc2c340c38cfa19b40618706a2eb14cc2d68556a2e718542ac51718a66155a8b7c79f0d6e))) (q (q (ReplayFast.packedGroup 6 0x46441598c8b01fa099437f86c317d634c601981149a23311c4b585330a6a139c277853105460a9c5cd803301f6344408a86bf0dfa1f1c6288c8b1a3f46fc8184d11806604dc3e3803b18a232d40268fb100d203c45f64c47988e27b24b5c55117d614d42998c490f7e18540d384d70332135426c8141029a20044b580fb01f233e47fc8cff99164114622496b834e06640a685330a6a1efc62481410c2a134c26b898312d6139c1ca89ed07323dea67cc4d709b231648228cf8993f0aec1834c4989ae136464f904518912fb626b84d917d93306044822c995b03c4034494f89a6135c4a6c94d2386253a4a6c47708fa25325f5cbeb1875304e15d827a97d710d45f584d509b2304c5ec8c289827330405e851b185a304c5cd8c41195a0e0427986a30b5a15543068c349983304c6604ce589aa136404583fc982715c42b98c131851330605e8cc108aa3092660c51b006e30b4352c6a5072d32b626b84d50b7616f461891c1182d2e0e2058b8298c714546314c93856a07da564c42515912c862dd85e2886b30ec64980bd0a3615cc5cd8b21186230b405e867b0cd616dc21a4b2199262c8405e838909ae13547fc91c7182e32b41ff8c24995b2e6c017851b06fa0e5c2b987230e5a3e5c3c186e7138a097482f44358706135c26a85ad234a2b3c21a8ad699272c84609c989182531f62058bd0986f04ec1cb4c0788161e5c7c7919497cf146c0ef4bdf8a320e5a4bbc40b08b625da5ebc1c30d2a0dec7ea9042975f438c1cb4b21817a30a45908baf184a146401883970e463e3c616840b232a30ea5d7c0bd08aa310461a860d089e0c6422d8c309643309c5d780bd185200c428c8397164218f461d87271fb214642b885830b5a30b25cec407098d2c866148b9d187630a405e80310a320e5c3918f8f00fa0f7c39686b9071a026433d866b09a613542db8c2d080e16b42638b2117652ebe3e38c24973b15c461d4b9b89ae136429a85331822411461344378f8e33ca1d3c437074e1a7a590c169084a027258fc4250182070485280e693db135c26c85350a66313c8228cca9223013415d823b04011efe26b84d918ba411467d4663809a01ba206c4d709b231a48228d068633135c5c783991759032628d8fe8817b30dc05e8d4b19ca149c2068c07006203240868bde817b352c6728527186e02f46a58ce5081a301c01883190192134c26a84511a6234e407d83970e461d3c21d847913da13045d840bd863234e40648c37028232b42068c07017a05bc66082a70ca605a41b040bd9a9633942068c07006202f41c8872d0d7201f405145c3826e04fe00a9034817b0c6405e84511a6104ee39686b9014502f62068c071a22262463e807b1a963394018837d01922f9c2648c371a7204fc09d80fb1a8e401c391872d0d3e1ae403d80311f8e028c04f81550c521ed405e86d2891744ec8719006881b34e42e184c10cc6244426c84d51fe634442618d4b19ca0c6461b803508a234c40648be709ae132482d8ba7175e2e74391848b0819198e26c84d50b8613047f98d1101920c6461b8d4b19ca00d42288d3106fa134c23c845b19fe351c0278fff0a3e15c4298839717621c8c21a87828b87032409b84d30cc612fc7bd85c28cc70c640648c37028232b46a58ce520b61c8c3a786630546351c28f84511a620df433d866b09a6135426384031a22347c2db85710f7e11e45cd85310f0610d44f6810d16411efe26a84d3098e352c672905b0e461d3c18c8c3708a234c407d803501922f9c26b843b0f7e324c5eb89e9021a2c7a649c4d709b227940868b1a97af03ec3a7843b09ae1324206842317ad198e18c8c3708a234c407d8c930cc60c642288d31192617140d081a7021230dc01c8d4b19ca00d41be845b19fe351c1c3804f0a3e3ffc1cb85050a621c8c0158783011215cc63e505b9a9633941c7851f1a8d352e22a831897b3100c7f94bd1808e14f41d846638b8a10f2206c6230d0e11e40de874f070603ec09d843d018a16fc36a87810cc61034858490f88fa2f0218cc31919ca032409b84d31a72243c8e883992035243e18c8ce51a72243c68880c907fe170e09b84d309ae170a487c7c719fe03242278d3108b6243c2058d1e921f135c26c8b9d17820e64883481b8e7a465218cc319006a30da18cc38d21b20c623dfc48b02aa34444c4840318fa351c7e38c068edb06f4387c68d09be206c30e45c3a1fa2ea218cc7bf1a96148c1cb87290f461c8c37e872d01922f9c26b84c909aa34c41c58ff9192630dc2de86c50a460df4148877f01f217942f181b102a6170c1338265091e0d1408e876d0ee21c0c38786d5221a01fc18c47bf8192134c26b84d51a721efc5ec8bd08f7f134c26b84d508f645221e2c11f037a11e4343905b09bd0eae17e87be8193032469891c9186d032661b91cb001a000c8ec872d0d8a04440b483ab1a22020c63e807d180e032448784d709b234e422d803919fe013c1e2806700e5472e8ec87231f1e351c1d58d110ae20f8461b91c9239e34c28e4d1cb19ca00d48ec872d0d8a135c26a838b1ff2114464991c91a95473e8e78d1ea3bb013c7ff51d99a8e472c672851f071d473e6a391cb19ca147c4878435239e1c8c1c751cf9a8e472c672851f075634442b883811f1e0f7c2058cff009e3ffc2988782a397113c698890f1a72) (ReplayFast.packedGroup 6 0xf420080b69a3f28ec2128a3e9a2301ec7ca4cff892a0fea67cc3e901ae106a679c60721d9339629f85410cfd2dfe2a291ac8e7f14ac8a742b78bf60ada209c4e10e7e104a47ccb9111f210945bf4ca58cea19c42ec8924990b15dc1fe4c698a8e0f1a632c0530359317614c82891b8107e629a81f898b33164146829f1d4d31666ff828f1b7d315662a8ead053e370a62ac28f051a381a629c0c3041a082c6554c518342067c624d0bd04fd2fb626c80d3035922ae0da81bf037622aa4b3c47712cd167e2cf851097c319c47cc47cb8d2a1f2a5eec089045d2e260e487c9223225ae26a90e892d30b8c170898e92cf1a3487f44358f021c7c7e9430588162e8a022c4550aa201145f540c588b644aa022c4350a320c1418c83a30aa200d41cb872d0d8a1b9c4b5896907aa01148e985cd018a03dc07d8bed02161e6c1088ca50576184e151827c818b474c28c8035072e1c9435187290eca0c6418283a30dfe0e5414180c5203e12142aa8d1909b2182e2118aa6818b474c0d384d3033219dc4b34045860a0e8c2a8896907aa25ac21a8519006a0e5c39487650e5a1b1439180c5072a0314182828d0089031607b8bdd188d01165f0874f0e5e0dfc37f84d7099213542288c8d08b6407c1d683b309022e2421e860b018a0114313861292d325ac21a851912d23114648496992d60c6421a851923a634b407d839505060a5464f8ca892cf327c0a6896712d1311e07d80f91919311607c905097db0464088828301ee03e45ee8c8d0b9a09f414a82bb19492f7626b84d50b9611324b5c319060a0e8c26b84d50aa204dc4b585cb089a005402691c492d710d428c8035072e1c94351831912d634b407d8bdd026e1bfc2aa855705fa32a42df89ed180a3ec465e4bdd92d634742d68d3e92d70c141d184d30aa225ac1ea901a92d70c141d184d309ae15444b583d5171525ae26b855108fa2e3c1d183d4886b311c26b84d512d633742e5844d002a0c6402683050746154421a8bed17ba2fdc07883d500d92f7601980f717b92fb618c804d060a0e8c2a88137238925ae6238ce3060a0e8c26b855108b603ec28d8033086a25ac7d88cb317da050464e82a707aa2c3a5f6c0fb00662f768088cea92d70c640268bf712d634e418283a30aa20f52578c5cd0be91ede0198faf03c11d6e3ad87b694df0a540f045bf807216fa4f6c2a706151efe1468299190916fe0268cac86330c6462e435f86360d7a18cc3190b7e29bc62745bf8aa22fac01b851906320c145ee837f0dfe134c26b84c909b20e5c391872d0e521c94397874f0d8a1e8c3b286a315e21efc62c845b087a10ec5be8b8b076616fc31380c5008a27b4309c111203e184c0a981b7031e1ab43c38775081e13823dfc4d709aa0e2c7fc84510f7d2bc626b84d501f603e462c91c1188927b618c86ff09a6135c26c91070aaa27b45be8b8b084631524f6c4d320350c6618283a30aa20c641ea400180020e5a3dfcc45205231a218cc30508aa1efc22789ed063129be18284d708aa1efc5c7844f13db116c62c496b807200ec5fb47bf98d2183462e443585060a7c14a828d086a31a46578c9f192d10d61468295050611546278c9d193e3222206c7350dc90c163df8cf70f7e103437f855115e210d465a851b060a0a0c1538beb189200cc108915903c10c163df8c5115e219ec33585510b6e311c26984d914de2b64562828d052a10944f68c49155e238c15d8067060910d66298bed12d614042a8851b0869314e3df896b09fe3394679851b1a063f943d086e7188e00cc14c81e295e31efc2d68d02886b10d45788c4d80663ec2578c4d709aa03dc07d844d19f11efe206845109b2135c82286ff0f8e313c3df855117d6146401a83970e4a1a8c62a87271fb21d14391874f19f203ec57880e118ca16b48cb8555086213c423b843c95e315445f584d909ae41143e38c4f0a3200d41cb8c550e4e3f64626898915e1313633d81ab048e092a578cc531fca31923d9c299189910364b58503081a1ecc26b84d50b7616f467c8ff913d91ece2a88beb081a0a7c28b87bf15e21ecc37385510f4e2faa4b5d1dd18a215444b58cff17d525ae2a88beb12d627b48e98cf91a22312401982110a36078437286c30f7e31d607d912892d74774628804d034e19dc12b896b05a2081a4b5d1dd18a240c48478c470a360a3468f823318a2013411d8c7512d62fb46a3c0391a7303c4036496b806625aa68fcc4700660a3428d823318a2347c5f6823b18ea25ae03d81e30dba3e5c37e821d09e225aa68fc03900660a341598c51009a15440788069026e0f54800845508191bfe2a8853123ba1bfc5f54d11a3ba347a37fc5350a661bfc2988c5119ff0a3414a89ed1a2231225cdc44d08ad27b626b84d919fd1bfe29985350dfe1efa4b5c2b30576322c07c82648dff1bfc4b585330a6a14c45cd8c4713da115c3e38d1f98a234460269190988f15445f54b9b89ae13542a8838b1ff22fac4f6c5330a6a1bfc206860d09ce13bc2f187ab0dfa14c45cd89ed0f8e3144645903101f246fa5cdc60d09ce13bc82546ff8a6614d427384ef0a62135c26a86ff19f20e2c7fc84530b962e6c4f6844d006a03dc00e83971ffe1c8c6288c8b0dfa347a37fcd110dfe04dc4a7c94f14e11bfe623896b0a6614d427785310aa21f1c6289031009a)) (q (ReplayFast.packedGroup 6 0xab2861c57300f6430c04f4a878bde14ba4f1c9e3055927be5438a9290fb27bc43e45b18d2216c2543c9ab067a2a1a946c15119014a2e1748b269eef3ddc75b491b957e11f449d487d923621f2944c33d1511186e347861b06f549de3349076a4a317e48e44a8d951a26da4b4c66924a1255e4b4927705f6255a943c51b137d494e338867524a5429e29390a6a50b108c5b7528385c60bec4a9528186a609bc9214fd583861a542718fd520e549fe93f89b4951b0cf4546527f867a2a2a921d03b248640b293ec47d12c92d26556847d127127be48d81bb036a247a4e5c9ef067e0d2c4e549ef96920cf44f7527b820e115a93cc62302a6123a4f1c9e305011b4636884c6a4ef25a459d5257a4ae2eda916c1cb0cd23e9230fc61f245949d60cd81a3012e04925a6c4251699186e8c1861aa387460c8e15273808e07ea5a0c68308fa137a2f4c5e9055d275e1a0834313ad1c163478b408df31be43825271807202c2937c2991bfd48be775860d1ddd485e7748f5f0c1e3d6a73fcdc9051a39fa8f9c1c309c5446e2ed911aa3df47bc7d243b5808e0ed2458d1f311620bec17488eca3e723d445c82e111dd303e2548b9a97a719d4917859e96d700446074b478ce219d490b4b418d062daa4f1c67d0cf603fc8f949d5a3c2410c3fd43778d1e0dda4c9c9d516820d145b5498d931a278c19f89c8931b480419e8b469303264c5e9898113192f4e23e847b17a5260623b8980a4db151c1e5526b8b9a09f2934c0d3083537161478dc4a4af108c5d251c98d1e47228e5c68f23952ce62fc85fb1671246e0e181b7037a246a884c4c7089e12822d4c4f50b51440688091088caf489432b49cd86760d1c1a489cc90fb25840d889d490f7173492b487790fa21ec23b8876a4cf0bbc5994af388ee2bca932c47716e1498e5ae8b5b08462d5a2d4c4f70b5149862bb83f8a4bf021c04281aca4134824464525d82060c7413c405380a60f1a92dc5790459496604881aca4af488c22b523f8b2e08ac1168353012248fa92ac19d066d494e2f485d8856f04742fd82b6a4a317c432a45a58b42169433a838b244640840e882d4a49f3e341ea524d84da04ba41ec83d10761442925c1e72221492629f8562a43f0c0c90f524783821094271524585da29c2097c2d1059e04bc102524382c208b2920c44308e148fe2cb867106660cd40ea826f045a009c49246198d06186291ec44f202d18660db8618a477416426f523982b60d441348332a46f07440ea82cea46b19c433486548c330d342f0861909bd48ce3b58788a46314fc2b0522f876e486a2cfc5a30b3d48b69128510a4570d344d4522982ca0d72913c6710cea110c2f585d8a44b0e2c1c3846ca44707541c585d70a211fb63f587ed0a21215642988550a21213e426884f0a2148867d98308a43f09b484c521d8bae115a32bc13108e5187e22190168c37187c32b861aa437110c236502588863eca32dc1cb09c918663bc87770f721ebc30c865b20494866046822ca42f12840cd8474a42b0a2c88146cf8c46054c32186cf02e1484e08f90a285eb0bd417d82ef12610bd649b82f514c948461a589b4a41f0c6c115520d8d1a138a905c13305a91f4e0f387d2a413136c68f48dd8852108c46e520785020ab2902c04f0835480e1458146a4030d2c82151ff84d246cc837c19b05a91dbe34a906f0edd119e2fc8466a3fb1a4427142b98e060ae28fdc533225947e61cd91f78be614ba8fac5f3073a14ba8f9c10303590ed629e83b4a3e304cc16946a18d421b728d8c53d236147be0c98472a3db064c7d2514fa29e2b428e2c10323891eee0da834b0f7547ae3b58716a3d3108c50249bf805e45844df81dea3cf0c6c15651e58066077a8bcc6710cd245e25edc4511f652f5614f8c4293272f6c4c9847917a9478e18d835ca3c31a3c85151df80aa081a851c1bb21451cd60438734a3b31fa416a51d182ca0cda8e7c05904091c0634781bb0e01472e0dd91c986ee460c30e51c5863a09fa15bc6c90e061ee415b8145052218628e1c6830bc218628dfc47d15b146b611691a58026006c037519b8d06465e2fd811d1f79464e026804b05a945d634681bd08fa138a1e1c011078530662f08c18927f250c23b893ea29f11f423d8acc95a3251c56d847915a11cd60ba80ae8dd71bac39a87548e0344343808376a2930c841175129830202d2821d0431faa1dba88ac60f1ee10296502892108f22802050c0a50006028287fc3d1009e46aa562c425158943f603a809e9fe3100c7f84a91a1fa0d2419d8a90a1fb2a141a18aa2a1db27e4505833f13ed43a604480b2a1b300e405950a5823e42aa843c04f078d416e2de80f904cd41468708396a0970acc0fb50359416265c1a589f8a053006c11647078a421c1a808c02f202109d628682748fb3147c3ec501f805e466a6a6c29d1a99406e28e9192a00314548cb4fff86063f9a3ead1270fa931460818c509ff306dc26f4fe581e243ca7d8c02f03bd29be0198a6e9f5f146482b46c786da1b1a7d1c031072d3e5628a91749a97147c7d14c618a2a3f92438c345222921a60da908690cf06dc85847c58c6e1f121c9c37d07251dbe34a876e9013034c7da431986323182403c809100e21a419e8812900f0cfc1a588069013219c4388345101134e60ea81d306b20d840ad8336816f) (ReplayFast.packedGroup 6 0x4b6e96d8d42a5bb084453752db987e134426784cb0e421ca439287650e8a1204216813701c201c26a7cd4f1a910f7603e83dca5b3133426780fb08754b4626884cb25a14b5e34d8f74a5ab04dc2408d42a5a71344267803f009e0ebc68252ad89a2132c95652d18856353e2d68d4e84cb1714132476f83861dba47bc8f716ea10945b743ab83720eaa8cec09523394b3e2358bec80b301642a783c6a007400c0f152cd8c0611ca965c38b088a0362878c32321e14b2627f84f70ac944ce2929132a55f174c2e7867ea55b44d4949842aa5531514103529f88624a4e3a387268b9317242e3867ea0c718bc19b4ca98196418a653cca9194e06b2940c2fb17ad445e0df9116a4cb17e423d861ca3330edc50b91818346107a7d5d1991f56465288bd11701cd119e08f847b08cd259e34682ef2302259a926c3b7212d490617d8fd29d0f3a1c1478efaa47f11ac02b83c8a43f2a4c17c8ab0a437152c33f51fd83a2091a8f8d027048d476685982d4a39f154c75d4fad806607847d6810e84e314342878271005546160368049009e107a8bcc22f048d453e531918514e541ae027806c96cf19c459fc6650b6d28b62ad855d01711d060998cf31f6628648ec46fb824e0c2a208c23708221d0437d4045808a02f208cc1c90299044e08c800502251aa635481da943f1a448354999867e26624e9c9d3167e0d145b349cb933628b41a28a1e9327272c4c950c98392055c0c1501b825205327c6c5191f45353628e8d4c9c9300b480d47058d1a1c12652c5ff24812e6e2ff921a966714847d84ad18c02487a50dc60723e128662a791ce88bf133422f43a786fe0e9a3abc0fb0ead278e1b890c8818f12fc0638aa492eb169c2cd824c927f286c4ba893f16bd25d616f82f9166924fe1738b248b6316c48fe47c394321f0c17382f9164524b677b820d1c491f0e59982df16a5169610589fa859f08441058e48818f16941e98385018e017403386750f860b9491b929d059e09b449691f9124924b612691f919491f0e07885a5018e19a483b805d00ce038494e84bf079e0f4c14186750f8616748fc844f08da48fc4b789748f870f3c1e982830cea4abc227846d12ea17be568914f127d169633a80c700ce278c17292370f86017433e867b0b4a14fc49680c700ce278c172805d0f8616941e88cf300c619d491b910f004613e42f78b9a9ef7082c71c45a58cea2a1c7bd91f11f8a3ecc09992a104da1692496d231125a16749264f7b8cea48dc1ea8a870a8e3e342d3924d0b3d278e25f80c701e219a483b805d00ce18f414180e101da03d494e8f7b13c60f5454383870a8e45e40e9823f250145e6949926493c719d42d9923109f217bc005896f23e245e41a989e2a527145494985ad0b121e7c3d0872b0dce44d47f48d709ef73be47668e291ef6459489a820d0e463bf439783d10eaa3b622cbd2a9253e165c5af529f85f20bf44ad52659d96147c93252959dd6083471052939aee397c9498ec4a4cb35ec73192931d95451e34684de994b19d417287c3246e0b3c136902092eb38946bc8ef71cc21fc6017820d228d165e17b8974890f005400e806e818f12fc0638aa486cf49945bc40c78be21fc486d859d00ba019c95c859b05ae19f4338867b0cd219d432a82a1201e4ab494b811b24da0f5406383850b32165c338867523f2113c2ec88a11949031e1a98339253e4a5454e80c7150a295454b868d06ce121a94fcadb20862a8294ad04323c2250a3f8c7f1251312fc55247f1a53e1fc24b4c51111431fb44278479108d1fc62f8867512d20f4c94a866920ee019c16b86710caa0ce494b92ad0612046c1268385097e47e422788a1204225bc3f849698ce219a44b4853f1fde195494a80670cea48c494b92ad061213e40958b9a92d34a244b452bf956a2aec2118abca51319d494a805d00ce4a5c95f46ed8dda1c6287cc57707e9275654a9289135921b61068d9490d738cc1068f288fe321b44ea87f124c643e443552c78be20aba932d26516e94b1600b801f00dd4b0e7828e2f22c931a60278c689c7f38fc1068f5aa58305240d65253876e33ca450c26d24a521b64508bd710d94afe93683d49c5f3c8c1068e2ea57b38b41068f168d97051c3658372a577151c20a9086a573013495051658a4e45928f4d1e9140d38d6795820d1c6938ae715820d1e0d4ad671b820d1e754ab69568308931f0be44c752ad8ce219a433a92b505aa0a8432a4b3ba55a0b7c17c8b3aa56b4ad418445498a92080a243c1510196121a50cca2314720b8c50c460b955e182c55652b795261f2c55652b585460b52959c9f914120b8c4fa4a1b948628941718a1aa56327e449082fb14114abe11f824c947728ec52051e9a3d227fa51dca3f084628ea93fd27f15394ab65b482e716514a169428b76a2af020c8ab4a8d951a2a7a955c9b7084626ba7e4c0471f914aa64938a4305f62892953c2f905ce29da952c2b105760aba951c51b1ee53d1628d85210a4e3d12950c54904094a7e2d3824ca53b15241218204a25b083489649e38612278a5cdc4ab17354a6e2dd85e492d319c44b4528d867a4a32519ca39146a11dc5195299940a28744fc529786120a84905527da4fa2de294ac243049925561718954a50315e411592810a214a4e01890c2a28f01ec8a352918a420782947c2a90ca6)))) (q (q (q (ReplayFast.packedGroup 6 0x2e460f389f697030db41b78a7496e700b40b780a2942f148421f8b328aaf14d42ab4897837606fc45b4895824e0dbc3038a1b0cfe0b54181832b18a121e62b9858a8e8701ec34f46a1884e2b0a31ac6b921f917fe07882548b97100401e80b08b8f3e5c10e45318d42077a23ad15903bd0fbe351855687bb02fc863416387de0f7426884cd18e2128c1f7415f82c6057a20ac0390e850fbe1ee84d109962b0a1eec41507ba11d428984cb0c6a0fba23ac3ef0952133c2658ba9082b128c1f7c3dd099a133c26583ef179e144c5c843ef974e12cc1ee84cd0a262dca1eec3dd170214c41f785cb0b8e105423a83b7173e17fc23843ef97a614c45c083dd09960fbc296852921ae18d62548b74882b2f4c2988b81092a0f9444a8a1687df14c45e984151702132426583ef0882285c1db8878882b0e2c1c483870c690fbe2cf8415178a18c428883ef1f3206a444b867e97a714c45c083dd099a132c2288a17076e2e42298cb810996133c2668531179d2e065c084a3174d2e067d28193032a41ec2518c0c9687059431c83329457150c5064617a306185a44bc66f08d228aa44ac3b716851d8e2d183c1083d16be1db8fb48a2719a43339198882b140428283c117890f761ee84a3112d0f7620a83dd08ad10563b188970a26133c265838b082a110444a84470b3e125420c44158ec6105444b84cf09960edc298c4a917510f762278763082a0f742d784d1099e0f3c1e9909719fa34bc3e087510e620eb43aa8531211e317a447c3b721ce19d420c415f82be00aa3b1c4d10996133c5de8415112e144c3b1844108ad1d8e26884cb1122223c2678bbd079e00ec2208b9b21f611bc3378603033604c428883f30941105626884cb1702225c20a84410ec52f162cf8419083e0fbc0d192cd0a212e2e2cd9248882b133c2658415171517fe0cd81a317c2128220ac897142e17fc33a8671082a40ac23845ff8bfe225c0d18f9907ca2d0e2658b748bff285c1e08387112e144c26584710cde17fc5158f9907de21e42884a2b833a105c2504a1788de11b40d18675083d225e26584cd1456225c2688bc5099e2f3c44c8a170a26308c5a18bd3230211ba611ca2b173f13342658b9094572e9c26884cd09662e7c51584b3142e11b42668c229457285c3338fa5032611bc26684b31456308e1db8b72945713442668b9e942f28ac50b8ba7899a133c2598ba6945713446118513142e28ac61c83b7099a31c62598b9e987330e4272844f0ac20f5261cc4d1099a064c0ca84730cea12cc6644a2b98723e9433484d1099a12cc6388a2b077a068c664c41f173d31c628084ff09a213342678bbb089a0ee401183fb083130e626884cd099e064c0ca8a2b177630be1dc85a3083d308e50b8c0d896613345b94a17899a132c5c884cb099a225c2688bc5099e2f3c1c5851316862f4c20f81a317624b3450b86750bfe10641f3851088eb106420d8675034611d2604cc5b20bd2d1e0b2909c8c6b2d1c20c46318c6218d42884b6d8b363e623c8c0d3083d1d8e26784cb17151d263738b328aeb15042ff851088ff08ec50c43dd88fe0f742d685af09a2132c2ba8d2b0f821d443a2842a8aeb16bc30683dd0b5a145c66487610eca1d8c3a787910f5a1f042aa84ef0bc60a7c617447f8b5e0f742d684d109961d242d783dd08fe113c670447f8a2e2db21eec5af07ba145c2ba8ce887bb34f423f85af19921d847c783dd080a30221eec3dd07fe344a4bfc7470e6511fe69e897f0a2616bc26784cb0c1a11fc3b0872f0de234045fac3cf229925fe67485af0a2e15d661c803512fe34f21f1c7630f59020e26884cd010615d41f14b4389a2133426784cb179e0edc5e2473b8e8a1cea3a4c42b0e921d946644acb809e0f3c037476780760f3c83545138a260e7426684cb07362dd42518b728e970edc4044513981a16bc67485130e961b743b3474b89ee3e3c3a783db199e2d0c66d4513981a33a42d78bf50a26101c27b84d10996308c3d3829f0dca1d2c216842b01c216ac5658c7119de4012565c4d109962b2c1f284a51585144e60685af09a2132c289842d0e9a1b9c3b34cdb8f82336a664c4cf0996468a289cc0d19d216bc29780e10996144c5ba80710ace072c2da8fa48a27144c3b3c7a71845144e67083d1199200bc07084f70a26134426784cb0dba1b9462d872f0e9e1d9c66783af0f82120401f8cdb026e33fc009806896db2db426884cb0b5a10aa4bfc4cf099618341cb897f08fd0f7626884cd07b933be119824e959713342678095045a0ff4555924d159530366069033255930fe81e8396981b038428984d1099610b45b6d293071d1f062dd84cd099e10e23d2c04d16fd1d0e045802a8e43133426785bb200e40f421c465f810a022c7cc43db89a213342b883da8b5f16bc67784cf099600ec32f87430e921cbc3b292d30f4a35241e987208f4b197c3a1872f25a61d243b285af19de00ec26784cb0de234141e78721a5aa01ba378c4d1099e2db2330c03b07a601b232fc5af19de1344265842b0b564b446a483d30acd16be61f84d1099e132c96d92df1a861c84391872d0e521c9439786e70eca1d14240847f085610b409b8d4f25a60384330865f0cb2133c2a883d10c2e01a468287c10f7a00e43aa86f10f4a30342d7821316654b7e61f8d43099e132c39081411719) (ReplayFast.packedGroup 6 0x47c90a84668d53166c936463f81a62db2313c55b07a917062a284888b0b002c2b08ef68a7307049064489824e477a1f0d00d02250e9e303920a86c70edc3c8429d8c6e0cda131c6a9208907d610691b083e715ec24d83fa83e302542bf822c83db113c75141a9853e40420cbc28f05360a7c6de413d827a0a3414c8e98827b37b41448dc6819f41d4071407f85c2432a021cd3b008632ec0678c03227231e4290807f034a0db40d48197033e0dbc619803306b218f443c87a10dce078c7be81f2819f0dc40f88c7900f600bc69d81ed03ea1b9435b809b01c20db403f8043197604f429086e11fb209442d580cf0b0907d669d807f018606940d48197033e0dbc599820b03e70c1c65341f19a7600bc290813d03da010c65d807f06da0dc48ae8d0d06b201f431e90c483db010c65d807f06da45ea09ec36d06e215cc2b88c7922ba3432021c04303b6115409e41e9937a27344eb89c6827b30cc03f836d06de0dc46a0829d006614940f481e30dba1b8c37387a31a7619046a68afd10ba2be45728d2922a6323c07c85bd061e04f20f4cc331a820a7402181db0c7a07b42278d28827b07c463c407f827a323c0d281a9032e067c1b781e919760a8403f41e983d2350409e8c8f22a634a41418d3b0c8230cc0f6c5bb0a4a00cc2f2912f03c507a6021845503b504f609e8cbb0506010c0ed836d06e207a463c822b227234ec2b58c030a4241f432084551a8107a609e8cbb01860db41b78371061e294c5c88a74827b30cc07c803305060db409e82a71a8216f43d3852510e504f60d281a9032e067c1b7807f994e053417240439a760db41b7807f1a82010c64785cd18ae09ea021c04301320e3436d4043808631e42b9851f06fa030c601803100f604f40b4913b0d5e1adc7cb86e5138a34440f681e2827b010c63c8c03027a32ec03d80310ae6147c1be80c303d23e5c4e28d1103da434482f41ed84ba096c3c181f30d3d07a61b686dd0f2e078c4bd8878827b40741448f970dba417a067c63d06b1010e02180312272300a021c04319760dc41b6915d1a1a30cc89c851f180601f40b78c36808701fc6a080430ca60e9a021c07f1a820dc41b6915d1a1a030c89c8c03186607d419c8be5034a06a41b18197033e05a43298489194e0ad40678287056a03e403e80310ae2147c1be80a30d5e1ad435c86fd1f1e1e0c34f86c10e121e8413183e1232a189c2e08043008207a40878d4b02aa165409e81ed1f791226329836d23ad07d661980f92272300c19c807f1a82030c32983a7091207d40f980ce89130dc41b6915d1a1a01f4018851f06fa41a2067c36d06de0dc45758ae715de2ba425d862515da070c06743a786da0d7203fc51f06fa0db41b7837100fe31e48ae8d0d0ae244e46018031072601f4391872d0e523e3c36287a307c2465461983a705060a4414e8c8f197609ec283920e874f1d3c2b880c317ca0d8c3bf8c8f22a634a42dd80fb087a4a6c24483a70f06178c08a85f908ce18fc29c875e8eff1bf42de80f90f061a7c0fa8f9a80ff15cc28f8be501860d8c619877f072601fc6288c8e8eff30cc2b9851f071a2f94061836317d2323c7dd807f852203e42de803506fa1c8c39687290dfa1e0c362807f0f463e6c13385390efe04542f185e502a20c4c0d8919a98a315cc28f838d06fa030c8a98be9186634a4018807b072603ec2dd87230d3e3e5c3c181f31a2130e628084f90ac9308e26b90c0984342f4140477399fe115a102c5bb01f645020c2c241040903a611d919f0ee5038e071818501d130361b4811d0da930264b891db12d92fce0cd833297c31a245e9c153190109b630082d305aa09b4185449189c243542484bcf8406080427f9028978b08a40469258975f0be47e948358ce219ec3348ce51fdd1fde29088348feb1fdc3fa802a84cb154c10940fd81fa09925d3c0fd21a609925cfc67525720b4a5c0d0e3013929f65608a63867e2a2252dc5270a363b2a528c51f0a32148c7b94a4f975e028241ac02f181120c627f84f70ac120b67858f1508163c42414c50509fa15822afc4ff09ee157a40bc1d323f91aa67d98f80879b33cc50c8a1a84c30dc434d859d0cfd097e13582cc84b314ac2a183cd0ac907be866818283db1a2434182fe83b70dbc41a81ed0db645b40178c2103de321c89f829f03b629820f7c0c306de0a341308a6104be09640f381ef105a1aa2130c36f06e2293c12c8a5083db1b6c14181ed20be339a0f6ca5b190e07b407c8c2083db1b74017916d06de07b4418837114a2030c34f81e913e907b652d8c87050620d4061837104be0ad464d826119620a9c61086db19da00cc8b687a70dba07b441481e7102d07b606183710d3e07bc0f689f084c320d4130825f06da0dc41878c6f204e44e41158ccd19ce2fcc2b583810a42417c017907d0dba1b9c19f81f114a9296e610828303b60dbc1b6915119b203ec5f481a50cf20dc4125824d19be436c2388a7f14c629f20edc36f06da454466c80fb17d2030c0d2867906e2076c0f3824b049a337c86d847114ba296c531cce708f240420edc36f06da454466c838301862fa4017916d01f60dc40ed86dd0d3e07bc4f8483581860db41b783711702308436d803322da294c41a81e703de298c14181db0dba1a7c07c80fb190e454466c4a6398420db4531828d1f99)) (q (ReplayFast.packedGroup 6 0x20843ff87fa8e2f215c4248169100e075441b88330d1221a4312871d0e2a1c5c366870b0f5e21c481f86430522176c157882a909f02b4119824c8ff31fe41fc484990ae07540e9832f02b62014424834b106d21260568849109e217e0f3881490932124417484f83a2075470981d31c1a0cbc0ad83310c4205941868837102a212c40282df036a2f842c98645005e0a3c2929003138921260ea81d103a60cc4197866f20dd210608f868705fa48ec881482784663f5a3ffc2df124621823fac2cf12591f7e28781d509fa142c0e88505074e1f7c18188a08fbf07540e883a70a1e13f4285850512462282056c7ff109a1f7c3fa81d103a6209c056859d048e02ec0e088370d2a402c270481390da35823efc8270fbe02b23fac827015a1fd43efc2490fbd1fd641387ff0fea204c4264839a0c60d5a409c4251085204634b85b6815b02b441f47fd8182445a258c39907a902b612a80ad10a2209c25887ff0fea210c41b884d084641c2258c4b10ff91a4e714820d1df902b64138811015a1ff404c84bf0d25204641380250a161fd41fe8407073220ea407c9691c5d1a4e41b8693101e229c5f0889a8d271a4c408881317a6227a408c80517c2212a3fec3390ffa203641b880b900a0cf4419480183aa07440e9819b033a47623ffc4b3107d1ff60ea81d3065e0cc40ce8671102d1fe625283fc8feb03742d388168a070754156416582ca140a3f7c5a1048d1f9e347911688bf154c22f47e584e60cda3f1c01901e243223f0d25717691e1e46788cb08ee23322c8c333065e15f4660445f8386108c2c8845e8eb749943ad84668eef08ec126471b97ca424a2acc5350a3608342ac46cf807601b22c9c689215a0dd2286c695222d142654289d7068a2c22281c1d503a618e419b44fb81ba034c12544a18a263dd2247c8ab06e5117e349871a886b1a5421a445d818210948059246886b10d48f943d98d1a3fe21c5d059228d0e2617882fd14e10e1e17c9200870b0f6434f401980322102013c2db249500860db86870d9d0066010838b10ee0e141c48067004e0064059802700321304057438588ba0e2c42484a108f21ffc0109039091e117c2c88423070a0e1c54783d50aa2287a250c0210a1a13ec2848503109d1176010838b1092117425087fd08f6228a250c47708f2200222fc89119b21fe222ec06708ba20e4010838b109206fc22f888519be224425f84c109520304452880d10c6226222fc38b109211dc44584bf098212a4454881119be227444984250eed1176010838b10921f8c23b87e4804312dc432838b10920e2423d84b3004100a61a58be0804300a40108027003202c43fa806710e90e2e1c58389004e3f821c5c45d02d2332425d838a88bb0e240138fe48843066c0a6438999c210841c4888508ee222a210c4a1096a0e2421087e719c2196c44680670fc222242c986850946220c3118787099e12dc40581b302a6117c22e4787818202fc3c347e7896621d2210c42110c912861b28838884300a40108027003211ec3f74389910233241c4885f005200840138019071633343fa438b8716108426087e6884311f4260880c871713044084389870e48941c4838b08de066c33784a102d2339c5ce8cc900520084013801908421fbe25987f488431fbc25981b1070e489433a8389071611bc0d18421033619bc25083690326199c445888310fe223426681530d06188c272907711121f842c980c1232d339e25a8cc900520084013801919ce12fc3fa4ce7897e3336442847d11152a3e0148021004e006454784c1110a11e43fa4a8f999a2032432c4b31115218e1b2845f10c51dde1a58695036e13843bb8a8f0f5e176c67348638e3a21a242fc4b3096e202a3f7c3870716332488287ef10ca11f443184b310bd339e31186890c8522061c28389080e2202386c70d10e10e560a083949937068433f4c6f8e5644d239cc40b1f461ce48ca4c57805e01f485a49cd85360a64702484598de2732420c841108a12fc28684fb070a0e2c2fa8456908b315c1c283891e6a0e1c7988f390816211464d848f19be093a670c3850712101a42cc1bb0c35164e2c985910f0f216464d887e8da714f4939448f870e0e249344463838243d4270445d8f0e117423186d3091d337e1c38389191d04f60cb813c99b70b0c1034cd988fa224a667c47921552e761c283891739333623c87e699930e1c1c58cbb825211ba658c6bd01c5326e2d38387071203742104c8f8b361062643c70d1fa131e68f382b098e307145e54c6f869607a24e6c1e9139a44f2628c00d022930de6218ec498673bbc1498f1a98074a4c2174be984d20c2a5f2c54b0c0e28325c8c09307f92bf62cd8c6893af275c5424af99c0a0a3c6e04aef852e0a4c79345d98cca1762562c921140a27e44cb8a09141611f490048e391c62b1456c491b92362aea576c4f722cd29d609684d7020229d47d24aeb874e041c7d94ae98e4e3f642c44ae7852a4592572d1151ed929d6333847094a746fc4a2428b86e2035404981ac828f047c23c8147051611924e3c44508ad12463118490937b0f2c27f83fc92f7131c461c49508ad21ce1c383bd204a144242ecb5b08ee2d62291c5230a323bfa3bfc8c505c6230a274c03100f6027c35786b91f2e1cb410e84e9072d1d7e23d811f2406119a35ac47705fa) (ReplayFast.packedGroup 6 0x30d46188c2708b629245258a47004226742608a3c9153194c45048a5914a011483088a7852a3042452c2d70506069c33b81e505a6228c2288295050a2fac61a8c31182e173413e8455003a309444f8527006e309c8b5889291470a5414b8c409143228460d8293183d228614a82991931227e26b84d90a860f2a44ec2951869226e644828d1849226637f91a0912f462c1fe4895984e0a3464543e1806a0f82449c45b0ea91d263a487369107135426b88812382220c618449399a226246394461806644b220ac1c308ee17e420a431381961654189440f88b6102c230840f2466124a448cc8d08b6322a446c1a703320532445c0391fb601b2444c01b00d922167e88b4491070a7c69a488190fe31041478c1690ff0a7c1468c968b7b16ec2de887b99ba474c64448778186083465f439f873e48f40374875853e3712438c01300360244034814b258121b601c90de90af2864679485388f2243a427c4bf12dd21360bd807290970e645cc4847850209f415091b6908714a4578483b880644a237dc6fb05a920de14f8dba906711ec909482f832a3e92375c11d023e1baa40ac0171029015e02b8c648f771e0438f92408f130a3472a40ab81b600aa053c1c50336060c05380ab02491dae0a9903723d61eea29bc62307660ebc29b840b0f121dac84046d98db20ec2415c1a111291fb625581668fd73fc45a346eb8dd61b4a2a3c54724351f7e22585cd0211105617791c32245006600c84148c6300643184575803215d20afc01902bd07be00c81ee8fbb006486647db8032427a3d7c01914591c0e00c92748b3f00642cf464580322e22288c0192239142e00c911882af00640ab40cd803203321c4c019221d0de600c902085b7006449241eb80321f6a05cc0190171076600c8f82824b00640924131803204c2015c0190055075e00c851082e32534538412f823e1a5466741218ba6125c226402980662cb2013c03306f1005e05682330496005c01382df106d009e0eb802701c200a400b8235067202b4119824d106e04841c48805018e06d41b987190e2a1c0c31591111952211c4218363107500a611a8339015a0d441a98165100a215c4258837036a21a4014864502a61c7438a86cd0e2618ac0b89083195200b47d54027802e075c11a8339015a08cc41582db049a092c41b8121100a06d41b987190e2a1c0c31580271952211c4218809076e20ea00bc1d5003e074400b882f0a160764097892303d6213a285c1d103aa20bc1d388470a16214c23d811f046a0ce4380883683af1f7c0eb450b8a1e13f42858505105e21b43f64389846a04841ae42378aa61eba10bc20d1ec1075e43880ad03ce075400f81d1002e20bc41581d9124604bc3f5838903ae07ae0348121046d075e05681e7105e04bc41981d103aa214c49187eb074e211c3ee81eb03a6214441485530d16398c7448d7b0eb6085c03d81d6846f0d5c11a41d9846a0ce4056823305ae0c2c126824b106e049c42981210d1e08dc4028375036a1c743be84b5109a07648a34871815a08cc8a147df83a2075405681e7105e0e9c423886d0fd6047c11a833904660934125883710a61f7c380486d83aa074418189228fbf436c3ef412f815a08cc0ea81d10a0a074c09748658732131a365c0c710210b360dd86ca825f0b34097819b0cde0cda431d2cf23550e46018839090c335741068d7a833f067c64d423783aa0744183823710c11ed627c87b488bf0be422f47398a3e1ce241ac67d1069218669c823484eb143c13a47e582ba1f9242fc51b25b9172e0e188968117022c2e5426189a6098212fc12b04bd058e0b18c2a90ab058c66a484982c6328a41fc16318ed20f60b18bfa9043058c690480f82c63422406c1631a2d202e0b18d24900f058c67a47ff82c6346a06cc019046602b406c47b58a0221ea15bc2dd056d1ebe17d91ca8e030bec8f042758c0209d22fec1b116810ae61708700846f19bc16a4121824212dc4264121846a0ce4090823720e620da11bc0ad03aa07441d3882f03ce143c27e850b0a0a1c543158ca91086166c1b1883c824308dc11a8339015a211c41781e7024217f441b907305be0ae438c4237906e136c0ec8235067228720ecc1d503a20e9c423884d0a1e13f4285850508ee21520ebc1d903ae097412d8fc8846b08d4261823681a7034c7cc4237846e12d411a4313a0e61bdc11c4237846e07540e982352076203211bc84d100a06dc0ea81d3046a40ec419823703a21c5c3d78e1306262014056883720e61c7438a87130c5632a442180d3109e18fc1eb87b510963dfc41f47af815a1ebc0ea81d1074e211c41b881504160834429847724a11ebe42f882e86f30a3c2de9132846f07540e98235207602b411981d1106e213440a824b049a202c34a8e0d06f2079c38a882f0c560e9c11b87af1012210a3fdc163196d1c5e0568233049508d611a8717096e201211ac849015a08cc28784fd0a16141441b8857102a20cc4268689067e41cc38a862b109e092c11a8ca9108620243d783b710791ebe00c801f0a0a0f2428784fd0a1607441e88067101d08d631580ad03aa007c0e8850503a6079c41783a7046a08dc10688431cda458c404423583aa074405681e7105e0e9c423884d0996143c27e850b0a0a08d489085f910a90de60ea81d106f20dd483981bb05ae))) (q (q (ReplayFast.packedGroup 6 0x19ec2db80bd09a613640f085ad1aa218343f041e18332045439f866b008a19ec2db80bd0f8e134c26b84d913022edc3068d07060a34548e3890908b634d20ccc1150e7e02f437f867b0cd616dc3e3804509aa13642278d4519f634b469f8d1d06fe16ec2d683051a1e26241fa8c7b0ad606620d5c43708b6342a0d3d1450191045608a8ce28333318c3cb900082a3417c0179144822b134c26b8115220204540228cf10042134c26b81510c2232740cc830303432c4423b8b0e8333011467881510c1a02f408a845709aa135c61c844d002a007403684d31466159c8308c4f0492066459881e715e9066623b8af303ce2cba0a8c1a7033205340228457086621ec61282d7022a068409b84d909ae46ec6658cf10b7a2f8c01084d5170a2e4c5c78b5302a21a5407c802109921eac3d886fd0d86099c0898155067a18a4207876e8343134c5cb4115808a33c42de8021022a1ecc09b805f0342332c44f80bd0a2e18342f183e3090906860d087b3026e01140108457184a335c219840b10f6334407c887f19d640445fb41a18f6604dc08a804519e20084269819909b22c745e48457184a3ffc3068433017a21ec87f906101f2332c6278bd10e6e1b1469841518b72178a08ac1a70332135426c811521fe0bc46658cd709ba1ecc0338151034211dc22d8bc7174a053426084bf05ae279c5e6876b16c906860228cf109ae135426c8bc112022eec30884c1097e27945e1845708661dac5b14151808a33c42de8be30042135c26484d5084610942058cd1131221fc6398ceb17ee14742b985870f2e1e7c3ce8f970e5e1e0c35b87a3138a14ec1d483a5014217940a88537121904560228cf10b7a008426b84d9017a145c30685e30f5a1a8c44c81150342214c4be41a18846335a08ac04519e2145c30685bd0042178c3d686a3113216ac26984d900ce242c66b4045822a22340224115808a04dc228845519ba008461280fb006634c436086e3113611546718045184a008409b845119ba03ec69886bf0e9e00cc08a8bf710fe33441c184d709b243fc665845b018a10ec64482a3163606ac1c2404588aa04545fb887f19a2114466e84d309ae1364671804521fe06846658cd708b6102c4298bbc808b135c2698455041e338c612803308a2337407d8021017a011437f851b041a11840f09137129a1b7423d82a30e9e44ac644420f913a115464e84d309ae30940a081a1017a011410780a48343115408a8bf710fe33442288cdd09ae136487f8ccb12ee335a08ac115113a114422a8cdd0042136424990ff1996116c18c81a1054e253a0d0cc250132134c26b81990342060c659816f123a27ac23e89e886332274228845519ba136424990ff1996116c26b84d3022a309464e814113060c640524493913a11546128021017a011437f8493193a18542304493817a1bfc022811508a2115466e8c2501f6227401084d309ae146c2308c4d129a0a9c659411588a2115466e8c2501f600b424983830042069c0cc8137029a045435f86c10e9e1b8c34f81ab113702f4022820d0f3506ae01f889d08a2115466e84d921fe332c06280470355124e03e807b0925206e63e840b10361cca441c0211a7e343c60287f71a392206532904314d921fe26a84d917b11c3e0de85f90e1d219636f86a322e11d6607d85bb0042134c26a87590e9e1b143d581151f6e178c94d8169220e18f443247bf8042310a3d9c4d309ae17ba2b0c4f90ac11e1e5878b110db311dc5384677880a3ea22dcc51d19d510361cc896e8633135c17c895e85e30df41bf8cca835732248d78c4e80430c640d582f100421364440888318822fac1c185bb0a4a43fc44a8c271822011c29e845709b22fac87f8c270e7e0ffc61d8c2d185215c420586d8863306ac178831908ae19dc141873f097e224218cc5b903560bc4010828309a6135c26c8319061628cc033845707321e1c68f82f1081916e6178829f1a89103614f8d2686330bc443f80210506103464f8318881b083405e42f18b72011405e820d0f7e11443d9845517ee337467182f109ea47746758ccb1666103444942f18f660bc422a8c890cee194c1418af0912313041b047b38b72011405e820d214d16e63d980330cee194c22882f105061364294884308aa17d46468c911136311c2dc852721fe22445ff47bf8cee0604329828306c11ece33b865305e20a0c5f58843182d19de3d988a30cee1ecc02280bd041a11548538cb28f6722843d98677114a115426c90ff035600cc14c8cb9196a32cc449852722d51ece01088a50f7e22543d948a58cee115426c90ff004206ac1788c35184e30c460b8c25006e149c1cb87230e5e224c44a8c1091470a645f548a1997a0a6461a489d88aa338a33bc677198e0a646204677853619da44ac04d235d19de14f8c1e835710cc2288882804300840d58caf053e306a0d5c02105e2320c14181ab017a01144508653041a2bc429690a7193906ae01082f119060a0c0d581a709a6135c0cc81a10a520534653884f15e10bc6146825717d622042288c351862115461280370a4e095c26c90ff112a30fc0624021913a228c22882f10042082c14a84d709b2229c8228c3108b6309a178c02105d60bc416b81a709ae06640a6895e8043228c14a84d709b20b5c33b81a7114a0b4c82284510bb6134c26a82931152) (ReplayFast.packedGroup 6 0x9c2534c42516ad2676594899d16d1292e31b81d694930dc426e8ff6948f442c5724a2d892a261250fc65104cd1bfe6bc860d1af50ba637f82e9164927ae0c08072878f13741e349e98c0a18040eb49e7846602b41b88221064204940d649e58af6099a4f1c28d1d15275e3048266939b099c19b83e30c110b7659182dd16a5267617489609313023406f49819302262479586111e45262630786151e4d260e0e2818293033afc75d860d1d7125fe733860d1cc525de11a86970f5e19524b4c54d19b5253e0ae81ac929b4b24117492582fa05dc0d641ab8e5e3e3c0d587828fd702242bf90270fd60ff248ec97f085d245614a9136921f04d40d6490d9d7e0a7c6e4490b8bd60ac20d0c1a11e35242609284d69203146482848f18296052424948cd8296232e0a481ac915714648708fa29153124c05940f38fba06b2075c0f301d606b2453c0492409229628d85211b41228e80c9160914304947e1489f84e62276113802a91373df45308a6505c629c23cec79d11b122661b091e3055921fe04981ac8fab43ac416423189fe08c23dfcb6505c22cda3cecaa7084a2ab23c2c525006646f22d2c5bb22610e7e2b88a16870345843a186ae822f00b408b80a0864b417c7f580c483430a7c6f141978a560f4c87f839f007e007c024804d08aa1e14227873f080a12cc1ff804b0f3a21fc0d084a9003a006c2608167105a0e040cb89cd10e20c746f3829f1e4d065e4368197048e299c2d28325049a16d421e85648b4b21b4157826f065616040eb85670b6a10f20cbc32706420abc0cb8b148703380c7b88d9d1ea23da407d83810a4a0a7c62b41a190fe43fc1cf873f07fe13042598405089e1e1422a852b07a621b40268049003a0e1407a8071026e052c44181a104aa092c2da82470f7e0d844468f79141e06a42d281971df2082c72541978faa065a0d4cf5f1bf23d5c6c981a91eb9068629583d3073e013443f838501ea01c40a5888321fe012c3ce873f098212cc3c2845510da012400e8255049616d412387bf034222361f1827c83430d844418f79034229c23dfc2ad05620f8c18d8280834306842b28c390f7e0ab2441d0930a82159243fd0ff073e012c3ce873f09660f4c8b4804300b64402436c5b32491212e2bd83fc8f7f09f414082b106da0c7c21e421385be079c10945e5969a23c22d2c8fd170e1094425450580fa05421cfc73f07a6179426085a50a8214143c284b3073e1efa0d4c0fb03511efe538882d14e6268c5328a6d070e27ca282c03b0e7e0f4c367806f0bca141426084550b4a15042a2853f0a0207243c284b30f7e1f5c0a68123024a09f4436860b18b11efe2b3806f02921efc183487b81da06b2438caf9053e0a3475547bf86de1efa20acab115662aa45498415155921b6011827d1ef20d5c207836090a7214c14a82851b7d214e6e8828d1d091eb65898b0d08462c422d2c3d30d9e00ec3d685e50be203c42b390db0a8a150403790ff21d614142d281490f7e20b402145a58ace436c0e490eb050603840a6812500ea20b43d8885302a216946b148538b4a392a3d8cd7902a23be23d6c3d30ace0f4c367803b00de1ec42f2830302921cfc2608501026e1eb43c287be905b2ac4554847715591f563208f531b3e1fdc7af47c7820200aa3dfc5410a0a07240768437035a191431d87bb82c21ece0ae802a8f5b0f4c078878506da0d7415787ad05011ec61e986cf0076179403785410a8a14040e487d7029a06940918437055a0ac418f8280832f20b4793819714d11eb607b89ef198a2fc460e81a9198518b629583d3171600ec316479da59a17923c2c4bf0e7d1d6604983fa8dff0b8417d8b348ddb3b140a08dee8d8f04ac084469f9fee286233fc36f024e06b233dc7bb22e919ae0e480d10359084e10986ed1fa518b63c891848c5315d432b462792c6101a1dec3bd0c4d179629583d30ac9178e06c82468b9308ec0f845bd88a64a922dcc1070bae46322a3c527188914ee06e8fb48a6f181c099874115d600ac066851782c206b20eec6750a96034c1e340578a420772010c02100ad13c601090de89df008443644dd8042151a26cc02110e10a2e010828a89af008463844d580422f12269c021184113260108c488927008492f448580424aba22dc0210b9110f60108ce4886f0084807440f80421b1a1f1c02121790f7e0108bca8203008408043a98042278a1d2c021217d0e160108fde870700843164319804240ba182c0210fa90bc60108fca84cf008433f41ad804206b2107c0391959078620e8914835713c427783df000e0ec20ccc5ad1f9d04561538360817b34447e0839280431efc0104045974a241c2128bb4804304540cc840507fe220c0f0811503320ffc20284d7041e01141e98aa908661f1c010845b0356340c3fb8bf8808b01140f08199022a19ec33584d309b202f42db860d07321e12022c20f03c204540cc83ff0f8e011433d866b09ae13646838d511a2a116c2058b7d07a602f42db85ad177d083e08a844f03c204540cc83ff080a00846998d0b0fee30020f0c115033201146938d231a3a14740f0844f1a31078602281151a4e16ec2028bfd0f8e33dc22d8c2d01f600b43ac843c833304543e3804509ae1cfc05e819903c2349c67b820f1a32183422d8bac841f113c08a41e18332045439f866b008a)) (q (ReplayFast.packedGroup 6 0x428c71286eb1da91ec6167898f18760b3c3d892c90c46205412480f501e203b48488407187e097c50d8a2b1012311c627c67f1893024c2854c47a34a311625483fc98834a9c55082df150530fe16787b121b6084e12485510425047612490910c462f3412490db15ea04747128a7703ce295261dc7b1154930d62fc8ab68f630b3c4c787b09857148421f81e294b3147c2c38c6f0f3d1ec616782830c46205412480e101e24244033805d00c62f3452c825f143600ac61380750f61296616780f121b60f44031805d00ce156c2ae8551102a092452c84070bbb17745ffc12d173600ac1f681d68bbb309c08e870e859f2ffc4fd8bff059e1b2c2ee8c2b059e1b2c40a80f501da2fe45e684b317fe205416786cb01ea03b45fc862305062bd453545dd902a03d4076803b17f21772615cbff15492fe60308bf898530e644fe4bff859e0dbc1418623102a038407a80f101da019c02e80630d960ef40d6811b02660764613807517fe2f3477b8d79034f00bc0d34bff93f228243808920979b2f3455082f7128d2f3617c82fd126d2f2e52f8ca9158d2f265498a79182e24e25a4c6971ee90ef63ee8bca859f188c1de8b490d96436c1418815049216ac07a80f101da449401d839917922f34614882d17fe0b3c9594bc98492449407890db0b560b9457a8bfe96930ef43118283154a092489280f10b56019c1e78bc916922ffe77b8d791c4a146c0648535041a45625a4d0db0bde2fdc227846c94f7054443043bd8c4629ec1de8249224a03b407a86cb21b620542d58bff00c22f34614882d0f862d22614c66d1f252ffe124912521b616ac1728af516910ef6124912501da03c407a86cb21b620542d5806700ba018c5e4866d16ce101c0f88bff035a2d242f783bd026213041f6835d066e47e413781d696933bdc71289011d9129ee1248aa514b3019c4fe82b994b22a5455f8a7b057224ea57acb49156129ae6218ec884272a4c4fd8a57155a084c53c46f98df232a218cc0c306311dbe43e8af48db329b436c8a6a808719e402190ff0fa91aa655d876f1529188e31186a900ce4a22354c6a921b621f4311869705ae09241858309018e0a841b788570b6e309c2a8864b15eb099c2fb88cb8e1e47245eb8ada8d53130c311c6a91856178640a835d06da07240768061179a232a2c9c5e10c46164a354cc2909660c24615836105421aa416b824910ae309c618411d97ae2bd44a1811d14fd30c65498c2d97ae2ab2615c4c1185117765fb85dc98531aa4552485790ae0e9a613d0db0bdd1aa6354806706122b2c67990db073217bc16b8c248d531aa4033830a8d530b5c03383090d5215441e890db19e617bc3878bd715ea250c08f8acc8e1f17bc54e8a9915421c3c49b4c2592762adc08f82cd92760b3454a4af597ae3092354cbf700ce0a8407a830901e20b5c12483d5074628641d38af503361d7c20381f109821aa23afc93b152a2adc55f81bb0ebd30961668942943b2aec50e8a94984738641068eba9703066c04b81d8872300c45c08390984309a41974c1f8656040c1404c1d86de076401581ad02060b523acc15f0eb1306e11a805b00c207ba60bc11d05992ffe0498bff0055304622b81790932131a487c385121d30160f38ca898070d841ae8af384d22bca59ac68f25192b2e01d8aca825b04b459a4c019c3608347654bff8fba05741ae4bfd812e1f740b0835c97f72dc45bc89651696047c380431383ce0c4a5fccbcd0cfd2cfe1b681ac8d5319b40108b290d522cfa336c66d0cfa16da5fbc667234d0ae60f382b897e300ac5f5c10108ad2fa61ae836104d20cda5f1c2d317d20b525f0d29f1f45240601b8535041a24025ecc1d9024a0c225e9c2a515e1289e4948a4505f6289a2eec6630bb92f3602d815717971eec1ae4bc98f86019c1724bc78126057c1fe4bc5a52e0c2a5e1cc03200d2f061df802a8edb11f43b6491d98fa102c48e463986c20d741508638977f0ab41b045dda34a076457a45838bba160a5dec2a123892eee092814c975b33cc206498f832e0964316496196322f5c580473b8afa099a191c40b232a1cec217422b931e2582113c1d306460c2c115826905e219bc4f48333044e1eca5ced2c92359252e538894b08fa2c6258ec09100552c6e048850a864708ac1b7832306422c72196c36f0266181c0d6832d04cd13561d3805919e508ae1b7822b09aa15f458d4b9396ea41c45a541218242115a5c7c5410c1107f60fe802a97171a5c32a43e388b60f8c15742e9a2aa0ba4941895a85d30ba48a54b89852a0a5c6ff4b85834606540a64b7d812245225b1c5f70ed92d3618d827b0a0e2f725a3c58103ad2ca61b08b2906b92d061f38580966b11142374447888e131a598c95122251876345861c94970cdc3198a4a965f14a422d85f4890b116c242845695cb09a41ae44738a864b32178c36d04ce0bc457241a58cf206942394b2d8b0215d2592c66f16492ca61508336864715f41914b258b0227a231cc63923a12c8e0ae81ad01fe0cda58ec1ad16370b141334323864608aa587c3e91f31183e6cd860f1b3d287e3258a1e9613146c7d64af993d2099a524c37104ce181c5244af585a60b54150830a93c7278c6ec41cd85821a740e681ac95e70c0c84c4aeb839e0c2416081ac95cb18cc0eb4a8f9846180c0eb4271824a) (ReplayFast.packedGroup 6 0x156c2ae85b50b66010c40a80cb15ba0c2419f860705e22a2a315c62103760dec38e877d157e11f48a34595979a16520b5c5dd023e2f342ad855d0b6a16cc02188150492250c302816b05e217bc303811c8bbb047c5e685b306c616562ee83cd984e2f5a08fc11f1526436c08f85bd179a30b20b5cbd71285047e86d816b04920f34550893714aa2a7423e81bd228e047c3ba874b0b2a18ac6548a96823f24dc54c811f153a06f4550847d179a42a48a3459583ca079c50d8a76895f130454a43cd979a05ac1e28bd7019508e65e68bd681972f341248adb14ba250c2ee868f03761d2c1bd8ac30e2a1654065862b047207940f38a1b14fd0f165e682490bde0f343a5811d15b629744a18a7f1586079c37c910c823b3f4c38a862b078a11f408e892e878b297c54181e717950c5e5368347136905ae18b8a93062e12bc18b893715420c2418582d7108226a40b58a990c0e04cc499824914aa24dc55080430bfa0d143ba8a850c562f8c0f28a19195220220b5c933023e06f4265824914aa0dac02185fd078a1de43c0816b0eba1b5423380cb074620264048a9690830c5c49b830b10c62a6442089338d962a8a420caa1037a11f44204317a1b60c5a302c949067e24d218bc6050b7a0c2c02186cb05ae0c5a491d21115b90c5e07a80f117ae0c5c56e4605a1b60c2c365860510c60924021830906160c4c42b8cf3061204cc30382d714322f8c5eb927e90af215c134927f10ef11f44ac4863861204cc1b788150faf071c076805d00c603ca380c9b106962b4a302d0db0c091886347868915c5181661382d717ae17766138adb12862b3434781bb023e4282257d0db15390c5e1a4834b067e29b44da90dd15150c4e4a4834b12310b3e559834b13550ae61a483471375061e5b38654823b24f460289328087010c16780431242282408e804313f20bec109868f095e20cc60b8715140227d431585dd1435047602182cf008627e416b892103760dcc38a862b0bba1c2c08e8a0906120c2c109868f0e0220cc08d81871402181c1d38be304ae0a8c4fb83170c4218945c58a0a80870ae4033921f00860474302898f1d6200dc75e851f01e235bc75b824921220ae403380ed01ea20542d580e117862a945f08409080e136c1898c4f0cfe040c49146058572019c90f82b900c2019c0788043023a09240708d6f1d761f5c758863f1432423c89284f50c0a0e8425987d518610ae60788043023a09242d580e1179a35bc4319091131e3af415c8eb10a3e101c01b81f11cb245bc7e7486381e204740218bcd1ade09240708ebb0fae3ac4565863f224a33cc6138eb88faf00c428c8fa30e5a1ae404f916100fa39640f88eb48edf00c4527463f984608441058e308b7b436c57a44af8d1e0dd2113c66f1659045e1848cf30bdd010e08b863f1012089c964898f01da03c407a811d102a092407090db0b7a05240218645035a2e4425745bd973a16f231fc117044e150c2b28529049243fc31f81f1009e28ac4c7909101e203d408e881501c2436c2de80610ede0c1c29bc36f0a6d1dbe1578457009e28ac8a98863020a31222dec30b15ea0a0c2de42278b6a16cc07680f101ea047412480e10aba156c033805d00c60f44184830b19e6089c1418c270b7b39ac6c28f25082b01ec0a841178ede2024078811d0492038486d85bd05ae0c4c679882d1c5e361495c82bb1022379c7498a93155a105455980f92402045a2dec76f01e2047403383d506120c2c1598cf30506309c7918e2f1b0a032415d86dd1d261bf407e85bd1e391dbe0278249143203d408e881521b61dbc185830700ce01841b78e2f0a6e20b23b7c76f21b6092450c80ed01ea047440a88771c5e2bd441683031f260c4c31f80930a1604145fb90168edf0f3c14182491432047437bcc431c5518d655d8fd51529188e0ae850a86272a4c52b8a79155a0c4c55344af880e2a9215bc6f71951047608e82cf056d0bb625f89fc859f019c4fd42b7859e04744f989f90c4624840dd82ed06e61c6438a862b0bba28243478213056e12bc61f45dd8492315c4f844af8d1e0bb4419421388fa436c502411d895e0b3c08e8067154a12fc31180f501da09248488067187217741b084bb0425177633f91c5124504762578249212216d42d985510c462f3415c811d06de18d450d84b90c961314613876e823b03c44c78407179a154440a811d0aba156c02e806307a2436c2ee42b9979a2a5455f893b05721a3c4198a1b156d12be25782cf0c4609240338b9f113644943eb8bc9102212e433a8afd0faa24b25cfc0ed03922054124812717f22e7c4084bc9895e20e60338aa48faf0924892889b18a6018402d806701da072440a83bd1f26436c416892c8a4720e41b044af979a188c12480f11876148c31a88110cea4ae4257803b07321f5a31ac2cf1121148e61d80f1179a188c124912518ca12e4257839915ea2f22257c6971eea204443080e1080e300432984af0062148c64286350e59319616788911875148e2918fa298772f34311824918ca1a5c15c85b718762e7a632c2cf01da03d45e6824906c20d641ef82b9187704cc6138c248f63083471442cf8c460b3c3d88c3a98af079450c8ca9101227fa61dcc3b13f5311e20389fc987f280450d89f4987709248488a0913f21a3c86d806707a2281449082fb08fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc37c499988d60f524b9cbb716ba25cc4cc8baa94bf0c740bc835a94bb27ec5588553155d295e6eb828d1d11295628d90bb03bd1dce22b8773092a462a527d26b0b9a279608180ff167e09ea481ca71141e154c5894499893211322bbc57713c923fe47f8902920b15cc45148ff91fe24142128ba2949b156428d90b894832b2c31640d3a37628342d180d2888f111c22b4a2b945607c249cc03712710b3e1678a92834b069419f4a3f86de2be251eca1907a9270654689c08c4f13fc27b85070c4d28b690e8c0e9457425c7d04a2985622b9415645378afa43c429b822e927300bc0198d569207240c5d08427176504be49c8a93155a04bc554467b957e24ec54a867b157528966fc8d9302de3c52510cf8b17a127de55f893b08f62ada419c4b112351a0e341883293974a145ba49c1953e2b7c4a28999159d26ee51684068ac314042b049a388a2098a4cfcc431e7126762cf841e919329044648429147d266e5178b790aa62dda274cf031b0613a473449998d1e20ca493ca43124e11ec51e4877932621dc15c499194a62b7a4c6c98d05320a246e1498d9d2a0a346f4484788ae0abc08388470899261e0c98182913f074c44f41998a2a0662419c2fb106507be11a81ee8d3f153c34f47f98a4221e2245c03109151ed628387b48c6715fc3fc426f8c6609ba316c62d032d184e2e686128cd70dc433548438546210a4b8c5d5183d25b61e88a2a92cf010c38b431983ca0c62345c68b20c9051e0de81468edf14643b7495b88f64a023a0c6070e81255e0e18966871348dc1c44953a4522fa245ac8b5084a2e9423e896c916b22d423e890691e723cc5348b5a9293482451f47e39576236c54a8ab5084a10d2230c53508c11c160be817709dd117622e870517721a1c5da445d90fa1f8c8218b5708ba23ca4a3c2fd11e924d614c829b1bb524ce0098f9c925f12bc55047018e022a62495c4891f86300a42ecbcd256121164448507181d125e0218717092d136642e8b5e811b023426c45098606424a0f4c8450a1207a23fcc0950ff1248e22b84ad0899247e5c4911e9113311420348098026222230dcef10c3508ae115880890c7264c3f148599662159242bc85710b20bbc1758a4290b328941798b5e90af28441758b0090830be417b897c845708ac17b82fd16d120265148a4d05f624aa3f1cbb517522d6c41989708fb7131c24c845685bb48dc3ed42d985ba0b64933474b92ae267237cc10303591b560f385808d9711cc4c9426f84de0cc2317cec91daa35e477c8ee90c571ce476f461b92b60b7c4a94473931a11ca302c60513960d2c19e8a208c0b267c4cc899a8bbb489c16d45bd98ba379c1468e928b2b428c4c8891f0ed6261a2c8c5ed05b514de19482ae8993141c2be8b8f04cd13160988470892f0b6c5a34473967a27441a28b60878b270457f834b16290e1e24b845685eb0bd44a3924515410cfe5478266862729cc1898a64862f2a448a742b98c0a24da15bc2b924562a8a124c9371292480448c423993562acc55692011525084e17982eb1541079e04983f6838f15740eb415b98863c1208fcabf15762a5456083871359032e18f82a10991029e55d8a95158248044d6404380860ce406589f9023e029c505823903cd047e06589f900860ce4490811f1416079c06589f9023e282c25e8a0502b64904504415b8196047c50584bd140a27e40dd871d0efa28241099146823f047c06589f90492010c19c834906960cfc4f9899713ee071c0ad82690b22060a08fc0cb008627e408f80a714160ce40f380430472047a053c1c9067220541a4834b067e27cc4cb89f706da056c05385bc823f032c08f82b7096a282a15bc0cb13f2010c1a584b7132d079e4cb833d13ee18bc1a384c513e5047e0658a0513ea24844fc82e117ae084c50440cba1b6047c06580671525047e021811f062e047c0f380cb00860ce440a8249078a4b2415b87e306722ab45eb8c4105f225641349242856f010c15b82ce878b0f14021833903ce205429b43c5823e1774021411f83ce032c0218339102a0f14033882d025211cc2b285290fc6047c5c5862f13dd0f160f380cb0392010c19c8815078a20b409484730aca3ffc295852901da115c157844522a2454c28581611f2514de3d784c58be22e2a0f3c04303ce14dc18bc2eb098a2f5c18b44c5878a16542628aa48a6f1b2c2ca41e7819616541e2882d0d96072440a824900b601840f38cf3143214da0f3c595078a1b2c17582491692079a2eec2b71246010c25782f917ad0bae17582f914e116f607590dc8b2b010c15b83c5059d12be4dc834b15c50f3619e917c878b019c06542b78196010c11cc3390471079e5568a5714f22a9c7e981e7056d0c4e1a589a2847307240788c1a823f2acc1a48a668197436c08f8043067220540658a9d04722a8c5498937037a15443d78bcd15422e2c23e868d223508e60658a9d023e16d42d98043102a08e44d48345150a2a4c49b85510aba156c5e68aa105e211f45b14239819612ba0b5c62f1715047630d895881972f340658aad019616f45eb40cb823e15440218339102a2f3406587af1716176c08e83c50be20c2a08ecbd71286216456d40cb8086032c4918239179a032c0218923079a0c4c2ee8249078a047442b830a81972f340b585950196130431540cb823e) (ReplayFast.packedGroup 6 0x9341aa8233015a1f5c09582c5170208fc11b84b70982287211bc30919e6010c25b869d04ce29e409041e18612047c150833900c6017407a80ed0086051c0f0824d09ba031c11b845d096a18d222ec33900ba03c425c8407131e287c4b4845c846f03c467984b50bd10786184811f054203b4031805d01ea010c12684dd01e2010c0768147061212d402e8063023e031c23282a101ea07840d682c5143d078620d8cf30bd20ce40f085f7212a498c6048a3b12e608dc3f044658086093411980ad061203d407680f11702091c0d6896908c9137611980ad09ba0d741de822117b206b2132c2650aa61bbc3de861c8bd342544b745cb9c8a08347b1411f823e0c2a0f0c19b05aa08ec355908e829f2b0454a8a631849047e07a80ed023e018c02e82350612053c157411f80c6017407a80f103de0c2c021824d01da0c2408f80c70bd1047e07680f503c2051c1848043049a03d407685cb023e3e9433485e9a54a091a08fc2d7022e047c56245cb861233cc021839907aa1584607459589fe40c43f742cd93aa25bc16644dd846602b41ae83bd066e06b433882c1048d123e6d5820d1bf506be0d782548573018c0f741eb808609320f0c6f9055d073637c81ea828f07840a3830907a22b2c027824d04aa08cc07880ed01ea018c83b80ad0cce3d140e68407057208ec04a8c1c85732b2c12a80f1080e013c184824d01da03d425b90770cce19943348699091e1a0411980ad01c2136c185828307460b5c12382c105760a2c198802b020229d44e082630812137421684e912b21c0415c86050aa61d6a26ec74d0dce124649c81e2839b013c1848147049a095407680f500c6078483b8669046602b41d182d7039a091c0a78594839b013c1848147049a0954076806303c241dc33286690d320f4411980ad06160e8c16b8777039a057c8fc875f076e1b54439448f846602b4232835d165206b411081d887c718ec26e41e1828e0c24565804f049a095411980f101da03d403180ad03c20f8c203848f048e025481381d9129d123e11980ad0cea124460e813305150f8e0f08147049a08cc056825500c603d407680f106160c241e88acb009e090c4b482c10576153c0d68407012600ac080826307ce119495283e3150e17a40eb43e38d3a0f8c2f981d683c3172c2478147049a095403180f501da03c4185830907a22b2c02781e1046602b40638247029e4b1a0f0c1ef049a08cc056830b05060c2416b867b0922091c0a786f703b208840f046f7846602b40d6911302be493c365d19d083919ee09986070da1172e2478147049a08cc056825501ea03b41858309058206b43eb92a50be2018c0278233015a057c263448f86160c241d182d70542123c2cac3a70ebd12464ba926c891f051c1268233015a095403180f501da0c24027824312d20b040d68465943e0ef20a7c2bd0df22c740d6414788ca12cc2328147009e010c034803906160c241e88acb05ae092c2ce8811029e101c5fb8b67091e12441348bf317c51246021824b0b3a409c123819d032a060c5628e3f10ee4af2247cacb009e010c034803907a2101c38b830b06124a942a78bdb249e0f9c2f985eb03ad053e1e884650086092c2ce8811028e013c034803906160c2456583390542130424686810cca101c1eb814f074e17bc22ece3f2531053e43e89ed0672092c18482d7048208ec5758953029e115c219845d0f962a6c2488aa288cb11940a3867a891b010c0d74147828e119634d804307a206be846824a828f06bc1858309028e2b2c0218933009e01a401c8bdb0e2e17cc2f58407095226f418ac3b904930f9c0eb414787a206bc021824b0b3a204409f830b05060c2456582d70982051c95282af145a09a41db85b70d0209244ac8993057211f45eb89d3163e235a124c6f71589051e0d784c110fa013c0218acb08ae10cc25483d1049616744088069007204fc18483a305ae0ce41ae8315181e14042e784851fee493c340841d07ae051c5f1811b0bde09242ca8a9c84932f5c26f87790d921d74881846512bd051e16b8aeb029e11742f7824917ae051c54c431586160a8419c84330086092c18482d7076e0e9c1208aeb080e053c1eb845d062a2f5c46b8473884a2a5a22eca9d091e1c74389848d15a90c5618a845d08fa245a22ec8b3084a257218ac48f0e3a1c4c246891308fa25020f0c96f03c108560cd8986835f06bc18483a305ae11447d9875e83c31b2c961417f82fe05e40d641af8086092c2ce804f00d200e409f893306160c241e88acb05ae06bc10a831503460af41628133048e0abc3b981e10672287c4b7845c862b010c0e78acb08ae092c2ce813f12660f4413683150ee604842268499083a12ac0d6823d1492254c8db868112de218c239845c862b11a440886d0842b0c2c184824115d64a944b48a1f0fb506be125830b061206bc0c981a3058204cc86e82472352248a0d7c4ad0986115c125830b06122a140d7826d124506be18482d7076e11a41d38bc517c6095c10a8183035e23cc4a48a7d06e638bc38a88b50e1622145d84215829e0674123821511e625242e58a7d06e638bc38a88b50e160c545a24a85898609049528c1102fe06b224cc49908ad2a0e49987058e0a43ca0bdc1d50fb905d60bd8175035929e65d6830894e719d4592494f929e00aa534c02b0df3)) (q (ReplayFast.packedGroup 6 0x146c7a343dd9f660c1a137c23504de0cbc1bc856286d70dac1ee433f8cde19d433c833e9173279413e484ba12e3e0436a41e1860601620d0c1e103410bbe8308f8107a9084e10982ee908321045b282fd1095061e34b818682cf277421289da822f045c00d801d02cd22de30886151b450bbe4fc8a0905de27ca368c0b90ca91a6652c8f0285b30b645388af705c62bfa1d2c3a50d310bde17b86d0916b2e1c47e8425173122164da88bb084a26ba440c3171101177602187170bb917ee4428a04878b17ec3b6411d823a0f1239dd1390e762f72459c573236917962f28b4e915b068c5c04885884a27fa43ec0d9035921de7e08fa290e70254444486395762ad421288da909f06cc45b4683945612a44c2446b88ae11ac34140b1892602c206fc08f01bd0bde42782f7128d213e45982f91171212e420895c8887110c22b47638ec6288c50782ef147121168538eb08fdb3b843068ee48fc31a6c0d747d798824aca3dec043096e12cc05a47b38d3642321fbc3f71d0909a657782688f5304a467992cd040d1dfe4638a31084a28d23b9c77f119d1d8e1758b5305e62bfa109c2eb042629923afc225048d1d366218eca8e1f2ad48ba87a90d151c2e1cc8abc887f14840f18573087d137656d84dd11c91c1684b81468e03107c06d908a8dff3bb472f90051aed1bde8388a948ddf10f40eb46d58b4e037412346d1915a233c17d88c48d3342dc0eb468388ae11a4368467ba4fa2dd2331c23b028d18d620e81468c0b08ec5e740d1828e095406882468c03425c12745e98a32147c77e4563833a091a2a6c6f90501059e0b3802089bb1094563449b8dfe35fa14dc29b1d6d121e260891a88cb16b477c4461850a0a5c755445d811208fc92d43f7851e3bba1aac33121090d3602188ea86633ecc7c0846d08de15348ef42b98466051a145c5430ac509a675c829b1df5093637c827e8497167c20c41eb83d60cc211cc37117d6115c607802b13320a2a0f5c33304421eca0ecc501181d047608e8b55069a273a02cc059029f0dc40a3c1eb049504be1468e8e814f38e41068f4080b3029c03892c5008603b4126856706120c2c097813319e632945658059083a1d8c8fb81d707ce2a92097c30b0612029c0388043049a03d407680f1090e4694962812f067227b41508147096a0ae41aa83532202425c0a7803b00561fb41c24147867201c4021824d01e2121c8d281d9028e283406985010599051e84b8845029e440425b814683b301c4021824d01ea03b424391a5258a00ec015866303b20e148ec832108b9053e4228bfa825f029c944830b0612029c0388043049a03d407680f1234a0b5c097814f141a034c842824709fe409c86e826916860fec2599101047104be0388043049a010c09784b70966051a097d0970c1604ba1f1d02708390b3660787728573031c5f280d3210a47fc8f84059829e2f940388043049a03b48d2908700b213fc5f1917884db101c24d884a846f04f4533414f92ea31a20a3cb7b16f225945a58b710d062dec5a5834b13b1047e5a9855316a104761a4834713bd045e1f183c8814f047c053804306120c2c151814f028e047c053804304960c241858cf30506167484b893307aa16d422d811d022e12cc25183f713ee08da08bc04304960b5c1848cf3212e118418582a30086092c4f683d50ab6157438b81d70f8a176c08b411d80862a0a08bc3d50aa20c24679830b05060b5c260887d022e056c08e870e829f263c01d8bf7232601a2053c11f028e095407880f500ba27b415c80a708aa0c2418582a30eee0e9c12689ed046a018c02e80f501da03c416b83d5106214a47f789e92226307408d80950442101c16684b513ee053a053c25501da029c126826d24ee091a136c147023e093418481ff1fde11541ea40a784aa03b408f89ed046a0c2c0a3824d014e091c41a83d50a5a17ac1bc40a7828e0954078811f13da03d402e830906160ae4126811705ae07fc7f783d5073217c405342619d220a346f14217842e390a08fc11f0615078614d926e823f051c08f8cf30611047e08f824b03c209842d985b50aba156c184811f0e2e17a47d284b703260654232826d09ba091c0eb857d086e0afc25a835d055d17a60f082610b6616d42ae855b07a60c2408f813f0e2e119426e855105ae048421b85f70c020afc15783390bd2213c1aa887d119517a6491835c89bb09a4178866f13d2088c92a87ee88cb1c5c161824105824a941788a1f08bb05fc1ae4261823e092c08f89330e0a07845b38bf704c216740a390970612047c09f89330e2e0b5c22e803b00d2076406c804d17c6091c813909508c325bc3f1445d828e0f5211bc237133d0b1671782c5041a3dbc7b38f6d1b36392470042c59c9a391c7258dad1c92358a11bcc431e6a36343fb8f4283cf118471641e184aa047e08f830a82bf0834728411f828e0c246798309023e078419c806300ba03d40768043028e09341199097015a08dc0f38fa102be06b416082470ce2031c87c8b29094e287211bc043049a08cc05683090542018c02e80f501da08dc7d0815f035a0b041238671018e43e42568b28846f010c126830900c6017407a80ed0982137425a884e83cf078407a80ed0086051c1ff83d50ac22fac607415f82be079a0f0c30b01da051c08f833900c603c4021830903c2) (ReplayFast.packedGroup 6 0x19e41e38bed088e453427b84fd0eb20772223c3ff03b909ce139830300ce178432880c70c9612fc8a684f509f2053c4eb42738086019c145844f07ba09ca145c52b051509ce0338455026e010c13983070a2e16a41ad863d096a12fc2238787133631522d4c1c901da110c33f451780ce2072139c06700c205240e480430a2e0dbc15f8273097e287c8a684f9238a19ac5f685a884e707540e4835b14be09cc066867e8a2f052492e81c9231221ea282d1530899135600b88031032207c3b5882489570ef4235c66b028d1116033806103921114066850b1f2627cc0b087e90e82107426a444790e2240c7b78e01208e3aa20b2c165088d11360ea84472381112e11a81eb028d111e0e484490f92142a145c28b0c59110e0b08622877f3c4c79485051b0d0a7680b8cbb053a232a1acca33172a154c5cb429d8c06421c02783e703b908e633880d0844b1b24844422383460424055417f8362213a053c0a70e2e115c0bf8697097e12ac22384c30caa0c2c183836f08960d5c0a385170b3a10dc2428a3f0c0e113411187e482ff029c18584570e2e0c1c1b78127053a33cc2258147044a0d840bf80652595089638b83bf0cb6174c23583d12082187c22189c708ae2d9c032814b259600ac11c8225092d0a76053830b060e049c1b784570e2e112c0a3863906c20d640bc84ad02fe470411e8241053a23f231cc0a706160c1c1b784570ba618e493d91c112be3ee415f84371445174e02f85d28c73029c225813d028e1674183836f0616196c16b87170c72156c2da848503ae1f1436c88808c730c1c1b7830b08ae2fdc1ea8a230df601940a590450d3e2fac47145d38982071403285d303dd17761b889608897157429744478f5e2d9a220c54b07950dc64e78a70814f1c5c4e8830308ae0dc426081c5014e156c2ae82ef00be01942e990dd22a211044e3861f0bba28c2220c9d106e2130405383d10cb60b5c0a3853b02ab2aec55f8ab708ee1f8a053c9d106e212b40e284c3098205a422b84330606196c09b82830b560b5c38b866d028e0bbc02f806513b616748468955126a4374340802b067203dc2228563014e13641ba871d0e262ae45608a8902aa40da1b8c9d108ae0c0c38b8371097e12a4220855b0aba111c150835d00be01941de8a4b00e6112c84a444793a20c0c22b8371095211042ae855b0e2e111c4e383d100be01948758bff0056101c0448226888f0dc44af82ae88831c5c1ea866d028e0bbc0a5805f00ca16744aa90f3005642542228101082e26f21b8c9d108ae0c0c38b84410542145c2ae8371138e17740a7814705de25721b8c9d108ae110428b855d0ab60c0c32d871700be01942238697028e0dc42ce8a1f090a2e3a223c4470c7226541ae889d03ad145e32d8bf70cda051c0a5814900ca167450f887c8883274422b865b0e2e288c2ad855d0a2e110426386970da1145e4e884570606196c38b814b0292017c03282af0a2e1ed48a986db108e21f43e34a238cb62d9c33681471716288a518c02b0af2051a516cac1135a2a543b58ab892bb017c032895c9447052c0a4806510fb1f6c4ca887c942b00cc615444b92c60254225802a9427365c6fe816f1e3124d60e28934898b008c22284c492832b7456488e68f7f49ec44640af8e2e00ac3df80ae911b250444648c19182284c2128a14943b29945eb8a6c814f029c1f08dad12023802053c0a7226e37c24aec02b12ab008c04685e288e711cc54e46db88ae12ac3da927b089918e631c84c68ba7052c04c86db13b50cfe4aa895c834b0cfc2e981a4941f277c14d8a7091bb3c9c78e90131bcd04ee09d8fa28f7f1f74084475f91ba1efa30fc33f0c3d00665b5801881971994065457981aa1d7a122c5790489221e38b8043110d214638b804310a1273600d8bfc8a1f0db44e642718a1e09c2113c675044d13262bc84c88fab1f5457a49f38392313a065c67101951036206910093db0b5c52348e38b4e0eec48b48dd85f64a2a1ddc3bb128d1a8647188dd0d422382462c19b034623124f4d1651e05145e22b927b22a64544055851700551b2e36586d4833f169c06e819e848b091490c49db82920194454493580be07ba486c9db126a24324f2c06500be00aa19fc667067d04ee018813a85370a6c14b8c3293bf485c4ef922e85370a6c61949df8c2218547b149dd98863ac24edc29505260a5c6f647ed8fda3b7a476c2f905ce23b24ecc6f904f1274e2138ba493a3078418449cf963211dc58b45a39f32106c2d183c893830134367499f9e2a3c5c3068f1a87f7008c084844907f526660ce87590835036e20e8a1901b5167e2cf8f98932710cc3b54987889e25ce236846f0cce47b24b2c033005e35624afd27b1459207600b881c91fb23f41834959a31a14048c84953820a00aa3e3c717011a26243e3494f833a107c5e345d38ba611b24a3c0ab083d25061b68278922f00ac0558b0e88bf2dd45bb8b79169628bc22f8b6e80331c5c63f8018922715d4875477189a20304606877084c3098414c82891b7d082615d820891fb27a437d40db8836106406d92a0830706740ca8182833f0cac0cf81ac918f231c51b8429146923ae0d089030f0e3d6a055c0d701550d0658089d106822cf237dc6fb060d232e19f8470918b025c09845318a6a14c2195c1ad065609322b1ca510a4a))) (q (q (ReplayFast.packedGroup 6 0x27f455d92bf0e1d03460b0813500b62904078804300b2034477c8ee91af23b2476a8a2b0c55058609a805b0b2d04d602d8a4101e2101c18984a904e6058402e814f00b6290407a80ed008615844188b9107fa06b40118135097e12cc607852920a62cac14181e1063a17bc621835684e7016c021833282c333cc18984a9130a1304021883107fa01d41b6845109660cc402d8a4101e21544070805905ca0cbc0b0830d22a20aac486827282c30dbc6e58eb11ae2396c0168160865f376475e8d7d02de0cba1b7c51f071e1c8c3968f970d720dbc72c8d6516e636c21b7c573043d0cc625f898500b6290407880e106c20164172828318860cc4766436d808620c4414805b148211b42ba852908ad0d5e7bd91e91e710cce8d2855f07f90cc66b884151cb50cbe76683911af90c8619890b308d90c762f78a6a862703b4021841f19f205ec41a80ed083e018c07a805d0cfa016c520804310522fc2182c05b00b10b0e3868868857b1da447d42b78a4a149c76742918522416a14ecaaf11b210a4556428b802a00740364223833a088a13ec3c10c3d080e161820284f3199c2ec422d8afa08b2139ca7114da24c41e28a6083fb2c448218afe83f72afc02d8abb12762a544ad8ab683d30af403081ac8393093416a4165a2b62a8a0abc53503f50486234854b0b9e182208fc123029903367ee8392818f0f8c425409190ea3abc1468e0880cf149c7fe406181220c9c8d4824c80b7019c40e80c7019a13040e4814d096e03b402d80612036019c0218125024e051c0b2845e819b052406381c901da053c0d68147019a055a063c0f1018d045e14c8c4281a70adc18940c781da031c0e48fe7018e072480d806700c2031c02d8117046a0724021814f028e2eec0b280d312160aa40e686651f4a07f2069c0c70392016c0308117046a2eec011812124d6019c0a3816501a6010c0a681e920ee199408f41e9804649ac552819b0466010c07084bf080e12a44c2832f03d2182c2744121818e072480d80c7022e0ac403380c700b607240308117029e034c5f5804308ae04847df811f8896159c44d811f14ba295a08fc5671206461c75d411781da045c0e4867f018e047c25a835d029a12cc25a80610392010c0a390770466279c33484a3015a212c19980d083fb159c52e882d0c163d6a0f7ca2906c1047e033805b022e031c06981c9008603b40a781470cfe3e4c0d68233024602b42858165023e117a0b2c5a3012a212a08fc40707d21f0c30585671dd2047c7754119841638ea08bc0c703360462066c2330159031e06384b31071031e063804300ce159a063c0c7046a0524066830302ca0c0c1b780670292034c0e4804301da051c0d68645088611441ee81ef0d3a131c5768117080e425c5c841ef86de179c2f685110c9a12fc323826717ca26744e589ef172505961b7823500ce034c02184570ac61114226813d12061e1c7008f231b363aa407c8c4c819b053c18380c7019a08d402185f10d3a17cc2f5806700c2016c0a480d3039203b40a381ad0c8a0de42218451098e0a7408b8407204e16544a740cd846a01840a480d303920abc22b87b524f60a042829153019a110c7c940c780c205240e480c706060dbc0768147035a20040ae40c78292034c0f78307054e115c06384c706ba0db40b240c7854e031c328864b060a053c0a480d30392010c076814701a22fac0d68817163507be030805b02920b5c0698307054e115c25f84a908661354255411f823e28ca0bdc0430acd05860b7902282130fc42634105820a04220aec357064205740b0831d03fa4762084c093093e225a069c0f10392034c084806700c2016c0f78455029a130425b8123024e453427c84fd114205ec1a8920682f70724033817a821303c4033810904e6034c22a82ad229a13e427a8043051607247ff814d2062048c1408c79028e0344425866920ee272c4ef8abe84e7019c084914d09fa13e4021828b00c2034c22a81c91776008c13c84b51f4a0d84332890d029a29c40cd8127130209f4139427981a6072403080670212453427e8bbb09f211540bdc023029a04a4093827d14ce0d9c43841098086019c145806100b6034c22a81c909660ffc25f814d034604a42d181090562140c15691e30e0504260938129024604240ea82790e060c6c48687ad141d0426416810912061eb47ad410988c23a1a069c06100b60524069810902f611aa084c0610392034c03381490982453427e8157089e042406683bf829e06b20bac14f02e90d661fa870286670494244877709fe0fd44e6411f823e1f2c1ac42c59ec63d648098dfa84e704f4199918683bb1b6450e40d383ba019c0a4845504e60c0c15780d3229a13e4030805b039203b40a3814f0cd625c40e640d388aa0abc18182350086019c145844f0292072409b83ff096612fc1ce84050d3a0a7406980ed028e053c33586f9088625c426983050cea1f541df82c521d909ce0ee82350086019c145844f00c2016c22a81c907ba09cc25a84bf229a13d427b83c9060e03b433f8999139623aa139c4550086019c1459189089e0f740ee823500c2016c0e480e1060e03c4076867f08860c5c1e3914d09ee13e43ac8272878f113c22a813709660efe41688dc84e7093409e8903077d0776033844f00c2016c0a481c904e6405c65d86670cde) (ReplayFast.packedGroup 6 0x12cc56089fd152a2af455f834b239d057617780f101720d1c031805d01da03d40e891270402081c425815d073209ca0aec50104663e9425a8665039a07ac15483171ade396475e8e7f200902e689381d100b603d4076805d00c602e43028f8102ba12dc25a907706ba0ef433282ef1646261c487415d81a202e402e82011f02181442584b104e502e689381d101ea03b402e80630086051c3bb80b902ba066c16381330a4612dc26081fa8173051c0ff80430eee017494e81d100c6034405c86670cca0e241d484b5097e0f940cd809305a207ec2c091f924463eca1f2c04300c601740e8877701720ea407a9127097e12d407681ad026607ea1d4c665077a1a7425b8be88173051c0ff805d253a449c0e880d1075247e405c826705924a3a1d4c14703fe010c3bb80f100ba03d494e912703a203b403180d1077a06b41d488ad059615dc8fc81d70bd60ab20aec1ad0fba05721bcc2070a0215321a3c05b10b90d060eb83790af1029625980a4840719bc333831904050cf633382bf11190cee1a0833d13920cec4e1433d867a0d1c57d43e3834600e445443c7808a23cc17c8948878b008c00982210bc50f064568a7305a50eae18283ab01a239da1d5ce5d1b6a0eac737805b0a36084442f86df0d462b2c739853322e639d21d5c05b0756016472e43ab81a239dc10890a6874705bc05d436d83c240c207ec28d01f90cbe19780331b8d01ae02783cf00d50cbe1978e1706da3ab429a820d0a363a9c75785ad08e90dbe06883d120d50db61b68dc7065e385c06883d112da1d9c83583a71d3a00e429391351ada1cb4373838b1d1a3abc82f8283060d0db66e383911d5e3a7c290836f1d1a010c2d580331d4e0cbc70b862d1d3a0e5c39187270e5e3f6463e8bd11d42102452c836d0ad6230c1fe436f8a420cbc70b8033041629bc372872b0c5a0dba1c8c0d104a90e2e1058a6e868b01346a3432f865e3ab40a3823b1cae09041198c95068a3abc290804d01a219840578e9d1ada21dc688436fa00e3a721a2c3451ada0cbc756804d00720dbc03683d318863a721a2c32f1d5a051c11d8e57046641847e2896d0c5a3a7405e8eae865f051c11d8e57048208cc64a8eaf068a02bc1978d6c815f01340e880390b7e03c40a4814b066602bc4a981ac868b0dbc156834486df3a3414a8dc6868b3a341a28eaa865f34447cb8797065d0db67578c95011a3f3c72b43578a3621948f243458c2a29c2037c13d188501b6036805b00dd0cce47889328663135c02c432f83323a9a051c07b0dea1acc7ec89c501460d1443c4035806a00c46ad431d9aea3b742d68ae91f450bf632b84c517810af6326864708b61bba155c02f18963ec2124c3990b360edc1ea8419173615742ad8248845b034c4c0417b82f60aaa0e4c043014d06361ef81c882c3016c12a40bb831a246402d825502c202ec4cb4161831a246432d8160817708b44d4818d1232016c45d82bd136a1a5428687fd017626bc4dc89b505fa26ac2d789b0845b08b44d44313825a019405542fd88ee26a44cb8435045b0be44dc4161808605820c6c9ab057a26d411689b9062626c40c6831d00860d8c955418d9372265c17e82bd136a1a3419781bd09c61de43dc818d136e154c30e865d0b61063615e89b513721a3419781bd09c61dec35d899705fa010c45d818d21550c4e4cb82fd057a26d4346832f214a265c17e82bd136a1a34116831d008626dc2a9842306250cbe15e89b508fa26e218ec2bd02c308b44d5816111090c4e3ad89af07461e42155c3b70a2620bc20f422d935626e4116831300b60c744db865b110a26d44d782ab11750c761168669063a3fb44da431d937208b418989af00b622ec21382aa862719d48738312845b246411682bd896626b2116c9b9136a11f415e89b70b3608b44d742bd863a22ec21482ab05790c760de8043136e26e44cb847d063a25d44d7431d8d22108c833868a862726c4204859b136e0c4c4da831d085222ec02d89191372265c2fc855305fa1db218ec9b7137217e423b82bd1176016c48c91750ef2265c3dc855305fa1872189c669062641dc45d43138b36169c379417b876e05ea15ec2bd037226bc2d389a1215e45d215ec919245a26d448c89af0b4e268433a81c11356439c4d88477215e14e2155c1c101820af423e82ab12310af629c87810e3e26a45d7899685571a342c7867508ee26c487583a3082508b602188bb0d1a2c7a0bdc6690cea47ba0b0c9b502f605844db8691085222ec02d879106c624641d189b1037a11e426f87790eba119c4dc417b873226b20b0c9b5008626ac44281611232166c4d6822d07a233e420c83d707ca0f9c0bd89b2845b0f541db8997137226c402188bb038211dc8a387810e3e2ebc4d4417b8b36010c45d81c1100a156c2ae89b903ae01941e889470c52107c29d89b1243211dc3e89147134e0af43ba4161808622144d589b5132e05844d8924d076e494c4dc89a107aa2694346847d0aa21f4a0b0c997008622ec0b083d50aa226e434683aa82c3265c1d186b51371051623e81bd0716051209ac22d04cd034606883d102f503460b0855100b6010c06884f5026a01642c2413582c204d402d82aa81a3058409a805b01a20aae48d89f7096e12d44b98433094628b2068c043165648c4068427380b6010c55f8abd1276)) (q (ReplayFast.packedGroup 6 0xdc6fa909721220e5c5108dae82033824076841d1bee263c6f98527006e03442b88fd7181503b64c78df30a4e00dc6ff90ff1bea03b46fb840b072e1c8c3978f8f18fa455c6d787a51b71003e7048df30a4e37fc6ad80f51b723f3c213800e81eb26ec7d040ed931e37cc06880370a4e0e5c70487271fb203b46dc88c3130903b68198fce818708ec1198d111b7102e6142832e814b29cc84c40a180b6094a04fc255028e1674123409d838a016c38b90cf13c9018e11e814680bb1064122841a802f08446004003860a000a007c02f22c1000e05c834700b603c406880031596003c76c8ef91c5235f477e86930a363ec436e872f0eaa11640528926801f016c0018acb001e02e41a380f101ea03b402e806301a2027400b8e851d1238440508e82802f0274070809f01c204041bf80c300f6046c71385ad0a2a14cc0d3802f002e0974482411b80f60dfc023802f02a20e0412d890482033b5c70e85ad0a2a14d410691591665030e070811b0186389c7058e250b5a074c1918e1f012a00ac0808da71c460a34192411b81c202847318ef703a6295c655815120be01d436e802b0e5e04044498ef28143083480f409f9c423bac7698515008e4a541d4802f137e14c4599807d08221e3204ecd771ae635ec2d6815c800702e41a380f101a2000c6bd8d771afa35746b880798b5a240203bd0971111005e2b9885b1f9d000e0788347001e02e407a80ed00ba018c06880e1002e0274001807500fa01e403b809f0bd20e5c39686b9014204c4031805d01e20d1c00781d302d2034408d82a902861eec81680d31eed050e813840706763ad208dc347028a03442f480b9001e018c0e9805d005643bc02d80f1109203d407681d10c7a046c8138ee3063a3b8208dc3390f7646cc0d681cd0362046c0c7871d06e624dc532810d0285074619c806300ba03b407a834703a605140b4884906ba1eec0e881ad06ca41e438a81b502361ab20e8c347017203441b08283186e1d3411c89f8836306c40da8936839b0da41b28a76826303d407680d101e2005c04e800301c217a41cb872d0d7202843938fd90e4a1a8c37381df18861a4c2c48c0b09da04c20a2d15f194104c602d804301c2214c52b8be10aaa136c5298618813f02e4007806301a2017407680f501e20d1c00b81d3013a01d401580031d9a3a047658e1b03b604046e58ec70b8a30041468b3304ea29ac3ab86e4813b03840e68ec51d9a3b2c0e8809d013e1ac435c87450f4210bc2188c612002102426d8ec30ad621cc139401781c2005c0e68ec51d9a396c76581990f3e1adc04f809d805a372a00bc84900860384001807500fa01e403b807b18da397c7318e0b18d60eac72d8e650a3214d41cb876f0b5a1a94455872517c22f0c2b5856f0ada005c35181b708122f1c0158555035a43bc346811b02622ce47de400f81720d1c02d80f101ea03b402e806301a203840ea800f159602741b1814500ea00ac37c8bef00f631b20a2c14503a207346bd8d770b5a35f20e8cec51d9a16b476541cd8bd243920a2cf45028a35ec6ae89011ae105168728c0105a1027600783470172017403181d10c6a075402d80ed01ea053c37c802b00ea2b2c078840701a202741e5819b0a02025c0a2824d050603840fd81cc83a3018c0ea805d00b603b407a8347029e1be4015800f159603c420380b914360edc04e88c500ea053c07880f501da03444fe814513b20a0c0fd8692828b08840a3409d83aa06b43dd809d14361104169409d8a9a454428085d108e20f2a007c1d101720d1c07880f501da017403180d101c2003c1ab8d76801f03b407a836301e20344070800f1dd6389c76b8efd1dc231f41a18748801f016c07680f506c649a407880d101c20d7c76c8eed1c523b8c1bf804700fa31f420583430e6e1ccc3978929005e1ae4373800f0e8e1e2c375809d0f36042c21681450ab10d7e07680f506c60344070835f1dba01f41d4d295005e4514599435f81da03d41b180f101a203841a1835e86c707548af809514d10d7e28a802f1666407c62d8ed086af07546bd8d7317de35f46ae85ad0df2247401580951ae90d0e0ea8c5310c21be40158075012a1a4c017809f0d5e1ae439787a10686389c76b8c7d1dc10d0e1068c611c3d0cd6141835f12190b4676592871cb509d6017820d149909964868a7083a302e41a380f101a203840e892951aee3bac9438e5e847316b43d841d180b6018c02e80ed01ea03c405c81d104720a0c0ea814f0df200ac132827511722e6c48742758172286c13a8043157a0d1c068805b13ee119477b427581a212c2132c1d524ba024c8e284f9078108e614181d50086053c37c823904ea1eec132427585060cd4132c979121907461a380f103aa02e407a80ed00ba018c06880e103a21be40158075039a12c40fdc0e114f627f20e8c0c319562fbc3f88c6c839b3bf40d38d7c82bb21841ab8d528173010c3bb80b900b603c402e80f5253a449c1a380ed00c60344070815d039a07ec0e88acb10663ae47308d791dee3be403d802f0a4215cc0d388a30686430a0e8c40703a23f142f78265208a0f520e8c1d10df20b1c43f802a84cb074420f83e907ce153c13a800b03ad07ee02d8347039a017494e81e5008609cc4fe8abd157e246c1b18c3504c9073605c834701a212d425b80430176) (ReplayFast.packedGroup 6 0xfbe00083ae83633e2c378417b8a4a06c20acc4d116ae132c5ad84cf16b205ec5a5409d9306056404e43eb82523f0a1f2c68f0c2e096a147c47311ad06d60da800f051a0cba0dac28f106d06ce05d81b50366235a08cc3e52529005e600801702310f9610582111c810f8e10582111c9d053e0a788cc86f3053c1bc4333829e0cca1e6c14f07c50af60a782bc831b053c0c640af829e02ba0f4c14f03d101860a78060833f053c0cf40b1829e02c21e5c14f124909360a7824c8783053c37c43bb829e15da1d5c14f09910ea60a78484874b053c59740eb829e03aa010c14f00410e160a784f08707053c277408d829e02321c0c14f09250da60a7845a86cb053c4b54363829e10f21afc14f086d0d5e0a78384869b053c1c14267829e099a121c243257106ee14b800e80ff06ec03f416581760f340b243478b2e142449f43439396010c47b4341829e0ccc938433f8a3614c2079c14f038a03ca19ec1271f850c9601888b2847300ec11c4315862a167a144c2891fd1017684b81f100b90c762cd90970e01080e1018de900de263c6ee420380de37741928deb0406378c1ff84051bc2355463087971f1e1d9c18e9194840701bc6ee83250ece378c6f38deb0b5a01bc6ee85211bbe14cc10185550583183422a800e840737ac2d685210f1e3f641018fcf1b65080e0a7878f1fb201bc6ee803b040637241928deb046a0cf4106808d1b5208ec026908f224a00ac63084ff0d560aec16083fb1bc10cf61928deb203e43a46aa4203864a37ac108901f1aaa080c8748db2840737ac1088f950f1e3f640cc41458a423f3a037cdeb028a01bc6f48de3040635547c687271fb206643318db2840701bc6f48deb1bc616b40a2804d0a3e44d43938fd91f9e03a46d9406f9bd605140268b7f1b6615cc01b8c43236a1f6414185ab0c7a414c486889500dd05166d481451bbe14f46f5851f06fa44d439187270e5e3f645e884091bc631f46f08de70406224c7d08de51b6615cc3fc87831886177c228800e840705146ef8da9226a1c8c397853d008e0ecc22c838d0406257c0374203828a377c6d491350e461cbc6f3889308a237920a2cde3006e36a46f59007028a01e46f441458e5a1b9c3918f8f1b520c946f5896d0a860f4487f8071051641ac094840900723554853919520be082c6f082831b92105c0a5814520da01ba0a2c14f028a06ac21b8566826b053c5bf823b0036080c09a433b92ee05ac4a6432b881e1cea192cde3000603446f480431bd60c8e2d68aae863b102c6ef42d18ebe0cfc4be410f81f2043a161c477228d09d6063814684e70e640e4425d9b1605bc781425b836a45fa08dc5150235094e001806884930c1412a424780b2052c7d2424584b2072211cc04f079e01b2110cbe505a907ee2808ad1040d07d6150895883d7101489441e58576184a0edc51d03621e9a0ead2bf0086218a0e8c2a512f1073604486a683631b8c3d186e500660a7c2dd8757164100960128340835b147c7f1415592ce092200fc01f02a905163398144835719d419e406b807601aa0c2c051030905fe0db817e819719cc06541a781a201c20c7c5a10af1057611a83a482ab00441dd41458baa0caa0a1c2350da1044611a81ea8203248402d88be81db075c1f5849681872c4458687ad084a0d32053ca9d15ba0b0c54540a189664532016c02d16e605bc0068110801f003c0768e06801f029c6f990a7001e08441068ddb1b5e030c05080588187029c6f981011c12147c0a18d5b072e1c8c7cb80c28287003c2ff4101814e00dc6f940a781da029c01d8e071c1237fc2d6810100da37dc6ff800f009e229c5c18df48203381c0808d5b014e382420085ad001e2dda098c8ff094e3fca08dc5ad081631840a1879882033824703803b020208346d7804d014e01b2080ce071bfe00d62d6851b1666285c36f84ed07dd003e02180ed1c0e00d4027804d1bea36bc007820d023500d605380351bea04c40074035806a010c0808df30237046c6ff4101a14e00d60768e070a36010c2d58c3d042208343b38ddb1b5e37cc7fa854f08fe06146dc80af006a3822007cdf301da381c28d85ab001e04048b8400f81da381c6f9820d1b5e013489a872d0e4e1ae47ec80a700da051401c84091bfe102c22b800f1bed05166f980ed1c0e44d439285ab0a3638146ff81438a661cc43518745075a155423b842a826300ec036411b81da381c28d811b0ece37d41bf85330262356c2008e091bee15c47ca840b03561e2a098c0ed1c0e37d480f8e088237382408d87671be9046e05380ed1c0e407c4458d5a814f029c6f983cf1bea38146ff80ed1c0e046c6ed82110c2a051c84b8a45081637dc1ff8a428237000c12a811b0f163e1c0538df3079e37d40768e07028e08cc09881f51b5d04c60538df305ae04c208dc0ed1c0e029c6f98003023608441068ddb1b5e0954098c03b0006013403483cf12d243ac32d81470732425c0aa411b81da381c0538df3079e37d4001851b206645c2080cc6f0f25029e0768e07214e08446ed838d0006029c12a40358ae600d460540ed931e37cc704811b06de00e46ad80ed1b5e424423f8233017a36e2076c1e501a2046c1e8807112da03b408084172576263c6f98c3d214e310c10582831bb6052c7c982550b6a20ac183411b81da10244c78df30a4e)))) (q (q (q (ReplayFast.packedGroup 6 0x422c95085b683cf024c1df40ef847a2622008c01b002203bc078873506ad076e54f804311ad068650c8549083d065e8ca8f12804f1154132830504ca080c19a8197004e27040d082470efe38d47178569089e18340ed41a1840606844cf81e685970aec1654027873209941018335032e00ec11a824710c63c6c0d0899f004e079c748804d05760b2c0c94247848e1a6c1244265866a065c22a8264870706740ca8b8507090cd619a83cf0e09076e7918f291e3e076c7954335866a0e74552436380860a2219ac03b07420ffc01d88a700d90c762998a5484cb0ac413240b1880a02c2165c05f02960804120814f01660de2160cf1704223ada132c98104c9079e0f38f1684970f9c12542698b4a1e12129c25307a6360401b8527072216ac6c490070e5a1c9c3738fd91f9e359c3d28d6f1abe0e2c101425384a61d8c6b742538506263c6218d80840f406c416419b828224520c9c25300d903161cc82ee817b031481e91348167017c03287ba80a71b5402940a18d9608ec425407998b20ab4538400b9dd202f477b800b00f23b22005c2070076064c00584050165002e0cd803b032602f477b8ee9001635e477c8269079e3b5480f892d009a0282134d14d09661e72050c0a100d1081e0c989330036081c050c3990142196c774819b03a9081e0c986ce8337028401d81930e2e002c2cd82070336006c011891717ea251a103c0a10b3600ec0c9871700d604fc4a3419b832602842cd803b0e2e08e420f819517750286005819b03263ba4050829c83373ba405e8ef71df216b43854079871a146477c85ad226a01e43938e251fb201347e78e6108fe1724074862e8327000c02180bd1dee3ba41918ef8817b02f44c78ec8817b034412a80371df216ac0c98d79017a16cc2da85ab006e147c1c68fa3236a29ac393857105063f6476f8589204e18f41d2826906363a1a0c9c5b30b6a16ac01b8ef90a3e0344774803906de401c3938fd91f9e3984874838f00ba12ec80387271fb216ac0688717001646d40d6803d0ad63b7c2ad8bdd12c61fac2e782f0817b22cc73040558a8a01541c882070596010c2e080bd0b1a064c0cd807106be263c1e884e5070624cc18e826d123629aa05ec54500aa081c163908b046612242c6823b0b7e069c1e9807d13c60a347408e53017a35a2155c63b06c50a262cd9184845b43a404f4229a29a13d450640b9852e02e20ccc90d056208b4538416d8ee623b40cc41518a8e003a051c5730a4201ec01781e3200a41fc61581510dba1b9437080bf0d0a3e5c35b80a3138a44ec312816d0c861f3c35e80e68333233c47a82df11dd046e29082aa819b3f3c4138d1080fb37440cc8dd71bb201f46e582391b9a03346ea83ff0235066603e898f1b9501f66ec807d0b5a375c2d5839080fb376403e8d53033236c41c682291bae00dc01c836f00ba46d42b585711fe2373a0ccc0371166376203ecdd9071a066403e8c428333376428f81991bae00c404c838d0582369c7d18c43236a1c8c3968727050613b42b885730e5e1b9c7ec8dcf1b62162431e828907a237546e680470762224c20480f51ba50a2629480d100e20a2c441926b1b760a246e4889115490b066ec804d21222dfc11980bd1b6106666ec8f8d0e4e3f640cc8db1071a198c6e580791b4d08a66ec8dcb0b5a145403c91351b4e1c9c7ec8fcf0cc636c208dc11b1b9d03366ea8dd705822afa03ecdcb001e149448681b5019a36c418d90271b9e0e4c03e85710e4e04ec7ec81690b1618f419a40cd9b96003c292890d0ae60334141863d09163f1c0b4898a82570c6c5ee8089169a141c114827f238a093400a812b01d62132168c42505a10b6e02187170bd617cc16d43db832210821dacc0718c10ebe2b98a14875b405c91042859ba23bbc77681db1dcd01fe47288d300fe23820d2c507034906ee14a81ba80af0a145d38056871f022487941e9854607a4527416782ce22f2114c23d04510dae021871705b50006000836a839b0004606418b80021b5a0b1c64f0c92099a0acc8d711c2235446f8c8720e5020e09380f280ff22bc23e88d701061b2403f408391ae1c64920403d8f3a010c30540058a520da40eb40018ffe000402783db0072073400281371959002601c836e800300044034005899e132c5c691348003058c00080050012056469b40098002056400283db0a4e44d40418723026e1cbc1da85bf18bd00060008854800b00041ed84d1099e21543ff88210a3e00e4068838f01061c8c09b872f075e00fc0344001807a062c0e684d1099a133c000843b08720014004400189a2133c3a88f910e621ca41d683af09ce0002004c00909d645ac1d743db82c600f41ed845110190f6e41e81cd25b23e4439483931041073642a84550079032614c80c8836304dc02c418b88a620320acc1b11f5d020e26884cf099612043b087650e5e1ca41f7403d87e220f4410880b02b2215401e8405031620343e087530e9e1cf43d581631a9a1fec0e68181107e020c05b880e83170564227885482b3202c410851d07e220f4266818b0cb200dc1fe880d072e1c8c3968f8f0dce0f6c374880f0ff6100c24a818113c232040ac43fd806e1c821fdc0f100310fc6405882107e22154018851d072e1cb437387a702c50fc61f8844f10190fc63ff81db02c50ed626884cf0769) (ReplayFast.packedGroup 6 0x16c2b285410a86051c05a90970cb60d0c05d80151449027602c80f5054e2a94181906100b6019404e8195045905c62f880f580b2016c38b8529060e03d42e68843057e0dac1a682bc81eb0164183812700b61c5c29488590ab605c457680f482e3194c0b8418b837e070c470417180b214a4183812710b2196c02d871705ae176c2a881710b6a16cc3d7826717b6130c25f85f708a20f44032818b01761774130804507ca23ca0c5c2231f690486090826682e32bb43e6823501e905ae2bd85b506be0b241d2416382e2002a02ac5450912217402a40538a86010c0a38053013d057e1a9816a82a30a9c0b1835a82170e1c3ed897b21350416059814e81eb16d41c24051840201440d0408381062042073c2a30b71037e078838e8197089c5398b8e8193062438e40af81ce1aec0c5409185c607da033c06121e500561b390170cf5003e06f8f4900ce02bc7b88091001e00cc00a8f73034e034409b828b0192013c024804d1e9639441cb815104161c8c1978f010e5e053c3aa889308b23dac2eb84988193024405780151ee6034414581a7026e037c0078f4900ce351c6d28fa302a21cb419786e7019239441058f0101ea0a0c14c81ab1e5a032c1af856681eb019c24840c981be019c7a48091002a3dcc6a38da51f461cb437381a7026e054419788951e0206ec248401581be003c0198f49015e0244106821117be3944780872d068a013402c86e71b4a01b409b80c9002a054479681f5065d037e05780910076263c0368f73009a057a057c0af131e0bb40488a2f015e00ec04880591eca016c25988c705121dfa057d0a71e91024607a8f0100b2000c38b8f6501be394404882cb015e09040a340f585ae041407a805f026e06ec00782d700060f441e98f651ee2019c7a48ae7072a151c82a820b01ee0cbc7b58e510bae42442a284890f52425c4378c0f078d03d60dd80f518863d22082cf730742084450440f580b23c04001806b07a60e847a58f73044a08448c787950dce217c00740df80061c5c09b81490296017c0328f7101be019c7a48151226a0cbc391872f020a3dcc1e880f51e960e04449802b020e3daa082d1350e4a1a8c10685570b5646e206fcf7100060f3c4c78f4b1ee6089410680df0f1640cc2ab40df8e5e3e1c5e8875518fa224c8d8840908b23d547b58233020a037c1df4091801e03d47b980030e2e016409b82cb065e024407c8029001d03d64c783d100ce3d247a58f7101ea394444a832f0362054207acf49226a1cb437386b90e461cbc1be8f651b4a00bc0238bd118fa224c2048f551ed603d473e87432276078c085800e85db0e8450442258a424a8a0e6c1651842034a014c51b005106f655e8a9f09662b6456f8161128a06f40e68acf05f649041128718850f0c544ce41cd850e07342608abc839b2a7c1768a8105c2073456c84b315790bb656f82ed15c202ec54f88690e3a1df42fe82fb15b2128c7d9899315ad0bb617684b515b10bb656f80bb05da1e0438f9241153d0bb623e83d8839b2f5c0e68acf08f20a1e0b08944839b2f5c26d88511322016c0948aaf0f961a841db831320f506de6218f3c836b06d414b828682ab04fc499803b009a00aa080c86923d6420a072c0d7095227f206bc2ed140602ec50281b71416131c0aa8a0101ae420c3b487750586282206bc0bb141627ec08080e1140a0f5c07284290bf6281c5b680d721e64252072c3d70202281434381b709c21dec35d81cd01ca43dc05f89ff083a27c20e6c3d7013242544fd410182aa280450281b7020211e41dd87f282ab055445f800313f505560aa80bf018227c44ff924d13f5055650289fb039a219c80485fb02aa281a0e6c153140a06dc3ba877b0f021da435d9279210610cc1eb8fb313ea0734490888f13fe17ec41143bb8f021c7c43489f8866f0cdc8bb8522828706040a1438986060e221d7c2e50612002a1d2c507171e0eea1d0d10b13da002a195c6970655020e11a808286830844573433f81e20d020cac05b03290cce0788fa684530f3c114419d8ca62f4a030c0f10665007e0ce8060803b007400f422588f60892076c96701d90cd61f18692832b06541e642bd8a520af20c8c20d067d01860c8806085a322c4168874a863f0d841ae831f05590b6e1088dfa850f003c19782870369020e91a85e70b2101a604180690742196c4c38597124e002a041c98f00d21a6c1d285b7211a4ae408c40698e7e0e940348a4308aa277a034c3a117ee0e940218119138200ec026806921d60e6c16d88110106215c005837110a62bc448f4083874a00ec0218119009a01a45c285ab110e0b6c4088283066a198c1f88083127e3bb403e83af1cbd0fc63318043009a01a45fb835d05062bcc0a380b5127e08cc37f433588aa0ac216dc2db074a16cc2ce8599211e046216dc3a50b66290c4ef82db066a214c50843a58e7e010c3f0804307050d1e1a388568743010c3b343838ece00ec1d088c912920e0c7da43a18ece00ec1d08bf7074a0ec40ea43ef9dae183476d43b1970a3ed21d2c7171266064c32b804b009a25bc169861b00150e8647f87670c010e7601d8192852703c405a406f852a0a4c03740a9815222821c5ce370da63cba0e3c55b038d0e162d98004817302e41fb41e7806e00bc6c540ab815600ac0f38f98866b14b42e6836a84cb)) (q (ReplayFast.packedGroup 6 0x1479f829f1bdd015e00280111e72006476280011ce207242da85b301a2023403892c902963fb4824822f060e0cb43c3404781a20004738800500220064762808d03c2011c03892c902960524824822f077e0f7c0af8b7d059e3c0a023c0570b66000473885b5000a3cfc00880191d8a04d471b85ab01a2023479e852507a2018c797856b07560dfc023853d08b20ecc39987311fb2160c2794057800a004400c8ec514e2072402b406383a64124117810500b1015e06880011ce2001400880191d8a023403892c902924124117814f09ae057c5be892f1e0500660008e710416198c71b40119412001479f809b01a23cf40028f3f000239c404680111e061904505833b04a900460008e7101a2023479c80051e7e149402c806321e237bc1248137029e1e1414f817b226e0d7c79b80f90b9e2ef474d40019e7a000402b805900b615cc12a81470b5608cc10d8f89028900066f7803300ae15cc2908ec5052a078c36e86e51f2e1b0c4e2821f043640546c58007001a01d40408f3301e200440028f3b042200647818fe5013a05a44688fad037204e4000401981e2028c0b484030031028e1088def00660a540f186e30e221b747c38fad069e028c17081571c6d02767628def052a00cc1528fe51d3605a406b810e802303c438b80391bde00cc762829503c61b7437e8f871e7e02941488f371d36041c015804f009a38dc105838b05663efc00882b080af0c3402b8d8b013a029c0578ec5014a3cdc2eb87e922a2041c15880bf0416084471b8f3b00720b2416385bf0a8a06141b7817521d6303c14940bf85663cfc6f787a70dc61c247628297017e035c18040bf9e7e026e04d8ec4814b3cfc6f780a50f4d02be6f780a71e7e02741868057015e3cdc3f481e122a102be3d386e30f461b94361829f006614846a68fb716423c0c59a82a114c9029e04e80571b160c3429080050b9a3cec6f78033014e3b141518c1304fe09ec71b92b501fe040c159853503be03ac36e86df1f0e1a8c0fb823301e9029e6f78033000a3cec14a885f0dca1b0c2288f3718ea3ce2051c1370b7d027674d8def0066148414681e30dc23f6402b8d8b061e3c0c186818106ba18f43fc409b8c223ce202bc0e10ae601ec0658f3f000a3cec0518ec504222ccc36e8f97043a1b9435b86c3005e0c342908def052a015c04d80bf013a3a6c0e880f70f6d027614a8cd30622043c05381b9015d015e07080cb1e7e01ec0028f3b01463b141088b330ca615cc36e8f97043a08cc3718709005e0c340b4835b054a3a6c0968057056a05641718e370a9e027202bce9b000a3cec762821100ad04b66f78e9b1d8a0a540028f3b025a185479c4159856a423c71b412d9e76084417f809d05660ad46338e3680af015c09640e181963cfc00280a3061a3c0c6f783a309863c0c79d8ec5042243b2051c0cb061a03847818def0532028a070cf3f000a3cec01780e1046634447cb86dd17ce4ad402c8243009a09044b4814f02f20542070cf3f054e001479d802f0a4237bc070820914323a6c797828d06fe14cc0f186dd18c61714096c4511e6d038615380051e7601ec01785211c6e4ad459986e50dbe1adc351865306b605a404d80e101eb093c2d585568197032c6f740d78dda3ce2065c29f05724012053c1370272016476240a582f63ce204ecf2f063a3cea033c45108e1012e2bf87ee8037060415440138036004c0c9400580ce001400a80430b6a16cc38b8369013a071c4c783d1014a12cc025857f028e114442e800b0bde11bc0d183208097010c4998407041e012c02483cb21e5029604e801507a2001406580d7014e029206bc2e91236002a065c09d07a233cc052c015000a0292053c45112e5029642e89f700150276021800500e1019e033800304a9019e00281a6804b2cdc16f8b64800b016c38b8015000a009401c806d101222841e140258a52009400285430ac90096002852912a2001400a898f00ce04dc0128e371c4236ac293829520aa114471e4067802a0014294886d013a016c404898f004a1c5c96485671226196c033409d970a107a033c5290aca15041af85ab2592005413683f906ce002c6c98f4d1eba082c1cf402580b60054294898f10da20245c2841f0aca159c2a0865b06be09b41a14005802a01941e883d300be0f6c5c2805b0e2e14a41c885ab0b6a16cc2ad865b1f6a0da4002856b004a12249548b7f0f5203cc033802b013a0294065849704ae06741a682f10c6241740b2828313ba02ec053815901ae03d434c81b681eb0a3c21282f9158d02765bf80150af605ac1f6833703aa0aa4109885303b9019e2d9805b0e2e16d40028369002a0f6c033816b08a21b1a033c05b0e2e005429480a5019609ac1a685f4804b16cc02d87170b6a00141b480150a52019c4b18025114200ac039812d080e0eac877889f04be06744ea885704a63acc75b8eb51d621ce475e4025804a051a033c015170a016c04f401580b2058400a80f5054e019c25485290aca14fc2a1845512a24b240b8809d0546016402d81470b6a425c15583c504de0e3c444406788a2027400a805901ea0c0c02d87170bd6071c2da8195074a019c84a409d8982005602c805b0e2e005407a8171013a196c2f584c70ab614a4318845106060d7c304819587a232ea00ac09d0a52114407a82a700b2) (ReplayFast.packedGroup 6 0x10740608a96807f00240a3800d0132167440885ab00820b5c01f4041828e01047b08bf70b563bac10987d710ba0a0c849823b1cf215cc21f8707006e001a017c147001a00b62618043097e02d2004c04300121a5c0a381af001a001401684bd097202d2016c0990d2e010c54e8a0511c2062c556855b0aba25dc56d814306720be41bb80c9017500260a38009005e00b450282f915b500be0048a9d005b196c42e4009801a00243de8a9c8013003404c8043001200b456e8689005d00b60068099008612dc05a80bb03660dcc38e86cd031205cc0a984a511bd00260238621001a02640218057096e00b4004909680af02ec257825b06961c7465888e6808f003404c8043211a1ecc3408adb153a2814470818b05f2015a020c0430b5615445b381470b3a003484687b3102202643408041008e00fc54e88e10316015e067837a807f1f2c01f40478422084c3eb9035247243b2020c5ab0aa2051c2ce8811001a026402187b3211a1a040208adb153a281417c802e808341c401fc1db154600c607181c11f0a42c2017ca9d11c2033c1ba402d953a23843fe8ac28053051c006c031007e00b40148031000a25dc19c84bf096a0032014c031005a00147fd81e700020f441cb87271fb21c8c7cb9097046616ac014802f1eca34440d68e7b0d063d3a017c031005a00147fd81e700020e5c3918f97046600a40178c430506072405c91d5053500be0008c43052e07247768d111cbd00b63d9802f05ae00b44fc87cb140900b601887b30b3a204401782d7005200fc7a2800100b204dc4b283970e461cb47cb86c50d720104247802d0d524af40e484c10229010602c806500be00a40a4823300861c5c120823b05de03cc0f080bb06c2034c5098d111cd100be01885ab00520104776802f007e000402b91b5023215cc11d8e5e808316744088bf70062010c38b885d04261f5c02f8065024e0e24579828301aa03cc6018165004e0b044f4403f871a001c6144031808227f4018898f008620249648077008600c4038865b007e01042a18a0d02523f0c0724041800e0e3401f8031000a247c0238a66807f01ac4fd8007071a196c023830a806327ec2ce881117ee010c014800700622a9404b8119047601c402084c106c2300c14187d7007d01060208029058205bc26080ba812f1ecc035c2d7256d011e1418c43000100fe2d58eed087e397a014c0291b0601ac01f402981363664023803f012e00a46ca8813042235dc1538c9f1ab2151c6b540298052026e01f8bd51ab1025e853803e808f011c6c9406b822e3562023c1b11aee05046ac403f9ab200fc6cc80070f0a364c0bd8d91089e362a01fcd59007e356414682991ad6360c0238d8a807f00fc04b8d8a807f362c4b28007013604dc6c981411aee00540358d971b2a22946c7929123f61b7423d872f007d026e89b851b000a365201fcd95000e362c01d8d93033635dc0358d8f0a660ecc01f819280d70c14035409781f6114c6c8409181ba1b5400f867e811b487c4fd40898cbe4362040c54f125640c203cc52504d1014684b805080af429c0004029800a366200cc2f502c50046880800a801b1bdc55d4007828e00044c78233015a003418280070022015c62c801904c10046247829f0021001e4c7800d00f2123c0d88006802311542e540078066263c10b852103c61b943618233000e044c0b480111026101419f401182d2263c10b900502de009c15091cd0021001e4c7800701f200a203cc305007608cc056823b048201340aa814f029605243ee80791bfa36dc80280b11ab101e611980ad060a055409b8057131e00a407c80fb03d900a60198d3100521b047b086e30a42078a036c0611fc9015e0aa82cb1381011e296819c803301640a4803b046602b41218241009a27040a7896901e602cc0a8400d8076263c1198119047601340c98137003214b4020800d0532214c0ce8026801b00cc00682111ec239e4290857303c61b743728f970d86314410e400d8066397c7768eeb0ae614840f180290dba00342e3404185b601f200cc03b131e04640268193123e01b44ef8a7103f601e411c87a907b6016c09b82410476425c11980ad0032010408391c100560e6c04b83f3093a075c18c81ff0d022b1c4728aa118821ff2020c2c5035208441424019923e00ec026898f13be29c4158819300b607aa008ce79041a383a003cea5041a3852000c0011ce2004400386632569001e0208c47000e00640008e71204e0c6c74d804704923b12003cf3d0082362c59986e50d6e1b747c380111e7600047388f031bde097408d8f3303e217241198e3703f2001c5b940479e7a01046c58b330dba3e1c0088f3b000239c40f885c9046638dc29a8c928083000473880410506011c781812b1d360a346f74047853237ba020c0011ce202240088f3b03a603c401c838f02d237bc0bb817d06ae00ac07b85c3161100660088bf7008616ac0008e710082409c023801908ba00e419590ed13d63c0a023c0111e7600047388211256a3b1411d908f011a08c2020c01117ee010c0008e7103a6051c119823b047e08f41e28e37256a28240208039071e242402c8ec505ba0b92020c0111e7614d479e8d8b03ce2ccc4fc88bf03221b740208f8701221f9a00ccf3d1e6615c450b8d8a8023004400c8ec50102092402380568103))) (q (q (ReplayFast.packedGroup 6 0x420a014c42500e900762ae898f00be0f443d490eb019601ec0a3818f138e01fa006c01d0112003200ec59b1022051c1e8853a801b0034014802b003a0f441d8401d805200ac0a3853b07b6002c06e83cf17ee166c00d80650cb6007401f808106ba0d841a383c501ad00fe005814700de084c3eb823b050607340ad402b805201942cd801d02960524055802b028e14ec06e83cf029e0f0405980b10b7a05940ad402b829200fa006c0290b360074032802b0192048c006803f89f6038a006c7050b36016c015803f0052052c16b801d00ca0324011865b0b560ee41e783d11272101c5b381c9082e0f9c0a381150782018c088809f02ca0db40ee8203001a04bc4598788807f166c00e802900ca03240118b8500363ed402d83cf07a2029493d803e814b2e140a385ab1272035c1b080d3001a084c4228eb10c7e22cc827402b8052196c0778b8500362db4015810900fd00ae011802901de2e147da83d1028e166c2db8bf7185e2db41ed801b014a019432d801d12f6176c085838923f200ac425410b89b20dc455f8abb12ae2ada077c59b0052019432d801d0296052405584fb06ca038c26340a584521c12015c095204e46744b1802b014a09dc22487df04f1035e1ed827123f2035a014c05900522174005405b8cbe3f92014c02925ae12842f740298216263c2cd801d0172004c01783d10036083c2da8005191e0ea416680ef19e600a40f9805b075e1efc0da894a821700140a382450a7503be2ae80f301de0f9c12c8406820f1a5c846826480ff20544f24003800601fa045c0030115041600181668207000c26e40ff8006250207ec81505f903ee00188b481f3000c16840f7800620540aa40f5800615a2079c815038d03c6001838281df205412540ab902a02aa075c003051d02ce40a80b281cf000c30040e5902a0692071c81501e50386001829c81af205414340d58006179204fc003013d034640a827c819f000c0bf40cd80062302065c8151225032640a89168183000c0b640bf80061dfa022c003008902f600182f68173000c09f40b580062022058c815077902be0019184815b205430f40a9902a195a053c00311f101ce0018072814b205409240a38006095204ec00304a1026e00188e88057205401540998006241a04bc101155501e614f807880e33b842d68ee280a721045134027800601c200fc00507a2007c013890d0562299a013c96d08d2009c1e88543247e43fc01b8895046d00de2b385b5060e30e40d3814b074e067c0a3402787a2000c1458543055e0db40f0856718720a041af832900a5007e12c8456801b007c1018037001a009c78483411d7900de00680270006146c7848037072e1c8c3928f870d46025c719886b0a6a155c8b285ab05060a341278e970466412c7df4097804e3c2401b83970e5a1b9c0738e97051a305200fc203001a009c79080970a363c2401b83970e461c9437e86a3001a146c00f8e3310d6155c2d58248803f009c7848003003e3c3c1ea80bd0516079474b401f9fea3e0400f8e96812f080c0068f2101f63af428d8211033501ee0028bf680df1fd4072406b8f0e07f202dc6971eea00145c5835304e900c61cc888880070c1400184b30061000e0018aa48063000c046800b00b6000c57a401f856603f2006c0271e0e310c006806f1d7500360068d87003e05a40138f070a4e04ec03d8e6d18860a0c0188097042a060c4c683311e5617344bc806b027d007e0138f071886009c783800d1b0e025c795801f0176080c794852700620a0c037898d021a3aec2e6893b07261c8c39384511e463e5c3978f8f1fb23c7c04c80cd1cd902660068d870062244471888931e1a013c03580ef0812105c0cb406b8296053c193824c803f003479480271e0e361c04b8f2b006e149c018839718861c8c393828300de26347cb8fd91d7603341238e6d0c4e007c824814f039e07a2006c039004e3c1c01b803100d616ac79491b5188615cc0378e6d1d760034039408b880204c4045409797aa080a035c2550063009c78383051d7601bc621401b803600c444d833d00d500c62608030808707540044031805e2aec54a8fd30e3a1df40178abb0086236c0e0806b07d62adc1618abe803700bc004801b006213040ea859700ae022692681468037130404b8065038a002400d802f00861c5c0ea859b0112437404c83d1023e251a04ccbf7028e424c0634097805e07141038077811a002a03acac708fa24f2012c02505ce0be459340558bd2415a00dc06b067a1f5c03581c500861c5c026814d00aa051c3318241067a16547c083eb026e08cc141816900fa01dc01c80a921b201d4894801b02260ac41bc86bf08aa0c347cb8f4504320f8472d4077801600bc0218717105a01947da84ad09820d62035c02f10ba121c00540578bde002a023c4bf113101061a18008805f196c01784b30b2d00be259802e807f2efc0cc402f8d36123400284b7094612d40178457086628b2017c069073200ba018c04300e100be021865b00e100a608584c6801b051c11e805902ee053a004c043007e00140068029013200bc004829b05622342004c029013200bc004804305ae1f2c46b402f805e00c4004402f801a00fc0178009000a2a8c3e582d70562084a006c009067241c401780430b56051c55181db001a1a1c04c883b08c6) (ReplayFast.packedGroup 6 0x101c2548985009e26f4047809e800b001c004800d16760304212802480070054003800f073200140078007097e000c00c895f055a084a00cc00f000e00ac203800d0952261425f80030032196c2ad803b001202ec07580ff069616d42d983db008e00ba00cc007001e00240068005073212cc0e484bf003a000c02b4015800e0054139800e8023001c1cc800e800f006c003801900ee00d4007882d097e004200cc0190012001c0138b8520c2007c04f4019811a001c00c838d002d006600784c1095212fc007802b080e0f5c55980bb012e2a4a008c607000e04cc00880671451001e0a38009001e001c01a803d07fe1072003c1470b3a003c00c83090982004414180350056002420383d7095212fc1678ab3004200fc1f483e71096425c06e80c7005247d4003882d25862df40a740298032004400a85b50a6e048422b4021814e0354080810480330784008c043002222440074011804200dc01a8039003200445fb812705aa424c0a3814b012100461858a1b05ea0042010c049001100660148041001200d4007801907fe036c09e80c28033002402480370a5e003c0158407030e2fdc01c803507ce00641858021023a012a00ccf7921323f1400c404b85ae0c2c0258cf3027a01aa025c0d1210900a601b8bf70072020c3e681850052166c20f90850266019a014c0370106002401a800f01ea030c05f82f301f603541a484a90051010601b8009007200d41638041007a2fdc2cd88110f9a061420f80671419010653380390576243201bc0410a8641b401b8a67027a3fd448640378082150c01c8027141a421c5f2871b024e00da024c0350079010e25f800e8083002401a8147212e00f201dc4c1001d00e60048035007a0c1c01c82d90b36204401f801b015e047401d863f108900e61838005121a299a01ac4b3001f2a94007865b001a010a007c059154a0034007400198860002019c05100fd00be758802b0b5639646b783251d7900b62d5800100fa46d45ea8f00805700b405a8fe5005a006e013802b003500b601a801b0666012401980090ab615744c78035003600bc0068039005a16cc00285b500e60f6c48682b102ba0104066831705d62772024c033006a00b4001855b003600e42d980050b6a3f940398087008f0c7c0f7850f06b900ce01a801b006600b45fb83331fca0214149803900e6027c60180c4806700d400d8333006a006c01c807316ce00bc006802d170a0f6c01983d5033201164d1809e806b018403684c11fc100ce20280b72211007605e822b084a014a007c02f0085001e06886370c4e2d02000c017000e028c76680011cb615cc00282b71d9e16ac2c387a10dce1e9c03e40018002037c00d80a2800300043318e1b1d9a35c400e801f07a23b0402e881b03aa3b0c313800e803f007400280e1154a00f400d805d008e007a00ec02f0145005e0038017003a000476583231d99005e00e8033002e27ea019cbf7003600bc0138001009a0d140838d7100fa00f41d1803f18063ac200ececd003a005c0198d71006a396c23f83d4806b000476585ad028a1e5c7cb8d11046628f2019c04d00023b2c2d680e91cb605143d086e700fa00cc3d3843f1d9e0a0c14c8eb10ca606f400d8360803b3b2c7668a5b000216b403e91e50dc21b7c7ec86a31f3e161a007c0950061001e0078007006a0074202806901450076022806907fe0072022c01d008a263c1ff80f0808b011411c803b03960ffc04e90970c66047c0a684a301b2049c2ca83f4808b08e4005803b004e03dc1ce801301720124022809d212e012c0188080808b263c0178bf700f5007611c84550016263c29083ef003a1fb420587f71832018a01ac00f131e01bc11c8079008a01c47708ed11aea148401a853300b615543c78fd91f9e198c72e4045807601d4022800d06c5011601780f50732011203dc2390076004c054840c80eb01ec03a40819f4249842f1809c80eb0ffc03a407b8472039a03cc23900f210041fd801b01ce022a03cc23900de263c0388ee11da2148429985550f1e3f6403c8a0700b61ddc7e78e5c80f3263c770852100e23b4429985550f1e3f6401d801b00e6051472e407580d22edc4e9809880df08e41eb80a3005e01a4647839901e9001e4c7800708aa3bba003ceeb00161834003844f1dce01e403e4063931e3bfc1da82391db5016e70f820d1dc1003e4c7800f01ee0cd422a82ec801f01f422a8033026e263c77e851b001e0e8414f8205089e3bd2028c08f029d0106051804109662c02020cb0515fe002404d842508522c0c0068b06807f3e04028402b804200ac1a88303096e130413a8040805713040e2802102f20c1c33f84b709f60102010c021096e13040208303028e12b4050402189820082014c0c301ea0354053859301f500860e2802b007e00b40bb80210052048c09483c909ea14043e68677124500a6014803f80560714867904d03060854027830717ca00fc02d87e9027a2c2a02dc1c507ba0d541e48501031900fe228897906aa0882015c307096e01042cd802b0306107a015c127005312dc02084fb0795007624d88b70c1d000e00e855d0ab60034004898f005e0f442da85b319e6039407980f9005e002400581d50036004c7f2802f001209b4203862701da0f5c07f80bb0006033c014894315aa29fc56181530ee2)) (q (ReplayFast.packedGroup 3 0x7344c081028017001c00780030056101c09b800d095226142d5801700fa002c2f480550e521c9c3b28fd90026007c22c848300420e82009c003000e003c015840707aa00342548985008900060078007005600440068009003a01640098031127215ac27b8507005a000414185f4802b001c0088009001a00540e48025003a000c00c4025801e001c0158011080e12a400a800300ca017c1ea801b00460fb400f90410a5e02b2010cfcf12fd007e001800f000e00340ec924e8037001c0018bf7001a03f44de401580062fdc22880151f66405c1d682e50033429c00b4015800e0034008800f00060f54015845104c6) (q (ReplayFast.packedGroup 1 0x12fc00784b3002a003c01580070022101c0018bf70076002400684a9130a0004032805f07aa006c0118093011e00cc0058005024e0b4c13184511806) (ReplayFast.packedGroup 0 0xa3001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29325 : (runProg 6 (evenMask 217) (s29325,get4 s29325 0) p29325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h68 h74 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s29325 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4116 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5202 u22 22) u84 84) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,Z6080,Z1957,Z1957⟩,⟨(R u127 Z3057 127),(R (R Z7164 u74 74) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4600 u38 38),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1287,(R (R Z5349 u22 22) u86 86),Z1287,Z1287⟩,⟨(R (R Z2264 u36 36) u42 42),Z6402,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3264,Z7568,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z447 65),(R Z4870 u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1418,(R (R Z5533 u38 38) u96 96),Z1418,Z1418⟩,⟨(R u113 Z2531 113),(R Z6595 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3572,(R Z7687 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u110 Z717 110),Z5044,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5764 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2750 u118 118),Z6982,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4238 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1063,(R Z5257 u84 84),Z1063,Z1063⟩,⟨Z2029,(R Z6130 u74 74),Z2029,Z2029⟩,⟨Z3124,(R Z7336 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4714 u124 124),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1315,(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124),Z1315,Z1315⟩,⟨Z2347,Z6462,Z2347,Z2347⟩,⟨Z3318,Z7611,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,Z5577,Z1481,Z1481⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z6647 u104 104) u118 118),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3620,(R Z7721 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5073 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1761,(R Z5792 u38 38),Z1761,Z1761⟩,⟨(R u127 Z2847 127),(R Z7034 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4280 u22 22) u38 38) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1161 88),(R (R Z5282 u38 38) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2110 106),(R Z6168 u74 74),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3195,(R Z7380 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z309 15),(R Z4770 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1375,(R (R (R Z5389 u22 22) u38 38) u86 86),Z1375,Z1375⟩,⟨(R u110 (R u106 Z2392 106) 110),Z6524,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨Z3417,Z7643,Z3417,Z3417⟩⟩,⟨⟨Z581,(R (R Z4947 u22 22) u86 86),Z581,Z581⟩,⟨Z1506,(R Z5659 u96 96),Z1506,Z1506⟩,⟨(R u113 Z2622 113),(R Z6686 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3686,(R Z7760 u108 108),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z767 15),(R Z5105 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,(R Z5826 u124 124),Z1808,Z1808⟩,⟨(R u49 Z2927 49),(R (R Z7102 u74 74) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4454,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1248,(R (R Z5327 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2197,Z6284,Z2197,Z2197⟩,⟨(R u63 Z3244 63),(R Z7429 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z353,(R (R Z4795 u22 22) u86 86),Z353,Z353⟩,⟨Z1400,(R (R Z5416 u22 22) u86 86),Z1400,Z1400⟩,⟨(R Z2478 u46 46),(R Z6551 u108 108),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3491,Z7664,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z658 79),(R Z5008 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5724 u38 38) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6925 u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3725,(R (R Z7830 u104 104) u118 118),Z3725,Z3725⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z5160 u38 38),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1896 u38 38),Z5902,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2978,(R Z7120 u74 74),Z2978,Z2978⟩,(R Z4016 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4146 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),Z969,Z969⟩,⟨Z1977,(R Z6095 u118 118),Z1977,Z1977⟩,⟨(R Z3068 u124 124),(R (R Z7172 u74 74) u118 118),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4612 u38 38),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u18 Z1293 18),(R (R (R Z5354 u22 22) u38 38) u86 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2312,Z6412,Z2312,Z2312⟩,⟨(R u63 Z3268 63),Z7575,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z455 u74 74),Z4877,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5541 u96 96),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2535 113),(R Z6603 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3585,(R Z7695 u118 118),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z732 15),Z5048,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5774 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6990 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4255 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),(R (R Z5264 u84 84) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2050,(R Z6140 u74 74),Z2050,Z2050⟩,⟨(R u63 Z3140 63),(R Z7341 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z282,(R Z4732 u124 124),Z282,Z282⟩,⟨(R (R Z1335 u74 74) u82 82),(R (R (R Z5376 u22 22) u36 36) u86 86),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z6476 u108 108),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨Z3325,(R Z7624 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z545 79),(R Z4929 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1491,(R Z5604 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2569 113),(R Z6654 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3637,(R Z7730 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1784,(R Z5803 u38 38),Z1784,Z1784⟩,⟨Z2855,(R Z7057 u74 74),Z2855,Z2855⟩,Z3831⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4292 u22 22) u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u88 Z1218 88),(R Z5299 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2116 106),Z6248,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3210,(R Z7389 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4775 u38 38) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1382,(R (R Z5396 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2401,Z6535,Z2401,Z2401⟩,⟨Z3434,(R Z7647 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u68 Z599 68),(R (R Z4951 u22 22) u86 86),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1513,Z5704,Z1513,Z1513⟩,⟨(R u113 Z2633 113),Z6707,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3692,(R Z7768 u118 118),Z3692,Z3692⟩⟩,⟨⟨(R u79 Z789 79),(R Z5129 u38 38),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1815,(R Z5833 u124 124),Z1815,Z1815⟩,⟨(R u113 Z2943 113),(R Z7107 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3874⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u84 84),Z4510,(R (R u68 Z188 68) u84 84),(R (R u68 Z188 68) u84 84)⟩,⟨Z1262,(R (R Z5332 u22 22) u86 86),Z1262,Z1262⟩,⟨Z2229,Z6292,Z2229,Z2229⟩,⟨(R u127 Z3250 127),(R Z7437 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R Z4815 u96 96),(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1404,(R Z5432 u96 96),Z1404,Z1404⟩,⟨(R u49 Z2510 49),(R Z6563 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3498,(R (R Z7668 u104 104) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z671,(R Z5017 u36 36),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5748 u96 96) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2699 u84 84) u124 124),Z6959,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3733,(R (R Z7835 u108 108) u118 118),Z3733,Z3733⟩⟩,⟨⟨Z923,Z5179,Z923,Z923⟩,⟨Z1901,(R Z6030 u74 74),Z1901,Z1901⟩,⟨Z2998,(R Z7125 u74 74),Z2998,Z2998⟩,(R Z4056 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4184 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z985 18),(R (R Z5226 u38 38) u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2001,(R Z6108 u74 74),Z2001,Z2001⟩,⟨Z3087,Z7320,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z237 65),Z4636,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1298,(R (R Z5362 u22 22) u86 86),Z1298,Z1298⟩,⟨(R Z2319 u46 46),(R Z6432 u108 108),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3272 63),(R Z7581 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4891,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1464,(R Z5547 u36 36),Z1464,Z1464⟩,⟨(R u113 Z2540 113),Z6620,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3602,(R Z7707 u108 108),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z742 79),Z5053,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5779 u36 36),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2814 63),(R Z7016 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4263 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,(R (R Z5269 u36 36) u84 84),Z1075,Z1075⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6148 u74 74),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3162 127),Z7350,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z295,Z4738,Z295,Z295⟩,⟨(R (R Z1340 u74 74) u82 82),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u124 124),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R u110 Z2383 110),Z6494,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3373,Z7633,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4938 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,(R Z5613 u36 36),Z1495,Z1495⟩,⟨Z2594,Z6664,Z2594,Z2594⟩,⟨Z3644,(R Z7736 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5082 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1788 u36 36),(R Z5807 u38 38),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2884 u24 24),(R Z7070 u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4302 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5314 u22 22) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6260,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u110 Z3219 110),(R Z7397 u118 118),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4785 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1390,(R (R (R Z5406 u22 22) u86 86) u124 124),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6540,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3460,Z7652,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z621 15),(R Z4980 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1532,(R (R Z5714 u36 36) u96 96),Z1532,Z1532⟩,⟨Z2647,(R Z6712 u118 118),Z2647,Z2647⟩,⟨Z3699,(R (R Z7810 u108 108) u118 118),Z3699,Z3699⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5139 u38 38) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u68 Z1854 68),(R Z5855 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2953 113),(R (R Z7111 u74 74) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3879⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u84 84),(R Z4550 u96 96),(R (R u68 Z192 68) u84 84),(R (R u68 Z192 68) u84 84)⟩,⟨Z1271,(R (R (R Z5338 u22 22) u86 86) u124 124),Z1271,Z1271⟩,⟨(R Z2238 u108 108),Z6311,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3254 127),(R Z7446 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R (R Z4849 u36 36) u96 96),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1408,(R Z5463 u96 96),Z1408,Z1408⟩,⟨(R u49 Z2518 49),Z6568,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3515,(R Z7673 u108 108),Z3515,Z3515⟩⟩,⟨⟨(R Z694 u46 46),(R Z5025 u38 38),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5755 u36 36) u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),Z6972,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3741,(R (R Z7848 u108 108) u118 118),Z3741,Z3741⟩⟩,⟨⟨Z935,(R (R (R Z5193 u22 22) u84 84) u86 86),Z935,Z935⟩,⟨Z1912,Z6058,Z1912,Z1912⟩,⟨(R u106 Z3010 106),(R (R Z7132 u74 74) u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4210 u84 84) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5237 u36 36) u84 84),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z2024 u104 104),(R Z6122 u74 74),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3094,Z7332,Z3094,Z3094⟩⟩,⟨⟨Z247,Z4696,Z247,Z247⟩,⟨(R u18 Z1305 18),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u110 Z2328 110),Z6452,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3293 127),Z7587,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4905 u22 22) u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1471,(R Z5555 u38 38),Z1471,Z1471⟩,⟨(R u49 Z2544 49),(R Z6632 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3616,(R (R Z7716 u104 104) u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z746 79),(R Z5061 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z1749 106),(R Z5785 u36 36),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u127 Z2837 127),(R Z7021 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3811⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1154 u24 24),(R (R (R Z5275 u36 36) u84 84) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z6163 u74 74) u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3166 127),(R Z7357 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4749 u124 124),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1366,(R (R (R Z5385 u22 22) u38 38) u86 86),Z1366,Z1366⟩,⟨(R u110 Z2388 110),Z6512,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3380,(R Z7638 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z568,(R (R (R Z4942 u22 22) u36 36) u86 86),Z568,Z568⟩,⟨Z1500,Z5640,Z1500,Z1500⟩,⟨(R u49 Z2607 49),(R Z6680 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3661,(R (R Z7749 u104 104) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5086 u22 22) u86 86) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1797,(R (R Z5816 u38 38) u124 124),Z1797,Z1797⟩,⟨Z2912,(R Z7081 u74 74),Z2912,Z2912⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4336 u38 38),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1236,(R (R (R Z5318 u22 22) u38 38) u86 86),Z1236,Z1236⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨(R u63 Z3235 63),Z7423,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4789 u22 22) u36 36) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1395,(R (R Z5412 u22 22) u86 86),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6546,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,(R Z7658 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z646 79),(R Z4989 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5719 u38 38) u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2671 u36 36),(R (R Z6894 u74 74) u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3706,(R Z7820 u104 104),Z3706,Z3706⟩⟩,⟨⟨(R u18 Z879 18),(R (R Z5148 u36 36) u38 38),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1886,(R Z5864 u124 124),Z1886,Z1886⟩,⟨Z2961,(R (R Z7116 u74 74) u118 118),Z2961,Z2961⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4574 u36 36),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1282,(R (R (R Z5342 u22 22) u36 36) u86 86),Z1282,Z1282⟩,⟨Z2249,(R Z6330 u108 108),Z2249,Z2249⟩,⟨(R u127 Z3259 127),(R Z7471 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4863 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,Z5520,Z1412,Z1412⟩,⟨(R u113 Z2527 113),Z6580,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3540,(R (R Z7680 u108 108) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u110 Z707 110),Z5031,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1630 u24 24),(R (R (R Z5759 u36 36) u38 38) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2739 113),(R Z6977 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3760⟩,⟨⟨(R Z940 u17 17),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1920,Z6068,Z1920,Z1920⟩,⟨(R u63 Z3024 63),(R (R (R Z7153 u74 74) u104 104) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4122 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z965 u84 84),(R (R (R Z5203 u22 22) u84 84) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u110 Z1959 110),(R Z6082 u108 108),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u127 Z3061 127),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4604 u38 38),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1288,(R (R (R Z5350 u22 22) u86 86) u124 124),Z1288,Z1288⟩,⟨(R (R Z2266 u36 36) u42 42),Z6404,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3265 63),Z7569,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4872 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1423,(R Z5534 u96 96),Z1423,Z1423⟩,⟨(R u113 Z2532 113),(R Z6596 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3575,(R Z7690 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R Z718 u74 74),(R Z5045 u124 124),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5765 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2774 u38 38),(R Z6985 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4248 u84 84) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1064,Z1064⟩,⟨Z2038,(R Z6131 u74 74),Z2038,Z2038⟩,⟨(R u63 Z3127 63),Z7337,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4716 u124 124),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1318,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1318,Z1318⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z6467 u104 104),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3320,(R Z7612 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z539 79),(R Z4924 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1482,(R (R Z5598 u36 36) u96 96),Z1482,Z1482⟩,⟨(R u49 Z2549 49),(R (R Z6648 u104 104) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3632,(R Z7724 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5074 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R Z5793 u38 38),Z1765,Z1765⟩,⟨(R u127 Z2849 127),Z7035,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4282 u22 22) u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z5283 u38 38) u84 84) u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2112 106),Z6242,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3200 u46 46),(R (R Z7381 u104 104) u118 118),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4771 u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1376,(R (R Z5393 u22 22) u86 86),Z1376,Z1376⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6526 u118 118),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3418,Z7644,Z3418,Z3418⟩⟩,⟨⟨(R Z586 u4 4),(R (R Z4948 u22 22) u86 86),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1507,(R Z5662 u96 96),Z1507,Z1507⟩,⟨(R u113 Z2623 113),(R Z6687 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3689,(R (R Z7761 u108 108) u118 118),Z3689,Z3689⟩⟩,⟨⟨(R u15 Z768 15),(R Z5106 u38 38),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1812,Z5827,Z1812,Z1812⟩,⟨(R u49 Z2930 49),(R Z7104 u74 74),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4456,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R Z1256 u17 17),(R (R Z5328 u22 22) u86 86),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2199,(R Z6286 u118 118),Z2199,Z2199⟩,⟨(R u63 Z3247 63),Z7431,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R (R Z4796 u22 22) u86 86),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨Z1401,(R (R (R Z5417 u22 22) u86 86) u124 124),Z1401,Z1401⟩,⟨Z2479,(R Z6552 u108 108),Z2479,Z2479⟩,⟨Z3493,(R Z7665 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5010 u96 96) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1553,(R Z5726 u96 96),Z1553,Z1553⟩,⟨(R Z2696 u84 84),(R Z6927 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3726,(R Z7831 u104 104),Z3726,Z3726⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z5164 u38 38),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1897,Z5914,Z1897,Z1897⟩,⟨(R Z2989 u42 42),(R (R Z7121 u74 74) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4156 u38 38),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u18 Z972 18),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1978,Z6098,Z1978,Z1978⟩,⟨Z3079,Z7295,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4616 u38 38) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1295,(R (R Z5359 u22 22) u86 86),Z1295,Z1295⟩,⟨Z2313,Z6416,Z2313,Z2313⟩,⟨(R u63 Z3269 63),(R Z7576 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z465,(R Z4881 u124 124),Z465,Z465⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R Z5542 u36 36) u38 38),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2536 113),Z6608,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3589,(R Z7700 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z734 15),(R Z5049 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5775 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6994 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4258 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5266 u84 84) u96 96) u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z6143 u74 74) u104 104),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3151 127),Z7343,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z284,Z4733,Z284,Z284⟩,⟨(R Z1337 u74 74),(R (R (R Z5377 u22 22) u36 36) u86 86),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6482,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3326,(R Z7626 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z550 79),(R Z4933 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,(R (R Z5606 u96 96) u124 124),Z1492,Z1492⟩,⟨(R u113 Z2570 113),(R Z6655 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3639,Z7731,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5078 u22 22) u36 36) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1785,(R Z5804 u38 38),Z1785,Z1785⟩,⟨Z2859,(R (R Z7061 u74 74) u104 104),Z2859,Z2859⟩,Z3842⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4294 u22 22) u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5302 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2119 106),Z6250,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u110 Z3213 110),(R (R Z7390 u108 108) u118 118),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4778 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1387,(R (R Z5403 u22 22) u86 86),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6536,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3437,Z7649,Z3437,Z3437⟩⟩,⟨⟨(R u68 Z608 68),(R Z4970 u38 38),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1516,(R (R (R Z5708 u36 36) u38 38) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2634 113),Z6708,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3694,(R Z7796 u118 118),Z3694,Z3694⟩⟩,⟨⟨(R u79 Z791 79),Z5134,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1817,(R Z5835 u124 124),Z1817,Z1817⟩,⟨(R u113 Z2946 113),(R Z7108 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z189 68),(R Z4538 u96 96),(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1264,(R (R Z5334 u22 22) u86 86),Z1264,Z1264⟩,⟨Z2230,Z6301,Z2230,Z2230⟩,⟨(R u127 Z3251 127),(R Z7439 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4816 u36 36),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1405,(R Z5434 u38 38),Z1405,Z1405⟩,⟨(R u49 Z2511 49),(R Z6564 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3505,(R Z7670 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z677,(R (R Z5019 u36 36) u124 124),Z677,Z677⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5749 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R Z6964 u104 104),Z2700,Z2700⟩,⟨Z3735,(R Z7842 u118 118),Z3735,Z3735⟩⟩,⟨⟨Z924,(R Z5181 u124 124),Z924,Z924⟩,⟨Z1905,(R Z6032 u74 74),Z1905,Z1905⟩,⟨(R u106 Z3001 106),(R (R Z7126 u74 74) u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩,(R (R Z4058 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4186,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z995 u4 4) u24 24),(R Z5227 u84 84),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z2002,(R Z6112 u74 74),Z2002,Z2002⟩,⟨Z3088,Z7321,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z238 65),(R Z4644 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1299 18),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u96 96),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2321,Z6440,Z2321,Z2321⟩,⟨(R u63 Z3273 63),(R Z7583 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4896 u124 124),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1465,(R Z5548 u36 36),Z1465,Z1465⟩,⟨Z2541,(R Z6623 u118 118),Z2541,Z2541⟩,⟨Z3613,Z7709,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z743 79),(R Z5054 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5781 u36 36) u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),(R (R Z7017 u104 104) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3799⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4266 u22 22) u86 86),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1129,(R (R Z5271 u36 36) u84 84),Z1129,Z1129⟩,⟨Z2083,(R (R Z6150 u74 74) u108 108),Z2083,Z2083⟩,⟨(R u127 Z3163 127),(R Z7351 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4740 u96 96),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1341,(R (R (R Z5381 u22 22) u36 36) u86 86),Z1341,Z1341⟩,⟨(R u110 (R u106 Z2385 106) 110),Z6496,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨Z3375,Z7634,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4939 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R (R Z5615 u36 36) u124 124),Z1496,Z1496⟩,⟨(R u49 Z2597 49),(R Z6668 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3645,(R Z7741 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5083 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),(R Z5811 u38 38),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u88 Z2892 88),(R Z7071 u74 74),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4306 u22 22) u86 86) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5315 u22 22) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2170 106),Z6264,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u110 Z3222 110),Z7411,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4786 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1392,(R (R Z5407 u22 22) u86 86),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6541 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3462,(R Z7653 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z622 15),(R Z4982 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1533,(R (R (R Z5715 u36 36) u96 96) u124 124),Z1533,Z1533⟩,⟨Z2665,(R Z6889 u74 74),Z2665,Z2665⟩,⟨Z3701,(R Z7811 u108 108),Z3701,Z3701⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5140 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u68 Z1860 68),Z5857,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2955 113),(R Z7112 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3880⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u84 84),(R Z4551 u96 96),(R (R u68 Z193 68) u84 84),(R (R u68 Z193 68) u84 84)⟩,⟨Z1273,(R (R Z5339 u22 22) u86 86),Z1273,Z1273⟩,⟨(R Z2240 u108 108),Z6312,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3256 127),Z7453,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4850 u38 38) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1409,(R Z5467 u36 36),Z1409,Z1409⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6572,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3517,Z7675,Z3517,Z3517⟩⟩,⟨⟨(R Z695 u46 46),(R Z5026 u38 38),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1627 u24 24),(R (R Z5756 u36 36) u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2707 49),Z6973,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3756,(R Z7852 u118 118),Z3756,Z3756⟩⟩,⟨⟨Z936,(R (R (R Z5194 u22 22) u84 84) u86 86),Z936,Z936⟩,⟨Z1917,Z6062,Z1917,Z1917⟩,⟨(R u106 Z3011 106),(R Z7136 u74 74),(R u106 Z3011 106),(R u106 Z3011 106)⟩,(R Z4080 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4212 u84 84) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5238 u38 38) u84 84),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z2025 u104 104),(R Z6124 u74 74),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3095,Z7333,Z3095,Z3095⟩⟩,⟨⟨(R Z268 u22 22),Z4698,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u18 Z1306 18),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u110 Z2329 110),Z6454,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3298 127),(R Z7590 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z512,(R Z4910 u96 96),Z512,Z512⟩,⟨Z1478,Z5560,Z1478,Z1478⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6635 u104 104) u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3617,(R Z7717 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5062 u84 84) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z1752 106),(R (R Z5786 u36 36) u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u127 Z2840 127),(R Z7028 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4274 u22 22) u36 36) u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u88 Z1156 88),(R (R Z5277 u38 38) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2105 u42 42),(R (R Z6164 u74 74) u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3175,Z7359,Z3175,Z3175⟩⟩,⟨⟨Z300,(R (R Z4752 u22 22) u86 86),Z300,Z300⟩,⟨Z1369,(R (R (R Z5386 u22 22) u38 38) u86 86),Z1369,Z1369⟩,⟨(R u110 Z2389 110),(R Z6514 u108 108),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3395,Z7640,Z3395,Z3395⟩⟩,⟨⟨Z569,(R (R (R Z4943 u22 22) u38 38) u86 86),Z569,Z569⟩,⟨Z1501,(R Z5648 u124 124),Z1501,Z1501⟩,⟨(R u49 Z2608 49),(R (R Z6682 u108 108) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3663,(R Z7751 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5087 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1798,Z5823,Z1798,Z1798⟩,⟨(R u49 Z2920 49),(R Z7095 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4387 u38 38),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1241,(R (R Z5321 u22 22) u86 86),Z1241,Z1241⟩,⟨Z2191,(R Z6274 u108 108),Z2191,Z2191⟩,⟨(R u63 Z3237 63),Z7424,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4790 u22 22) u38 38) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1396,(R (R (R Z5413 u22 22) u86 86) u124 124),Z1396,Z1396⟩,⟨Z2454,Z6547,Z2454,Z2454⟩,⟨Z3467,Z7659,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5003 u38 38) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1549 u96 96),(R (R Z5721 u38 38) u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2679,(R Z6900 u74 74),Z2679,Z2679⟩,⟨Z3716,(R (R Z7824 u104 104) u108 108),Z3716,Z3716⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R Z5149 u36 36),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R Z1892 u38 38),(R Z5869 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2965,(R Z7117 u74 74),Z2965,Z2965⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4576 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1283,(R (R (R Z5343 u22 22) u38 38) u86 86),Z1283,Z1283⟩,⟨Z2252,(R Z6332 u108 108),Z2252,Z2252⟩,⟨(R u127 Z3260 127),(R Z7473 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4866 u36 36) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,(R Z5523 u38 38),Z1413,Z1413⟩,⟨(R u113 Z2528 113),(R Z6584 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3542,(R Z7681 u108 108),Z3542,Z3542⟩⟩,⟨⟨Z711,Z5032,Z711,Z711⟩,⟨(R Z1631 u24 24),(R (R Z5760 u36 36) u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2743 113),Z6979,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3761⟩,⟨⟨(R Z941 u17 17),(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1922,(R Z6075 u104 104),Z1922,Z1922⟩,⟨(R u63 Z3025 63),(R (R Z7155 u74 74) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4126 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5204 u22 22) u84 84) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u110 Z1968 110),(R Z6084 u108 108),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u127 Z3062 127),(R (R Z7166 u74 74) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4608 u38 38),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u18 Z1290 18),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6408,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3266 63),(R Z7571 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4873 u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5538 u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2533 113),Z6599,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3577,(R Z7692 u108 108),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z728 15),Z5046,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5766 u36 36) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2775 u22 22),(R Z6987 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4250 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1065,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1065,Z1065⟩,⟨Z2039,(R Z6132 u74 74),Z2039,Z2039⟩,⟨(R u63 Z3128 63),(R Z7338 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4720,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1321,(R (R (R (R Z5373 u22 22) u36 36) u38 38) u86 86),Z1321,Z1321⟩,⟨(R u110 Z2376 110),Z6472,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3322,(R Z7615 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4926 u84 84) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1483,(R (R Z5599 u38 38) u96 96),Z1483,Z1483⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6651 u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3633,(R (R Z7725 u108 108) u118 118),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5075 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1782,(R (R Z5794 u38 38) u124 124),Z1782,Z1782⟩,⟨(R u127 Z2850 127),(R Z7036 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4284 u22 22) u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1171,(R (R Z5290 u84 84) u124 124),Z1171,Z1171⟩,⟨(R u106 Z2113 106),Z6244,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3201 u46 46),(R Z7382 u104 104),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4773 u84 84) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1377,(R (R Z5394 u22 22) u86 86),Z1377,Z1377⟩,⟨(R u110 Z2394 110),Z6530,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3420,(R Z7645 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z588,(R (R Z4949 u22 22) u86 86),Z588,Z588⟩,⟨Z1510,(R Z5676 u38 38),Z1510,Z1510⟩,⟨(R u113 Z2624 113),(R Z6688 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3690,(R Z7766 u118 118),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z785 79),Z5114,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1813,Z5828,Z1813,Z1813⟩,⟨(R u49 Z2932 49),(R (R Z7105 u74 74) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z182 68),(R Z4464 u124 124),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R Z1259 u17 17),(R (R (R Z5329 u22 22) u86 86) u96 96),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2211,(R Z6288 u118 118),Z2211,Z2211⟩,⟨(R u127 Z3248 127),(R Z7432 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4797 u22 22) u86 86) u124 124),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1402,Z5430,Z1402,Z1402⟩,⟨(R (R Z2505 u104 104) u108 108),Z6560,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3495,Z7666,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5012 u36 36) u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5730 u96 96) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2697 u84 84) u124 124),Z6934,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3729,(R (R Z7832 u104 104) u118 118),Z3729,Z3729⟩⟩,⟨⟨Z917,Z5166,Z917,Z917⟩,⟨Z1899,(R Z5935 u108 108),Z1899,Z1899⟩,⟨(R Z2990 u42 42),(R Z7122 u74 74),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4176,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z974 18),(R (R Z5224 u84 84) u96 96),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1980,Z6099,Z1980,Z1980⟩,⟨Z3085,Z7296,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z232 65),(R Z4620 u38 38),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1296 18),(R (R Z5360 u22 22) u86 86),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2317 u46 46),Z6428,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3270 63),Z7577,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z471,Z4889,Z471,Z471⟩,⟨Z1447,(R Z5543 u36 36),Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R Z6610 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3591,Z7702,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z735 15),Z5051,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,(R Z5776 u36 36),Z1712,Z1712⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6996 u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4259 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u86 86),(R (R Z5267 u84 84) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z6144 u74 74) u104 104),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3152 127),(R Z7346 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z288,(R Z4734 u84 84),Z288,Z288⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R (R Z5378 u22 22) u36 36) u86 86),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u110 (R u106 Z2381 106) 110),Z6484,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3327,Z7631,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4935 u84 84) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1493,(R Z5607 u96 96),Z1493,Z1493⟩,⟨(R u113 Z2575 113),(R Z6656 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3641,(R Z7732 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5079 u22 22) u38 38) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1786 u36 36),(R (R Z5805 u38 38) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2871,(R (R Z7063 u74 74) u108 108),Z2871,Z2871⟩,Z3843⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4298 u22 22) u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5308 u84 84) u124 124),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2135,Z6252,Z2135,Z2135⟩,⟨(R u110 Z3215 110),(R Z7391 u108 108),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4780 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1388,(R (R Z5404 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6538,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3456,(R Z7650 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4973,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1519,(R (R Z5709 u36 36) u96 96),Z1519,Z1519⟩,⟨(R u113 Z2635 113),(R Z6710 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3696,(R (R Z7798 u104 104) u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u79 Z793 79),Z5137,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1847,(R Z5837 u124 124),Z1847,Z1847⟩,⟨(R u113 Z2947 113),(R Z7109 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3876⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),(R (R Z4546 u96 96) u124 124),(R (R u68 Z190 68) u84 84),(R (R u68 Z190 68) u84 84)⟩,⟨Z1265,(R (R Z5336 u22 22) u86 86),Z1265,Z1265⟩,⟨(R Z2236 u108 108),Z6302,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3252 127),Z7441,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R Z4827 u96 96),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1406,Z5439,Z1406,Z1406⟩,⟨(R u49 Z2514 49),Z6566,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3510,(R (R Z7671 u104 104) u118 118),Z3510,Z3510⟩⟩,⟨⟨Z682,(R Z5021 u38 38),Z682,Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5752 u96 96) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2701 49),Z6970,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3737,(R (R Z7846 u108 108) u118 118),Z3737,Z3737⟩⟩,⟨⟨Z925,Z5183,Z925,Z925⟩,⟨Z1907,Z6040,Z1907,Z1907⟩,⟨(R u106 Z3008 106),(R Z7127 u74 74),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R (R Z4060 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z5231 u84 84),Z1023,Z1023⟩,⟨Z2015,(R Z6118 u74 74),Z2015,Z2015⟩,⟨Z3091,(R Z7325 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z239 65),Z4678,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z1302 18),(R (R (R (R Z5364 u22 22) u38 38) u86 86) u96 96),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u110 Z2326 110),Z6446,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3274 63),Z7585,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4899 u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1468,(R Z5550 u36 36),Z1468,Z1468⟩,⟨(R u49 Z2542 49),Z6628,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3614,(R (R Z7713 u104 104) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z744 79),(R Z5056 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5783 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2826 63),(R Z7019 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4267 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1142,(R (R Z5273 u36 36) u84 84),Z1142,Z1142⟩,⟨Z2095,(R (R Z6152 u74 74) u108 108),Z2095,Z2095⟩,⟨(R u127 Z3164 127),Z7352,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4742 u38 38),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1343,(R (R (R Z5382 u22 22) u38 38) u86 86),Z1343,Z1343⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6500,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨Z3376,Z7635,Z3376,Z3376⟩⟩,⟨⟨Z562,(R (R Z4940 u22 22) u86 86),Z562,Z562⟩,⟨Z1497,(R (R Z5623 u38 38) u124 124),Z1497,Z1497⟩,⟨(R u49 Z2598 49),Z6672,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3649,(R Z7743 u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5084 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,(R (R Z5812 u38 38) u124 124),Z1791,Z1791⟩,⟨(R u88 Z2903 88),(R Z7074 u74 74),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4308 u22 22) u86 86) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R (R Z5316 u22 22) u86 86) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z6268 u104 104),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R Z3225 u118 118),Z7412,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4787 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1393,(R (R Z5408 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6543 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3463,(R Z7655 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z634 15),Z4983,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1545,(R (R Z5716 u36 36) u96 96),Z1545,Z1545⟩,⟨(R Z2668 u36 36),(R Z6890 u74 74),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3703,(R Z7817 u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5144 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5860 u124 124),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2956 113),(R (R Z7113 u74 74) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3881⟩⟩,⟨⟨⟨Z194,(R (R Z4556 u36 36) u38 38),Z194,Z194⟩,⟨Z1277,(R (R Z5340 u22 22) u86 86),Z1277,Z1277⟩,⟨Z2241,Z6316,Z2241,Z2241⟩,⟨(R u127 Z3257 127),(R Z7463 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R (R Z4857 u96 96) u124 124),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1410,(R Z5469 u36 36),Z1410,Z1410⟩,⟨(R u113 Z2525 113),(R Z6575 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3521,(R Z7676 u118 118),Z3521,Z3521⟩⟩,⟨⟨Z705,(R (R Z5027 u38 38) u124 124),Z705,Z705⟩,⟨(R Z1628 u24 24),(R (R Z5757 u36 36) u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2719 49),Z6974,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3758⟩,⟨⟨Z937,(R (R (R Z5195 u22 22) u84 84) u86 86),Z937,Z937⟩,⟨Z1918,Z6063,Z1918,Z1918⟩,⟨(R Z3013 u124 124),(R Z7144 u74 74),(R Z3013 u124 124),(R Z3013 u124 124)⟩,(R Z4086 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4214 u36 36) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5245 u84 84) u124 124),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2027 u104 104),(R Z6126 u74 74),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3096,Z7334,Z3096,Z3096⟩⟩,⟨⟨(R Z269 u38 38),(R Z4704 u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1307,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1307,Z1307⟩,⟨Z2338,Z6456,Z2338,Z2338⟩,⟨(R (R Z3316 u96 96) u124 124),Z7596,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4915,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1479,Z5562,Z1479,Z1479⟩,⟨(R u49 Z2546 49),(R (R Z6636 u104 104) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3618,(R Z7718 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z748 79),(R Z5067 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1755 106),(R Z5790 u38 38),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u127 Z2841 127),(R (R Z7029 u108 108) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4276 u22 22) u36 36) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1158 88),(R (R Z5279 u38 38) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2107 u42 42),(R Z6166 u74 74),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3177,(R Z7377 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z305 15),(R Z4758 u36 36),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1370,(R (R (R Z5387 u22 22) u38 38) u86 86),Z1370,Z1370⟩,⟨(R u110 Z2390 110),(R Z6516 u108 108),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3397,(R Z7641 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z577,(R (R Z4944 u22 22) u86 86),Z577,Z577⟩,⟨Z1503,(R (R Z5654 u38 38) u96 96),Z1503,Z1503⟩,⟨(R u49 Z2610 49),(R (R Z6683 u108 108) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3665,(R (R Z7752 u104 104) u118 118),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z765 15),Z5103,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1799,Z5824,Z1799,Z1799⟩,⟨(R u49 Z2921 49),(R Z7096 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4419,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1242,(R (R Z5323 u22 22) u86 86),Z1242,Z1242⟩,⟨Z2192,(R Z6276 u108 108),Z2192,Z2192⟩,⟨(R u63 Z3241 63),Z7426,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4791 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1398,(R (R Z5414 u22 22) u86 86),Z1398,Z1398⟩,⟨Z2471,Z6548,Z2471,Z2471⟩,⟨Z3488,(R Z7660 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z656 79),(R Z5004 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5722 u38 38) u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2685,Z6920,Z2685,Z2685⟩,⟨Z3719,(R (R (R Z7825 u104 104) u108 108) u118 118),Z3719,Z3719⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R Z5153 u36 36),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R Z1893 u38 38),Z5890,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2966,(R Z7118 u74 74),Z2966,Z2966⟩,(R (R Z3911 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4584 u36 36) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1285,(R (R Z5346 u22 22) u86 86),Z1285,Z1285⟩,⟨Z2261,Z6340,Z2261,Z2261⟩,⟨(R u127 Z3261 127),(R Z7488 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4867 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1414,Z5531,Z1414,Z1414⟩,⟨(R u113 Z2529 113),Z6591,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3553,(R Z7685 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u110 Z712 110),(R Z5034 u124 124),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5762 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6980 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3762⟩,⟨⟨Z960,(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86),Z960,Z960⟩,⟨Z1923,(R Z6076 u104 104),Z1923,Z1923⟩,⟨(R u63 Z3037 63),(R (R (R Z7156 u74 74) u104 104) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4142,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5205 u22 22) u84 84) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6092,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z3063 127),(R Z7171 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4610 u38 38),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1291,(R (R (R Z5353 u22 22) u36 36) u86 86),Z1291,Z1291⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨(R u63 Z3267 63),(R Z7573 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4874 u38 38) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5539 u96 96),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2534 113),Z6600,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3578,Z7694,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z731 15),Z5047,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5767 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6989,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4254 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1069,(R (R Z5260 u84 84) u96 96),Z1069,Z1069⟩,⟨Z2040,(R Z6136 u74 74),Z2040,Z2040⟩,⟨(R u63 Z3136 63),Z7340,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z275,Z4726,Z275,Z275⟩,⟨Z1327,(R (R (R Z5374 u22 22) u36 36) u86 86),Z1327,Z1327⟩,⟨(R u110 Z2378 110),(R Z6474 u108 108),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3324,(R Z7617 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4928 u38 38) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1490,(R Z5600 u96 96),Z1490,Z1490⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6652 u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3635,(R Z7726 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5076 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1783,(R Z5802 u38 38),Z1783,Z1783⟩,⟨(R u127 Z2852 127),(R Z7056 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4290 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,(R Z5298 u84 84),Z1181,Z1181⟩,⟨(R u106 Z2115 106),Z6246,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u110 Z3209 110),(R Z7383 u108 108),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4774 u36 36) u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1381,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1381,Z1381⟩,⟨(R u110 Z2398 110),Z6532,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3432,Z7646,Z3432,Z3432⟩⟩,⟨⟨(R Z590 u4 4),(R (R (R Z4950 u22 22) u86 86) u124 124),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1512,(R Z5679 u38 38),Z1512,Z1512⟩,⟨(R u113 Z2632 113),(R Z6704 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3691,Z7767,Z3691,Z3691⟩⟩,⟨⟨(R u79 Z786 79),(R Z5127 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1814,(R Z5830 u124 124),Z1814,Z1814⟩,⟨(R u113 Z2940 113),(R Z7106 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z185 68),(R Z4470 u96 96),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R Z1260 u17 17),(R (R (R Z5330 u22 22) u36 36) u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2214,Z6290,Z2214,Z2214⟩,⟨(R u127 Z3249 127),Z7433,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R (R Z4798 u22 22) u86 86),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1403,Z5431,Z1403,Z1403⟩,⟨(R u49 Z2509 49),(R Z6562 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3496,(R Z7667 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z669,(R Z5015 u36 36),Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5731 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2698 u84 84) u124 124),Z6935,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3730,(R Z7834 u108 108),Z3730,Z3730⟩⟩,⟨⟨Z922,(R Z5170 u124 124),Z922,Z922⟩,⟨Z1900,Z5942,Z1900,Z1900⟩,⟨(R u106 Z2997 106),(R (R Z7123 u74 74) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4178,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z979,(R (R Z5225 u36 36) u84 84),Z979,Z979⟩,⟨Z1983,(R Z6106 u74 74),Z1983,Z1983⟩,⟨Z3086,(R Z7300 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z233 65),Z4634,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 Z1297 18),(R (R (R Z5361 u22 22) u86 86) u124 124),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2318 u46 46),(R Z6430 u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3271 63),Z7578,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z480,Z4890,Z480,Z480⟩,⟨Z1452,(R Z5545 u36 36),Z1452,Z1452⟩,⟨(R u113 Z2538 113),(R Z6612 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3596,(R Z7703 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z741 15),(R Z5052 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5777 u36 36) u124 124),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2806,(R Z7002 u104 104),Z2806,Z2806⟩,Z3795⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4262 u22 22) u86 86),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1074 u86 86),(R (R (R Z5268 u36 36) u38 38) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6147 u74 74),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3154 127),(R Z7348 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4735 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R (R Z5379 u22 22) u36 36) u86 86),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨(R u110 Z2382 110),Z6492,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3372,(R Z7632 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4937 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R Z5611 u36 36),Z1494,Z1494⟩,⟨(R (R Z2593 u82 82) u118 118),Z6663,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3642,(R Z7734 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z758,(R (R Z5080 u22 22) u86 86),Z758,Z758⟩,⟨(R Z1787 u36 36),(R Z5806 u38 38),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2881 u24 24),(R Z7067 u74 74),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3847⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4300 u22 22) u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5313 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6256,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3216,(R Z7395 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4782 u84 84) u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1389,(R (R Z5405 u22 22) u86 86),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6539,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3458,Z7651,Z3458,Z3458⟩⟩,⟨⟨Z618,Z4975,Z618,Z618⟩,⟨(R Z1521 u22 22),(R (R Z5713 u36 36) u96 96),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2636 113),(R Z6711 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3697,(R Z7802 u104 104),Z3697,Z3697⟩⟩,⟨⟨(R Z810 u96 96),(R (R Z5138 u36 36) u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u68 Z1848 68),Z5853,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2952 113),(R Z7110 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3878⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),(R (R Z4548 u96 96) u124 124),(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨Z1268,(R (R Z5337 u22 22) u86 86),Z1268,Z1268⟩,⟨(R Z2237 u108 108),Z6310,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3253 127),Z7445,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u68 Z390 68),(R Z4836 u124 124),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1407,Z5442,Z1407,Z1407⟩,⟨(R u49 Z2515 49),Z6567,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3512,(R Z7672 u104 104),Z3512,Z3512⟩⟩,⟨⟨Z688,(R Z5023 u38 38),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5753 u36 36) u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2705 49),Z6971,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3739,(R Z7847 u108 108),Z3739,Z3739⟩⟩,⟨⟨Z934,Z5189,Z934,Z934⟩,⟨Z1911,Z6054,Z1911,Z1911⟩,⟨Z3009,(R (R Z7130 u74 74) u104 104),Z3009,Z3009⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,(R (R Z5236 u84 84) u96 96),Z1038,Z1038⟩,⟨Z2016,(R Z6120 u74 74),Z2016,Z2016⟩,⟨Z3093,Z7331,Z3093,Z3093⟩⟩,⟨⟨Z244,Z4694,Z244,Z244⟩,⟨(R u18 Z1303 18),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u110 Z2327 110),Z6448,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3292 127),(R Z7586 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4901 u124 124),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1470,(R Z5553 u38 38),Z1470,Z1470⟩,⟨(R u49 Z2543 49),(R Z6631 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3615,(R Z7715 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5784 u36 36) u124 124),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2834 127),(R (R Z7020 u104 104) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1153 u24 24),(R (R Z5274 u36 36) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2096,(R Z6160 u74 74),Z2096,Z2096⟩,⟨(R u127 Z3165 127),(R Z7355 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4747,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1364,(R (R (R Z5384 u22 22) u38 38) u86 86),Z1364,Z1364⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6507 u104 104),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3378,(R Z7636 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z565,(R (R (R Z4941 u22 22) u86 86) u96 96),Z565,Z565⟩,⟨Z1499,(R Z5630 u124 124),Z1499,Z1499⟩,⟨(R u49 Z2606 49),(R Z6679 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3651,(R Z7748 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5085 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1796,(R (R Z5814 u38 38) u124 124),Z1796,Z1796⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7075 u74 74) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4310 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1235,(R (R (R Z5317 u22 22) u36 36) u86 86),Z1235,Z1235⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z6270,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u63 Z3233 63),Z7422,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1394,(R (R Z5409 u22 22) u86 86),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6544 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3464,Z7657,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z645 79),Z4987,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5717 u38 38) u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2670 u36 36),(R Z6891 u74 74),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3704,(R (R Z7818 u104 104) u108 108),Z3704,Z3704⟩⟩,⟨⟨(R u18 Z878 18),(R Z5147 u96 96),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1871,Z5861,Z1871,Z1871⟩,⟨(R u113 Z2958 113),(R Z7115 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4568 u36 36),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1280,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1280,Z1280⟩,⟨Z2248,(R Z6323 u104 104),Z2248,Z2248⟩,⟨(R u127 Z3258 127),Z7465,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z406,(R (R Z4859 u36 36) u38 38),Z406,Z406⟩,⟨Z1411,(R Z5511 u36 36),Z1411,Z1411⟩,⟨(R u113 Z2526 113),(R Z6576 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,(R Z7679 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u110 Z706 110),Z5030,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1629,(R (R Z5758 u36 36) u38 38),Z1629,Z1629⟩,⟨(R u113 Z2738 113),(R Z6975 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3759⟩,⟨⟨(R Z939 u17 17),(R (R (R Z5196 u22 22) u84 84) u86 86),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1919,Z6064,Z1919,Z1919⟩,⟨Z3018,(R Z7151 u74 74),Z3018,Z3018⟩,(R Z4088 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4234 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5247 u84 84) u96 96),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2028 u104 104),(R Z6128 u74 74),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3097,Z7335,Z3097,Z3097⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4706,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u18 Z1308 18),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2339,Z6460,Z2339,Z2339⟩,⟨Z3317,Z7604,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z519 15),Z4917,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1480,Z5573,Z1480,Z1480⟩,⟨(R u49 Z2547 49),(R Z6644 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3619,Z7720,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z749 79),(R Z5072 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z1756 106),(R Z5791 u38 38),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u127 Z2846 127),(R Z7030 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3816⟩⟩,⟨⟨⟨Z88,(R (R (R Z4278 u22 22) u38 38) u86 86),Z88,Z88⟩,⟨(R u88 Z1159 88),(R (R Z5281 u38 38) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2108 u42 42),(R Z6167 u74 74),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3188,(R (R Z7378 u104 104) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1371,(R (R (R (R Z5388 u22 22) u38 38) u86 86) u124 124),Z1371,Z1371⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6522,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨Z3412,Z7642,Z3412,Z3412⟩⟩,⟨⟨Z578,(R (R Z4946 u22 22) u86 86),Z578,Z578⟩,⟨Z1504,(R Z5655 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2621 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3684,(R Z7753 u104 104),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z766 15),(R Z5104 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1800,Z5825,Z1800,Z1800⟩,⟨(R u49 Z2926 49),(R (R Z7100 u74 74) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 Z176 68),(R Z4436 u38 38),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1247,(R (R (R Z5325 u22 22) u86 86) u124 124),Z1247,Z1247⟩,⟨Z2193,Z6283,Z2193,Z2193⟩,⟨(R u63 Z3242 63),(R Z7427 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z349,(R (R Z4794 u22 22) u86 86),Z349,Z349⟩,⟨Z1399,(R (R (R Z5415 u22 22) u86 86) u124 124),Z1399,Z1399⟩,⟨(R Z2477 u46 46),(R Z6550 u108 108),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3489,(R Z7662 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z657 79),(R Z5006 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1551 u86 86),(R (R (R Z5723 u38 38) u96 96) u124 124),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2694 u124 124),Z6921,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3722,(R (R Z7826 u104 104) u108 108),Z3722,Z3722⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z5156 u36 36),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1894 u38 38),Z5891,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2972,(R Z7119 u74 74),Z2972,Z2972⟩,(R (R Z3986 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4592 u38 38),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1286,(R (R Z5348 u22 22) u86 86),Z1286,Z1286⟩,⟨(R (R Z2263 u36 36) u42 42),Z6346,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3263 127),Z7567,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4868 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1416,(R (R Z5532 u36 36) u96 96),Z1416,Z1416⟩,⟨(R u113 Z2530 113),Z6592,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3560,Z7686,Z3560,Z3560⟩⟩,⟨⟨(R u110 Z713 110),Z5043,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5763 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),Z6981,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3763⟩,⟨⟨Z961,(R (R (R Z5200 u22 22) u84 84) u86 86),Z961,Z961⟩,⟨(R u110 Z1955 110),Z6078,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u127 Z3056 127),(R (R Z7157 u74 74) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4112⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29325 ok29325)
