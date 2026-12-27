import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s33053 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 8707691946493453205524) (lf 57349)) (node (lf 10994736874783047434250) (lf 981886979388424216) (lf 8117477220718175928376) (lf 10994736874783047434250)) (node (lf 62128917192721) (lf 9298140914424935563348) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130791) (lf 122608700784708) (lf 16712130791) (lf 16712130791))) (node (node (lf 11342520455) (lf 102265857007674) (lf 846774590507466788) (lf 11342520455)) (node (lf 4094107685) (lf 954868679756480540) (lf 115456506216528) (lf 4094107685)) (node (lf 6510272537) (lf 1004403881369075724) (lf 6510272537) (lf 6510272537)) (node (lf 1056879) (lf 129757338304620) (lf 1056879) (lf 1056879))) (node (node (lf 10134659219) (lf 864770297587499024) (lf 8707755006783841157158) (lf 10134659219)) (node (lf 138001394393259) (lf 117659019247702) (lf 138001394393259) (lf 138001394393259)) (node (lf 843843) (lf 122607492284452) (lf 843843) (lf 843843)) (node (lf 3490073) (lf 1062924286635638792) (lf 3490073) (lf 3490073))) (node (node (lf 221199) (lf 8855364976076177129488) (lf 1062958370958917680) (lf 221199)) (node (lf 15503843527) (lf 981884780768084022) (lf 15503843527) (lf 15503843527)) (node (lf 68727060930667) (lf 6980100144) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293515) (lf 909804098328018956) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204359) (lf 864780748316999696) (lf 8707745989688981749780) (lf 1204359)) (node (lf 15839232140) (lf 1135020364117164056) (lf 8117450201319434911804) (lf 15839232140)) (node (lf 120410953375891) (lf 1117012562409160794) (lf 120410953375891) (lf 120410953375891)) (node (lf 140754200477880) (lf 111063492853834) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11476885643) (lf 95668451147822) (lf 990895278289027108) (lf 11476885643)) (node (lf 93694038668630720082395158) (lf 1080981565829988380) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439131) (lf 1062926485121916940) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056383) (lf 8117233999950018412552) (lf 2056383) (lf 2056383))) (node (node (lf 83418980732527781374738436) (lf 79171279880208) (lf 801734197529428010) (lf 83418980732527781374738436)) (node (lf 8389107741) (lf 8855256906177794457646) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 115455096930340) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 828739301008506892) (lf 3326245) (lf 3326245))) (node (node (lf 1564823) (lf 1134986279256850448) (lf 129750157590576) (lf 1564823)) (node (lf 120410416439435) (lf 9150539925943575281722) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 97862910869554) (lf 16175194343) (lf 16175194343)) (node (lf 3342675) (lf 882786895388770324) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2483200005) (lf 100059182293016) (lf 990873288862040084) (lf 2483200005)) (node (lf 1071961176664227982) (lf 131948912312344) (lf 909834884653596740) (lf 1071961176664227982)) (node (lf 6241820741) (lf 122604673597448) (lf 6241820741) (lf 6241820741)) (node (lf 16846315707) (lf 12818645072) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956875) (lf 963875884313002048) (lf 6979977252) (lf 9731956875)) (node (lf 4362543159) (lf 95668786692142) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 1004406080929234964) (lf 6510321749) (lf 6510321749)) (node (lf 8657969249) (lf 990866690986606600) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429905047) (lf 6715398548333900709904) (lf 1062942977796407338) (lf 14429905047)) (node (lf 96716463925156082222497824) (lf 7822347324439237607470) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449944167) (lf 1004400584578973734) (lf 7449944167) (lf 7449944167)) (node (lf 3375413) (lf 990868890009862156) (lf 3375413) (lf 3375413))) (node (node (lf 12953329809) (lf 100066832859160) (lf 8707773027779420438578) (lf 12953329809)) (node (lf 7315480589) (lf 8855392024062220468288) (lf 7315480589) (lf 7315480589)) (node (lf 111225344864161882050265136) (lf 105015709335608) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3539297) (lf 6567806583544469602324) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208302727) (lf 11274575900) (lf 909820588183601188) (lf 11208302727)) (node (lf 133603213598867) (lf 138549740404764) (lf 108859436433478) (lf 133603213598867)) (node (lf 117112082825364) (lf 74773770788872) (lf 117112082825364) (lf 117112082825364)) (node (lf 114852675792886373586534460) (lf 120953259155548) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 44533509398537) (lf 117658683703382) (lf 1062940778772693030) (lf 44533509398537)) (node (lf 136352328261814) (lf 954868685393788992) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 1004423673115541524) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 846751502105542664) (lf 3318163) (lf 3318163))) (node (node (lf 14698373275) (lf 7600896307069098344464) (lf 101162049536048) (lf 14698373275)) (node (lf 1614019) (lf 1116988373153349678) (lf 1614019) (lf 1614019)) (node (lf 1621361844068098150) (lf 122606955659306) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3408193) (lf 8707691942095406694412) (lf 3408193) (lf 3408193))) (node (node (lf 127005338443943) (lf 963865983540641816) (lf 846777890384609336) (lf 127005338443943)) (node (lf 131405532717255) (lf 8855392031758801862734) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 1004411581708681284) (lf 16846315731) (lf 16846315731)) (node (lf 3375473) (lf 81370840170516) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548869) (lf 3359103) (lf 7453331363877431509012) (lf 548869)) (node (lf 15772016811) (lf 927847081589604376) (lf 945857082321141816) (lf 15772016811)) (node (lf 102158438020456222141603906) (lf 9150666041026793046100) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 945864786217418822) (lf 16577880247) (lf 16577880247))) (node (node (lf 11342585993) (lf 117659019796566) (lf 97863514603556) (lf 11342585993)) (node (lf 7852204069) (lf 1116998268757737500) (lf 129749620686928) (lf 7852204069)) (node (lf 8120868889) (lf 891789698409218060) (lf 8120868889) (lf 8120868889)) (node (lf 1007711) (lf 6936606350433440595976) (lf 1007711) (lf 1007711))) (node (node (lf 12013723795) (lf 981863889643962384) (lf 990883183661285414) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 119858042503258) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 122608163455012) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 6789068428839538032652) (lf 3473693) (lf 3473693))) (node (node (lf 778255) (lf 954842292282884112) (lf 1062960569982206000) (lf 778255)) (node (lf 8486466157489704943750) (lf 9150666024534118629430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484331) (lf 7785406512) (lf 16980484331) (lf 16980484331)) (node (lf 3440975) (lf 76973599227916) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1597579) (lf 981874338628845584) (lf 8707754996888236507156) (lf 1597579)) (node (lf 26941189316623) (lf 1080980466318344216) (lf 990895278289190972) (lf 26941189316623)) (node (lf 8929188018558074372242) (lf 1117024657037197408) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17181909176) (lf 1004423676739420234) (lf 17181909176) (lf 17181909176))) (node (node (lf 1155085) (lf 1116988376039227438) (lf 107757508788260) (lf 1155085)) (node (lf 101717107957927) (lf 1135026961187029020) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 105013292859412) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 801715503818375176) (lf 1958111) (lf 1958111))) (node (node (lf 116558232961156) (lf 783718703803252752) (lf 8117414162626811232298) (lf 116558232961156)) (node (lf 16980123837) (lf 7822257252446690033710) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 122610311200804) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 990868890009763852) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627507527822) (lf 11274518552) (lf 828760194950823986) (lf 8191210140627507527822)) (node (lf 1053955576127045770) (lf 9150548933142830039098) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 105015306682418) (lf 16040943791) (lf 16040943791)) (node (lf 3293529) (lf 81370840072212) (lf 3293529) (lf 3293529)))) (node (node (node (lf 10000343173) (lf 105557411520536) (lf 81371645935636) (lf 10000343173)) (node (lf 62125695688721) (lf 1135039055815114776) (lf 107759924805700) (lf 62125695688721)) (node (lf 5704818709) (lf 860288693024784392) (lf 5704818709) (lf 5704818709)) (node (lf 9298289549712696230074) (lf 7785406544) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222795) (lf 1116998271643877440) (lf 120953259130916) (lf 11745222795)) (node (lf 66524816023607) (lf 864791195288076342) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 1004411578487455764) (lf 6510321693) (lf 6510321693)) (node (lf 17249050865) (lf 801715505831755784) (lf 17249050865) (lf 17249050865))) (node (node (lf 3825410057) (lf 7895990169053459496976) (lf 882803388063301680) (lf 3825410057)) (node (lf 106115557171361) (lf 954858784957300782) (lf 106115557171361) (lf 106115557171361)) (node (lf 7986798663) (lf 1004413778718703654) (lf 7986798663) (lf 7986798663)) (node (lf 3359031) (lf 801717704855011340) (lf 3359031) (lf 3359031))) (node (node (lf 352291) (lf 116559507521560) (lf 97863514849330) (lf 352291)) (node (lf 7315628113) (lf 8855401031261475225664) (lf 7315628113) (lf 7315628113)) (node (lf 140753663541484) (lf 1062972119954849848) (lf 140753663541484) (lf 140753663541484)) (node (lf 3309923) (lf 765693305882492948) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208417415) (lf 100066497314844) (lf 97859890708516) (lf 11208417415)) (node (lf 1089973376418857106) (lf 95663954444316) (lf 990902974870585418) (lf 1089973376418857106)) (node (lf 5839052823) (lf 74774576095240) (lf 5839052823) (lf 5839052823)) (node (lf 141304224653533) (lf 1062972122370768988) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 79724190736521) (lf 1080983768276009050) (lf 801731998506172454) (lf 79724190736521)) (node (lf 1531963) (lf 1080969474960392256) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 1062930883168428052) (lf 778319) (lf 778319)) (node (lf 3260681) (lf 846751504521461768) (lf 3260681) (lf 3260681))) (node (node (lf 51129237020685) (lf 9150422809263519252496) (lf 103359462211632) (lf 51129237020685)) (node (lf 1613893) (lf 9298276001523035996206) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 107758515421232) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 846753703544717324) (lf 3522881) (lf 3522881))) (node (node (lf 127005875364007) (lf 1116988373152940056) (lf 846777892800528440) (lf 127005875364007)) (node (lf 1071978770998050958) (lf 981897974907617358) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389566579) (lf 122608700489796) (lf 8389566579) (lf 8389566579)) (node (lf 3539313) (lf 7231925398996240449556) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 286739) (lf 3506559) (lf 846758100785922068) (lf 286739)) (node (lf 8633913991695749628042) (lf 105559559241752) (lf 101162855039032) (lf 8633913991695749628042)) (node (lf 102158438020456222074355730) (lf 9150566962934502342742) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9150697582724241866934) (lf 1004423676470984774) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5033271307) (lf 136350717468792) (lf 882806686598234148) (lf 5033271307)) (node (lf 7852236821) (lf 1117005965339246620) (lf 1062964968565866578) (lf 7852236821)) (node (lf 1549304248285167640) (lf 76972189941772) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2105595) (lf 666607514057605128) (lf 2105595) (lf 2105595))) (node (node (lf 14161436819) (lf 1134986279256260624) (lf 990883185271996454) (lf 14161436819)) (node (lf 35738222026781) (lf 136350717116512) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876131) (lf 108864469516324) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 7453151215494289850380) (lf 3408159) (lf 3408159))) (node (node (lf 1319055) (lf 963849491537641488) (lf 129749620490288) (lf 1319055)) (node (lf 13289160840) (lf 864793389479493690) (lf 13289160840) (lf 13289160840)) (node (lf 1135039063399416036) (lf 1004406082942500914) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178833) (lf 1062926485121990668) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 1116971880478433296) (lf 909808495569223700) (lf 1089541)) (node (lf 91277957943849737030778894) (lf 117654187327512) (lf 990895279094595644) (lf 91277957943849737030778894)) (node (lf 5704933445) (lf 12818571300) (lf 5704933445) (lf 5704933445)) (node (lf 8389615707) (lf 1062960569982378058) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946263557) (lf 1080963977066709046) (lf 107759924707364) (lf 1946263557)) (node (lf 135802102669479) (lf 1117024657037197340) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1004393986301149204) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 74772159692808) (lf 2105473) (lf 2105473))) (node (node (lf 3691192343) (lf 927833891879370768) (lf 882798992432857130) (lf 3691192343)) (node (lf 516155) (lf 9150422825756193669166) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 129749620613156) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 7231871351402665394188) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 116553869918232) (lf 846774594265645106) (lf 4362346525)) (node (lf 6241787979) (lf 1116994970223116346) (lf 6241787979) (lf 6241787979)) (node (lf 8855513644349823500462) (lf 122607492825138) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490139) (lf 6936723450620822208532) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221666949) (lf 117658683621400) (lf 846767993437601828) (lf 13221666949)) (node (lf 1369155862660497424) (lf 102265856147484) (lf 8707854102468317904964) (lf 1369155862660497424)) (node (lf 64327672045589) (lf 1004411577682149384) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926889558109) (lf 115461539561554) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 13892968591) (lf 113262784675918) (lf 7785480228) (lf 13892968591)) (node (lf 8120639513) (lf 1135007172930797622) (lf 8120639513) (lf 8120639513)) (node (lf 8389369885) (lf 105013293219860) (lf 8389369885) (lf 8389369885)) (node (lf 17248952513) (lf 801715508247674888) (lf 17248952513) (lf 17248952513))) (node (node (lf 1946378251) (lf 9297942718657935556624) (lf 1062947375842476080) (lf 1946378251)) (node (lf 1153027620231151800) (lf 963865984212058158) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 91266445205542) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 801717707270930444) (lf 3522871) (lf 3522871))) (node (node (lf 1466531) (lf 131952670539800) (lf 8707854092572713254962) (lf 1466531)) (node (lf 6241689613) (lf 1080969471202164800) (lf 6241689613) (lf 6241689613)) (node (lf 17181843694) (lf 909830485197799484) (lf 17181843694) (lf 17181843694)) (node (lf 3228009) (lf 801722100888240148) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13745036271623) (lf 117658683621404) (lf 108856349163556) (lf 13745036271623)) (node (lf 3825623061) (lf 100062001020956) (lf 990902975675990090) (lf 3825623061)) (node (lf 999917328870719638) (lf 1004384090159480844) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060609606910172) (lf 129755190755432) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 87970662170764) (lf 1117024659922944112) (lf 846767997195878438) (lf 87970662170764)) (node (lf 67623924883483) (lf 113260972736590) (lf 67623924883483) (lf 67623924883483)) (node (lf 6510321745) (lf 122605479559188) (lf 6510321745) (lf 6510321745)) (node (lf 3408145) (lf 990866690986868744) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736280076) (lf 7896071233846752313360) (lf 909834881834975280) (lf 85837127663781805736280076)) (node (lf 15369543813) (lf 8855301946572114755638) (lf 15369543813) (lf 15369543813)) (node (lf 15906726091) (lf 122609103093808) (lf 15906726091) (lf 15906726091)) (node (lf 3260741) (lf 882782499758440460) (lf 3260741) (lf 3260741))) (node (node (lf 8486322024707295297670) (lf 954863182198259736) (lf 8117450199120411656248) (lf 8486322024707295297670)) (node (lf 7583965263) (lf 9150666037728258162766) (lf 7583965263) (lf 7583965263)) (node (lf 8389566549) (lf 1004423676336767044) (lf 8389566549) (lf 8389566549)) (node (lf 3342709) (lf 801722105317441556) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1204357) (lf 89619861569552) (lf 882786896194338836) (lf 1204357)) (node (lf 15906349197) (lf 963883575726948376) (lf 990893080876646456) (lf 15906349197)) (node (lf 133605361361107) (lf 9150666042126304673878) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121131065) (lf 1062972120894373958) (lf 8121131065) (lf 8121131065))) (node (node (lf 11476770955) (lf 864786796906020910) (lf 101162049536036) (lf 11476770955)) (node (lf 1499191) (lf 1080980466318344220) (lf 129750157590632) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 990868890211549196) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105535) (lf 6936642379230459625480) (lf 2105535) (lf 2105535))) (node (node (lf 1946361877) (lf 837748699420655632) (lf 909820588183650346) (lf 1946361877)) (node (lf 68723570860061) (lf 1135043456814514296) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 111057050353700) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 8707529812508821061644) (lf 3195173) (lf 3195173))) (node (node (lf 1269903) (lf 9150566924451595370512) (lf 1062970465587003440) (lf 1269903)) (node (lf 6107553867) (lf 927843784262795322) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 891810589130145842) (lf 7584211023) (lf 7584211023)) (node (lf 3162451) (lf 81367081975828) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630585349) (lf 10938974232) (lf 81370840432660) (lf 4630585349)) (node (lf 131403384938639) (lf 119853210615832) (lf 909834882237677636) (lf 131403384938639)) (node (lf 51132995624981) (lf 666607518017028104) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599019) (lf 122609640030288) (lf 16980599019) (lf 16980599019))) (node (node (lf 1171471) (lf 1080966176089964602) (lf 111057654333476) (lf 1171471)) (node (lf 9076653869361651925142) (lf 837765199477293102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 122605479002132) (lf 6241869909) (lf 6241869909)) (node (lf 8658067521) (lf 801715503818473480) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159251) (lf 92368641196048) (lf 8707773023381373927466) (lf 12282159251)) (node (lf 1564859) (lf 864786792409727022) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 14966226980) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 846753699786522636) (lf 3211569) (lf 3211569))) (node (node (lf 6509830169) (lf 131948911755288) (lf 882803391284674610) (lf 6509830169)) (node (lf 7315480645) (lf 927847082797678656) (lf 7315480645) (lf 7315480645)) (node (lf 62129722695729) (lf 1004411580903374904) (lf 62129722695729) (lf 62129722695729)) (node (lf 3440993) (lf 8117315071340380995604) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764803079) (lf 131952334995480) (lf 91267250044964) (lf 4764803079)) (node (lf 92487031319406406267060242) (lf 119858042454044) (lf 1062957271984472132) (lf 92487031319406406267060242)) (node (lf 117112149942421) (lf 990896930509520904) (lf 117112149942421) (lf 117112149942421)) (node (lf 68726792364093) (lf 115461539659858) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 26939175854089) (lf 116559172075604) (lf 882796790993518630) (lf 26939175854089)) (node (lf 136901614297257) (lf 1080966176425508922) (lf 136901614297257) (lf 136901614297257)) (node (lf 138553297944788) (lf 945837291984273428) (lf 138553297944788) (lf 138553297944788)) (node (lf 3195139) (lf 8707691939896383438856) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 819734303461523472) (lf 891813885987192880) (lf 12550627475)) (node (lf 565315) (lf 8855419035764380090414) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 122606687518758) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506491) (lf 828739302619283468) (lf 3506491) (lf 3506491))) (node (node (lf 10847144907794593103878) (lf 837765192095219736) (lf 1062947376379822130) (lf 10847144907794593103878)) (node (lf 1695823) (lf 9298239982621621616704) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 105015977869372) (lf 7852679219) (lf 7852679219)) (node (lf 3178861) (lf 891794094777827348) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1188963496839159814) (lf 131952334995484) (lf 6979715108) (lf 1188963496839159814)) (node (lf 7852236851) (lf 102261024309276) (lf 1062960570519355466) (lf 7852236851)) (node (lf 6510272597) (lf 1004393985764278284) (lf 6510272597) (lf 6510272597)) (node (lf 1139548160517701820) (lf 7785480287) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1543675923) (lf 92368640606224) (lf 8707745999584586399782) (lf 1543675923)) (node (lf 94905178124558541550600218) (lf 116559507619924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 12818186276) (lf 876645) (lf 876645)) (node (lf 3277077) (lf 945830696323792904) (lf 3277077) (lf 3277077))) (node (node (lf 270359) (lf 9298023783451228373008) (lf 1062957271447273520) (lf 270359)) (node (lf 12027664488512300269574) (lf 7896161326730020814902) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250187) (lf 115461539381296) (lf 16846250187) (lf 16846250187)) (node (lf 3211591) (lf 909804095912099852) (lf 3211591) (lf 3211591))) (node (node (lf 101166412513416) (lf 864793387331960856) (lf 7453376419664914595896) (lf 101166412513416)) (node (lf 62127843434513) (lf 963886874932985940) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147447) (lf 1062957271447494724) (lf 8121147447) (lf 8121147447)) (node (lf 3449251) (lf 828743700665794580) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 828743703081713684) (lf 90117)) (node (lf 10994736881380117200906) (lf 102261024309272) (lf 909828286778523704) (lf 10994736881380117200906)) (node (lf 12396716473473078771728) (lf 1080980466318442580) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130775) (lf 909835982755938374) (lf 16712130775) (lf 16712130775))) (node (node (lf 92918464454789) (lf 105564391079971) (lf 882803388063301668) (lf 92918464454789)) (node (lf 4094107669) (lf 963875879145439260) (lf 120953259130960) (lf 4094107669)) (node (lf 8120885273) (lf 1004406080392364044) (lf 8120885273) (lf 8120885273)) (node (lf 1056863) (lf 630578717038575624) (lf 1056863) (lf 1056863))) (node (node (lf 10403094675) (lf 927820693310210064) (lf 909818389563260966) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 1080981569588297814) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843811) (lf 105015708942372) (lf 843811) (lf 843811)) (node (lf 3375389) (lf 666609713080860684) (lf 3375389) (lf 3375389))) (node (node (lf 778267) (lf 9150512881256066826256) (lf 108859436351536) (lf 778267)) (node (lf 13893165191) (lf 1080963973644025910) (lf 13893165191) (lf 13893165191)) (node (lf 8389533805) (lf 14966128688) (lf 8389533805) (lf 8389533805)) (node (lf 3391821) (lf 990868890010124300) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335431) (lf 927831143100301328) (lf 882786898610257940) (lf 1335431)) (node (lf 1433647) (lf 963886874261880856) (lf 882808888037507132) (lf 1433647)) (node (lf 133605092909203) (lf 1135026961187078234) (lf 133605092909203) (lf 133605092909203)) (node (lf 140754200477880) (lf 122609103142986) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13624369291) (lf 95663954616366) (lf 103361072824356) (lf 13624369291)) (node (lf 93696104730989123407855654) (lf 1117010363385823260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 1062972117002059788) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 8707529810309797806088) (lf 2023663) (lf 2023663))) (node (node (lf 10000416900) (lf 1080943082922541072) (lf 801734199945347114) (lf 10000416900)) (node (lf 12953559227) (lf 9150404811357684154414) (lf 12953559227) (lf 12953559227)) (node (lf 8929278100447367282850) (lf 122609640030244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 882782497342259212) (lf 3162407) (lf 3162407))) (node (node (lf 1826967) (lf 9150666003643397701648) (lf 6936804531906789441586) (lf 1826967)) (node (lf 129207314768011) (lf 9298113878533520130106) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194319) (lf 122607492530226) (lf 16175194319) (lf 16175194319)) (node (lf 3178841) (lf 909808493555646484) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630683653) (lf 100060054863896) (lf 8707854076080038838292) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 136347495694360) (lf 990899676335702084) (lf 8781505959233624260750)) (node (lf 7852499029) (lf 1004393985495842824) (lf 7852499029) (lf 7852499029)) (node (lf 16846250203) (lf 14966128720) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956871) (lf 981890282822516800) (lf 129749620490276) (lf 9731956871)) (node (lf 3825655833) (lf 1080959579355742254) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057749) (lf 882786897200971796) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657969217) (lf 1062924286098276360) (lf 8657969217) (lf 8657969217))) (node (node (lf 963870385950048390) (lf 6862972500923845558288) (lf 1062942978333311018) (lf 963870385950048390)) (node (lf 96718788228421268288241696) (lf 927837187193028654) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986815079) (lf 1004403883113906214) (lf 7986815079) (lf 7986815079)) (node (lf 3391797) (lf 1062926485121531916) (lf 3391797) (lf 3391797))) (node (node (lf 12886220944) (lf 102265856147480) (lf 909824989048946738) (lf 12886220944)) (node (lf 6241787973) (lf 9150539929242110165056) (lf 6241787973) (lf 6241787973)) (node (lf 111225898279995991998988336) (lf 101162049855544) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3162467) (lf 6936741465019331723284) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355786375) (lf 11275624476) (lf 93463857414180) (lf 13355786375)) (node (lf 837769598262853778) (lf 819750793317302300) (lf 990900777458040902) (lf 837769598262853778)) (node (lf 120960574849172) (lf 122604674154504) (lf 120960574849172) (lf 120960574849172)) (node (lf 139105067180253) (lf 122610311299164) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 82209907356971112272592904) (lf 1080981569252753494) (lf 91267250126886) (lf 82209907356971112272592904)) (node (lf 136351858475176) (lf 963875884648546368) (lf 136351858475176) (lf 136351858475176)) (node (lf 794719) (lf 105013293416468) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 7748479262460251439112) (lf 3326211) (lf 3326211))) (node (node (lf 981886983751221386) (lf 7822257235954015617040) (lf 1062950674377408560) (lf 981886983751221386)) (node (lf 1630403) (lf 1135002771931267118) (lf 1630403) (lf 1630403)) (node (lf 1621361844068098148) (lf 105014769909802) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3440961) (lf 828739305035202572) (lf 3440961) (lf 3440961))) (node (node (lf 100616656707719) (lf 981880382318559256) (lf 8117414170323392626744) (lf 100616656707719)) (node (lf 113813078204559) (lf 963883576398102606) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 909834883244310596) (lf 16846315699) (lf 16846315699)) (node (lf 3457393) (lf 1062930883168043028) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 90119) (lf 3383707) (lf 846758099175309332) (lf 90119)) (node (lf 12550758539) (lf 954868679756480536) (lf 990893079265935416) (lf 12550758539)) (node (lf 102157552558725185994768402) (lf 9298239993616737894484) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 945864779774967878) (lf 16577781975) (lf 16577781975))) (node (node (lf 756683911430455428) (lf 119858043052122) (lf 1062947375842476068) (lf 756683911430455428)) (node (lf 7852204053) (lf 1135012667535654940) (lf 7785480272) (lf 7852204053)) (node (lf 8120967193) (lf 1004411577950584844) (lf 8120967193) (lf 8120967193)) (node (lf 974943) (lf 7231754255613330292744) (lf 974943) (lf 974943))) (node (node (lf 14161207443) (lf 79171279847440) (lf 91266445082662) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 1080983768611553370) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 107764957872164) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 6936642381429482881036) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614215221262) (lf 8855391997673941401616) (lf 115454224498736) (lf 86441664369572614215221262)) (node (lf 13356277897) (lf 9298276005921082507318) (lf 13356277897) (lf 13356277897)) (node (lf 16175177957) (lf 14966226992) (lf 16175177957) (lf 16175177957)) (node (lf 3457359) (lf 990868890815528972) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335443) (lf 89619862126608) (lf 891794097865015316) (lf 1335443)) (node (lf 25841409253391) (lf 1117009263874179096) (lf 103361072988220) (lf 25841409253391)) (node (lf 8929206032956583854226) (lf 1135039055815114848) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2056315) (lf 111057654505546) (lf 2056315) (lf 2056315))) (node (node (lf 15944059559947) (lf 1135002774548742190) (lf 990899676335603748) (lf 15944059559947)) (node (lf 101717107957911) (lf 131948912312348) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 81370236092436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 846751500763168776) (lf 1958079) (lf 1958079))) (node (node (lf 116558232961156) (lf 819747500822282256) (lf 846770196219133994) (lf 116558232961156)) (node (lf 138551351550138) (lf 7896044228741662457902) (lf 138551351550138) (lf 138551351550138)) (node (lf 7047258181) (lf 12818645028) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 76972793561100) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 95660598853656) (lf 828760195756130354) (lf 1318945)) (node (lf 1053962173196812426) (lf 981886979791339578) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 1062954527366152242) (lf 16040911055) (lf 16040911055)) (node (lf 3359067) (lf 1062930883167944724) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 105564055535640) (lf 1062930883705405460) (lf 13221568645)) (node (lf 62126769446929) (lf 1135043453861691416) (lf 8707809066472044118084) (lf 62126769446929)) (node (lf 7852433429) (lf 882810539452432392) (lf 7852433429) (lf 7852433429)) (node (lf 2072701) (lf 14966227024) (lf 2072701) (lf 2072701))) (node (node (lf 13892706443) (lf 1135012670153392192) (lf 1062970465587003428) (lf 13892706443)) (node (lf 66524279136281) (lf 100066833203254) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 909832138022010900) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050817) (lf 7748434226463977652232) (lf 17249050817) (lf 17249050817))) (node (node (lf 84626873552489231146975240) (lf 783705506442493968) (lf 97861903990832) (lf 84626873552489231146975240)) (node (lf 141300197728441) (lf 8855392014166615818286) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 122606687223846) (lf 6912794663) (lf 6912794663)) (node (lf 3408183) (lf 8117369110137863028748) (lf 3408183) (lf 3408183))) (node (node (lf 417827) (lf 117659019165720) (lf 1062947375842721842) (lf 417827)) (node (lf 6241787917) (lf 9150548936441364922432) (lf 6241787917) (lf 6241787917)) (node (lf 140753663541484) (lf 105015709433912) (lf 140753663541484) (lf 140753663541484)) (node (lf 3342691) (lf 8117333085738890510356) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355901063) (lf 102265520603164) (lf 101158828245028) (lf 13355901063)) (node (lf 8929061901273685835922) (lf 1080959575597105180) (lf 111057654382666) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 122604674252808) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224653501) (lf 120959097798748) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88520417976457) (lf 131952334995552) (lf 801732000922091558) (lf 88520417976457)) (node (lf 33539064487979) (lf 1116998271979421760) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 1062972117538930708) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 882780299124572168) (lf 3293449) (lf 3293449))) (node (node (lf 85835946946058649289785356) (lf 9297996761853464100880) (lf 103361072824368) (lf 85835946946058649289785356)) (node (lf 11953940565910645915652) (lf 7822257256844736544822) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 122608834625584) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 7453367388276404027404) (lf 3547567) (lf 3547567))) (node (node (lf 6715398561535624495238) (lf 1135002771930857496) (lf 7453367412465659838520) (lf 6715398561535624495238)) (node (lf 1071978770998018190) (lf 1080977167783559246) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389599349) (lf 945863680263340100) (lf 8389599349) (lf 8389599349)) (node (lf 3178869) (lf 801722102901522452) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 8707709960891962720276) (lf 77978150488493595035746308)) (node (lf 12684976269) (lf 1080969471201902616) (lf 8707809059874974351416) (lf 12684976269)) (node (lf 120410953392339) (lf 1080981565830070358) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 108864469794886) (lf 2039929) (lf 2039929))) (node (node (lf 5033517067) (lf 138549740724348) (lf 909828284765110308) (lf 5033517067)) (node (lf 7852040213) (lf 963886874261880860) (lf 1062970465587101788) (lf 7852040213)) (node (lf 1549304248956272664) (lf 122604942393356) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2105591) (lf 666607514862911496) (lf 2105591) (lf 2105591))) (node (node (lf 7748434236364146507923) (lf 92368640638992) (lf 1062940778773151782) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 138549740404832) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 108858027065380) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 666609716033650700) (lf 3440927) (lf 3440927))) (node (node (lf 1564833) (lf 8855401004873196158992) (lf 7785283632) (lf 1564833)) (node (lf 1622152) (lf 8855301948771138011194) (lf 1622152) (lf 1622152)) (node (lf 1957999) (lf 882810542271004722) (lf 1957999) (lf 1957999)) (node (lf 3211601) (lf 76973599424524) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 1116982327450206224) (lf 8707773011286746021908) (lf 872488965)) (node (lf 96218744414351) (lf 1080981565829988376) (lf 990895279899902012) (lf 96218744414351)) (node (lf 7852433491) (lf 12818743391) (lf 7852433491) (lf 7852433491)) (node (lf 8389615675) (lf 1062972121162809418) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940491) (lf 1116992774085738550) (lf 1062958370958917668) (lf 9731940491)) (node (lf 100617327796375) (lf 1135039055815114780) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 860280997248581652) (lf 6510321755) (lf 6510321755)) (node (lf 8658067577) (lf 74773770305544) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838675991) (lf 954855489643642896) (lf 8707746001783609655338) (lf 5838675991)) (node (lf 516151) (lf 9297996778346138517550) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 129757338239012) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 7231889365801174908940) (lf 3359023) (lf 3359023))) (node (node (lf 6509830173) (lf 117653515763736) (lf 882803388868755506) (lf 6509830173)) (node (lf 7315529803) (lf 1135009369001033786) (lf 7315529803) (lf 7315529803)) (node (lf 1974385) (lf 1004406083345154104) (lf 1974385) (lf 1974385)) (node (lf 3318163) (lf 7231871355800711905300) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 117660831105048) (lf 882796790993436708) (lf 1105927)) (node (lf 1369155863667154960) (lf 105564391079964) (lf 990899677946413124) (lf 1369155863667154960)) (node (lf 64327135043605) (lf 122604673957896) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366109) (lf 115455701016658) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7600842263877932630150) (lf 1080977171206242382) (lf 129750157590564) (lf 7600842263877932630150)) (node (lf 66524816023577) (lf 864793394311331898) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766869) (lf 81370236452884) (lf 139103053766869) (lf 139103053766869)) (node (lf 1157563659344281792) (lf 6936804508817045258248) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 3959660571) (lf 7084369458605781860368) (lf 97864319909936) (lf 3959660571)) (node (lf 9445602264933595545760) (lf 8855401021365870575662) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781927) (lf 1062972118746890278) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 7231952416195958210572) (lf 3359035) (lf 3359035))) (node (node (lf 1315106069256880132) (lf 136350717116440) (lf 990889782341763122) (lf 1315106069256880132)) (node (lf 7315431437) (lf 1116998268757999680) (lf 7315431437) (lf 7315431437)) (node (lf 17181843692) (lf 103360469008444) (lf 17181843692) (lf 17181843692)) (node (lf 3260777) (lf 828743699055116308) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9739988966106397196292) (lf 119857706909724) (lf 111055640854564) (lf 9739988966106397196292)) (node (lf 7852204083) (lf 1080963973643681820) (lf 8707854105766852788298) (lf 7852204083)) (node (lf 1108007568553951382) (lf 105012755988492) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606910140) (lf 129749620686943) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 87970662170760) (lf 1135039058432458864) (lf 7453367402570055188518) (lf 87970662170760)) (node (lf 94902964506261946789871642) (lf 1080977171541786702) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8657838173) (lf 105014500835364) (lf 8657838173) (lf 8657838173)) (node (lf 3457297) (lf 74773770665992) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663780156267462668) (lf 864770299735310352) (lf 107757508788272) (lf 85837127663780156267462668)) (node (lf 1026937276495052932) (lf 9150449851752004452406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726059) (lf 5369225264) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 8707745985290935238668) (lf 3293509) (lf 3293509))) (node (node (lf 101716168335497) (lf 100062001020952) (lf 882806689014251576) (lf 101716168335497)) (node (lf 5436465169) (lf 9298239990318203011150) (lf 5436465169) (lf 5436465169)) (node (lf 112434676557187077582389332) (lf 107764958167108) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3252619) (lf 6936804515414115024916) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 92369916657680) (lf 7748515297854340235284) (lf 1335429)) (node (lf 12617859212) (lf 113256140750872) (lf 1062950674377801784) (lf 12617859212)) (node (lf 120410819158163) (lf 9298239994716249522262) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121032761) (lf 108864469893190) (lf 8121032761) (lf 8121032761))) (node (node (lf 13624254603) (lf 963865988708352046) (lf 1062950674377408548) (lf 13624254603)) (node (lf 30239992635415) (lf 1117009263874179100) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 1004423672578670604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 7231790284410349322248) (lf 2056439) (lf 2056439))) (node (node (lf 5704458261) (lf 864770297587531792) (lf 93463857463338) (lf 5704458261)) (node (lf 4362575901) (lf 7084369475098456277038) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 122609103093796) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 666609718449569804) (lf 3227941) (lf 3227941))) (node (node (lf 1564827) (lf 9298140877041540218896) (lf 120954064437296) (lf 1564827)) (node (lf 50033081278475) (lf 8855364999165921312826) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 1004411580500721714) (lf 7584210991) (lf 7584210991)) (node (lf 3195219) (lf 801722100888141844) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1409392645) (lf 11275624472) (lf 1062930883168305172) (lf 1409392645)) (node (lf 855780147877691534) (lf 1080983764853276696) (lf 8117477227315245695044) (lf 855780147877691534)) (node (lf 64327135158341) (lf 1004384089891045384) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599003) (lf 120959097602128) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 1080966172667043898) (lf 1062960569982205988) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 864786797241565230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369947) (lf 860285395295158292) (lf 8389369947) (lf 8389369947)) (node (lf 8658034801) (lf 828737101985349640) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642899) (lf 1080956279210246160) (lf 909820591002435626) (lf 14429642899)) (node (lf 1564855) (lf 8855301942174068244526) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 1004396186532397094) (lf 15906676933) (lf 15906676933)) (node (lf 3244337) (lf 882782497342357516) (lf 3244337) (lf 3244337))) (node (node (lf 4362346513) (lf 136347495137304) (lf 8707755013380910923826) (lf 4362346513)) (node (lf 5033730061) (lf 8855365002464456196160) (lf 5033730061) (lf 5033730061)) (node (lf 62129722499121) (lf 1004413779926663224) (lf 62129722499121) (lf 62129722499121)) (node (lf 3473761) (lf 8707610881700160389140) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4765048839) (lf 131948912074776) (lf 801734195516096548) (lf 4765048839)) (node (lf 102816619585683) (lf 11275075612) (lf 909835981749305414) (lf 102816619585683)) (node (lf 121510330671253) (lf 990866691188293640) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672658419772) (lf 115456506323026) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 26939175837705) (lf 116561319559252) (lf 91264834207782) (lf 26939175837705)) (node (lf 136902151184553) (lf 1116994973444538426) (lf 136902151184553) (lf 136902151184553)) (node (lf 16913244378) (lf 1004418175557320724) (lf 16913244378) (lf 16913244378)) (node (lf 3219847) (lf 828737106011947016) (lf 3219847) (lf 3219847))) (node (node (lf 14698111123) (lf 8855256889685120040976) (lf 909828284765110320) (lf 14698111123)) (node (lf 581699) (lf 9150566940944269787182) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 860285396771553322) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522875) (lf 7748461250260765179916) (lf 3522875) (lf 3522875))) (node (node (lf 10847144912192639614982) (lf 864786790262095896) (lf 7231970454783723536440) (lf 10847144912192639614982)) (node (lf 44535523139655) (lf 9298276011418640646208) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332435) (lf 103361878417468) (lf 8255332435) (lf 8255332435)) (node (lf 3244397) (lf 909808493555744788) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1188963496839159812) (lf 136350381572124) (lf 129749620228132) (lf 1188963496839159812)) (node (lf 3422855189) (lf 1080966172666970140) (lf 990907372917112912) (lf 3422855189)) (node (lf 8120885333) (lf 105012756086796) (lf 8120885333) (lf 8120885333)) (node (lf 1153060608667254972) (lf 14966227048) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 3422724115) (lf 783705503086870544) (lf 882796794214907942) (lf 3422724115)) (node (lf 103916399648939) (lf 1080980470076670036) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 6375735332) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 990866692597579784) (lf 3326229) (lf 3326229))) (node (node (lf 270351) (lf 7822347307946563190800) (lf 107759924707376) (lf 270351)) (node (lf 12027736546106338197510) (lf 954863183003811894) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 120959097602096) (lf 16846250155) (lf 16846250155)) (node (lf 3260743) (lf 8117477196528920117260) (lf 3260743) (lf 3260743))) (node (node (lf 12349415560) (lf 927843783054671896) (lf 891813886658396216) (lf 12349415560)) (node (lf 7584096337) (lf 8855401042256591503444) (lf 7584096337) (lf 7584096337)) (node (lf 7986896951) (lf 1062972120760156228) (lf 7986896951) (lf 7986896951)) (node (lf 3187075) (lf 7748461254658811691028) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 7231970434992514236436) (lf 155653)) (node (lf 12550791339) (lf 1080966172666970136) (lf 8707773031077955321912) (lf 12550791339)) (node (lf 1728595) (lf 1117009263874277460) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 1004413780866187334) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731907717) (lf 105564391891008) (lf 97861903990820) (lf 9731907717)) (node (lf 7852236857) (lf 105559559241756) (lf 1062970465587003472) (lf 7852236857)) (node (lf 8120967253) (lf 882782499154460684) (lf 8120967253) (lf 8120967253)) (node (lf 1007735) (lf 6567671468958578475016) (lf 1007735) (lf 1007735))) (node (node (lf 12013707411) (lf 954842291477086224) (lf 8707773021182350671910) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 1117010366607327318) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942115) (lf 122607894986788) (lf 942115) (lf 942115)) (node (lf 3391773) (lf 666609713886167052) (lf 3391773) (lf 3391773))) (node (node (lf 188431) (lf 9298086833846011674640) (lf 111056043720752) (lf 188431)) (node (lf 15503909063) (lf 1116992771199860790) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314408036) (lf 129749620613168) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359055) (lf 76972793921548) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1204363) (lf 954852740864573456) (lf 7453376399873705295892) (lf 1204363)) (node (lf 26941189349415) (lf 981901273039798296) (lf 882808888842813500) (lf 26941189349415)) (node (lf 133605361344659) (lf 9150666044325327929434) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712122552) (lf 945866985240674378) (lf 16712122552) (lf 16712122552))) (node (node (lf 13624500363) (lf 107214061436974) (lf 103361878130724) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 119853210615836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 76973599350796) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023647) (lf 666607519426314248) (lf 2023647) (lf 2023647))) (node (node (lf 116558232961156) (lf 1116971880478375952) (lf 6936804527508742930474) (lf 116558232961156)) (node (lf 139101174472891) (lf 9297978763947629002798) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 120959097602084) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 909804095509135372) (lf 3211559) (lf 3211559))) (node (node (lf 1564815) (lf 9298239956233342550032) (lf 828760193340211250) (lf 1564815)) (node (lf 1053962173398212802) (lf 963872581281824826) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 945860937054306354) (lf 16175194287) (lf 16175194287)) (node (lf 3211609) (lf 81369229459476) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630814725) (lf 102265520603160) (lf 990873289667346452) (lf 4630814725)) (node (lf 35737416622097) (lf 138546787385368) (lf 107759119499332) (lf 35737416622097)) (node (lf 6241820693) (lf 860280996443275272) (lf 6241820693) (lf 6241820693)) (node (lf 16846250171) (lf 129749620613200) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745239183) (lf 105564055797824) (lf 7785283620) (lf 11745239183)) (node (lf 8120639543) (lf 1116988376374771758) (lf 8120639543) (lf 8120639543)) (node (lf 53332555767837) (lf 891817739512496148) (lf 53332555767837) (lf 53332555767837)) (node (lf 8657838145) (lf 74774575710216) (lf 8657838145) (lf 8657838145))) (node (node (lf 1677893641) (lf 7084333429808762830864) (lf 828760191729549360) (lf 1677893641)) (node (lf 96718788228421268288176160) (lf 9150512897748741242926) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274567) (lf 1004410480183771174) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 76973598965772) (lf 3424565) (lf 3424565))) (node (node (lf 303139) (lf 105564391079960) (lf 945853783786258482) (lf 303139)) (node (lf 7315529797) (lf 9298113881832055013440) (lf 7315529797) (lf 7315529797)) (node (lf 111225898279995991730552880) (lf 122607895380024) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3195235) (lf 7231889370199221420052) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208351879) (lf 11274838044) (lf 1062942977795899428) (lf 11208351879)) (node (lf 1089973376620322978) (lf 864786790262095900) (lf 1062958370959196230) (lf 1089973376620322978)) (node (lf 1761367) (lf 1062954524547579912) (lf 1761367) (lf 1761367)) (node (lf 139105067180221) (lf 1062970465587003455) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 82209907429036952849072140) (lf 1117010366271782998) (lf 6936777503711955402790) (lf 82209907429036952849072140)) (node (lf 1116998273120780456) (lf 981890283158061120) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778331) (lf 81370840555540) (lf 778331) (lf 778331)) (node (lf 3178761) (lf 8117414143935113560072) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 837748701971038224) (lf 101162854842416) (lf 15944730714125)) (node (lf 1663171) (lf 9150666020136072118318) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 105015306240048) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 846753701128798220) (lf 3473729) (lf 3473729))) (node (node (lf 127005875314855) (lf 95663954444312) (lf 846777891995222072) (lf 127005875314855)) (node (lf 1071978770998051014) (lf 8855401038958056620110) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 1004413780731969604) (lf 16309182643) (lf 16309182643)) (node (lf 3482023) (lf 81371645476884) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3408255) (lf 7748479269057321205780) (lf 155655)) (node (lf 15772115115) (lf 963875879145439256) (lf 101162049732664) (lf 15772115115)) (node (lf 102158438002440724053245970) (lf 9298276022413756923988) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 1004418178912763974) (lf 16577781943) (lf 16577781943))) (node (node (lf 1138699) (lf 11275624544) (lf 97864319909924) (lf 1138699)) (node (lf 4093943829) (lf 113256140750876) (lf 129750157590608) (lf 4093943829)) (node (lf 1549304248956272724) (lf 909804096918732812) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 909407) (lf 8117197971152999383048) (lf 909407) (lf 909407))) (node (node (lf 12013756563) (lf 1080943082922508304) (lf 1062940778772955174) (lf 12013756563)) (node (lf 1548349) (lf 1117012565630582874) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 107758515421220) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 7231790286609372577804) (lf 3522845) (lf 3522845))) (node (node (lf 1319067) (lf 9150539902853831098384) (lf 120952453726256) (lf 1319067)) (node (lf 1622212) (lf 7822284280641524072506) (lf 1622212) (lf 1622212)) (node (lf 16980517101) (lf 860288695843356722) (lf 16980517101) (lf 16980517101)) (node (lf 3490127) (lf 8707854071681992327180) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597587) (lf 107212048171024) (lf 909808493958610964) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 1135023662652096536) (lf 1062952873400860732) (lf 91277957943850287122169870)) (node (lf 8929206034056095482002) (lf 1135043453861691488) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615731) (lf 122609103339594) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946263563) (lf 864791194952532022) (lf 107759119400996) (lf 1946263563)) (node (lf 135802102669491) (lf 136347495694364) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 122605478903828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1827007) (lf 891787497707962376) (lf 1827007) (lf 1827007))) (node (node (lf 14228299908) (lf 837761899331797008) (lf 7453367404769078444074) (lf 14228299908)) (node (lf 1564735) (lf 837765194645454894) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 6980100132) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 1062926485121433612) (lf 3195179) (lf 3195179))) (node (node (lf 2214830105) (lf 105557411463192) (lf 846774591849726002) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 9150566947541339553850) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 105015306780722) (lf 16040911023) (lf 16040911023)) (node (lf 3391835) (lf 81371645378580) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 116561319460888) (lf 91262686642212) (lf 10000375941)) (node (lf 1369129474381430800) (lf 95668786282524) (lf 945863681672626244) (lf 1369129474381430800)) (node (lf 64327672045637) (lf 1004410478170505224) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732084845) (lf 990907373118521426) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11745222791) (lf 981897979403911246) (lf 120954064437284) (lf 11745222791)) (node (lf 4362543129) (lf 1080963977402253366) (lf 4362543129) (lf 4362543129)) (node (lf 6241820701) (lf 909808494965243924) (lf 6241820701) (lf 6241820701)) (node (lf 17249018097) (lf 801715507442368520) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269787) (lf 8855220860888101011472) (lf 990889780730806320) (lf 1269787)) (node (lf 141300197728417) (lf 9150539919346505515054) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040911047) (lf 1004418176765280294) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 801717706465624076) (lf 3424567) (lf 3424567))) (node (node (lf 1368227) (lf 119858042454040) (lf 97864320155698) (lf 1368227)) (node (lf 7315529741) (lf 9298122889031309770816) (lf 7315529741) (lf 7315529741)) (node (lf 16175186156) (lf 122607895478328) (lf 16175186156) (lf 16175186156)) (node (lf 3178857) (lf 8707628896098669903892) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 105564055535644) (lf 103358119936036) (lf 13356032135)) (node (lf 4094107699) (lf 1116988373152940060) (lf 1062960569982255178) (lf 4094107699)) (node (lf 118211661586583) (lf 860268902083624972) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224522429) (lf 120954064461916) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 720655664502898824) (lf 136350381572192) (lf 6936804525309719674918) (lf 720655664502898824)) (node (lf 32439015923739) (lf 1135012670488936512) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 105013293514772) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 891787500795248648) (lf 3326217) (lf 3326217))) (node (node (lf 85837127537679366701088780) (lf 7600923328666862616592) (lf 1062952873400696880) (lf 85837127537679366701088780)) (node (lf 15369674949) (lf 837769592691966006) (lf 15369674949) (lf 15369674949)) (node (lf 16040960235) (lf 111063492804656) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 882782498147827724) (lf 3178821) (lf 3178821))) (node (node (lf 8486285992611741450374) (lf 837769590141796376) (lf 882806687403638840) (lf 8486285992611741450374)) (node (lf 8781650092016033906830) (lf 1117005965339394126) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121131093) (lf 1004418178778546244) (lf 8121131093) (lf 8121131093)) (node (lf 3195253) (lf 801722104512135188) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1106053) (lf 105564055560256) (lf 846758101591228436) (lf 1106053)) (node (lf 15906349227) (lf 1116998268757737496) (lf 945857084602859576) (lf 15906349227)) (node (lf 133605092925651) (lf 1117010363385905238) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121131113) (lf 108858631249990) (lf 8121131113) (lf 8121131113))) (node (node (lf 9597722763) (lf 819750800632234030) (lf 101160438923300) (lf 9597722763)) (node (lf 11363716799950966112292) (lf 981901273039798300) (lf 120954064535644) (lf 11363716799950966112292)) (node (lf 1794139) (lf 945832893937762316) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 6567707497755597504520) (lf 2105583) (lf 2105583))) (node (node (lf 1220629) (lf 783705503086903312) (lf 1062940779310055462) (lf 1220629)) (node (lf 4094124061) (lf 1117024660258488432) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 122608834625572) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 7748299120674179547148) (lf 3490079) (lf 3490079))) (node (node (lf 1826977) (lf 9150548910053085855760) (lf 1062964968028782640) (lf 1826977)) (node (lf 1605768) (lf 9150449853951027707962) (lf 1605768) (lf 1605768)) (node (lf 7584211051) (lf 1004410480989077554) (lf 7584211051) (lf 7584211051)) (node (lf 3244369) (lf 1062926485658894348) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 1116971880478695440) (lf 909808496374530068) (lf 1409359877)) (node (lf 131403384971431) (lf 1117010363385823256) (lf 1062952873401057340) (lf 131403384971431)) (node (lf 5704933397) (lf 860264503768612872) (lf 5704933397) (lf 5704933397)) (node (lf 8255135803) (lf 111058459811914) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731940485) (lf 864793393975787578) (lf 111056043720740) (lf 9731940485)) (node (lf 7010591510958326464662) (lf 1135043453861691420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057755) (lf 1004396185324437524) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067569) (lf 1062924286098178056) (lf 8658067569) (lf 8658067569))) (node (node (lf 3691175955) (lf 963862688898400272) (lf 7453376411968333201450) (lf 3691175955)) (node (lf 516143) (lf 7822284274044454305838) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 12818743332) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 801717702841729036) (lf 3506479) (lf 3506479))) (node (node (lf 2214797329) (lf 119852807454744) (lf 882803390479368242) (lf 2214797329)) (node (lf 5436432397) (lf 9150666026733141884986) (lf 5436432397) (lf 5436432397)) (node (lf 62129856946281) (lf 882810542673657912) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375457) (lf 7453232284685629177876) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1543577607) (lf 10939531288) (lf 91264834125860) (lf 1543577607)) (node (lf 1466419) (lf 116559507521564) (lf 1062957271447568452) (lf 1466419)) (node (lf 121510330785989) (lf 945860934235734024) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329366077) (lf 122609640210514) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1187857) (lf 1135020366734786638) (lf 828753594659766310) (lf 1187857)) (node (lf 106115288719529) (lf 954865386858905658) (lf 106115288719529) (lf 106115288719529)) (node (lf 138553297944788) (lf 122605479264276) (lf 138553297944788) (lf 138553297944788)) (node (lf 3162371) (lf 828737103596027912) (lf 3162371) (lf 3162371))) (node (node (lf 6107144219) (lf 7600878292670588829712) (lf 846777889042399280) (lf 6107144219)) (node (lf 1153027620231151776) (lf 9150548926545760272430) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15503777959) (lf 105014501474342) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 7305739392490930634764) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 138549740404760) (lf 1062947375842918450) (lf 1368103)) (node (lf 7315628045) (lf 1135012667535917120) (lf 7315628045) (lf 7315628045)) (node (lf 1990771) (lf 945859282216828988) (lf 1990771) (lf 1990771)) (node (lf 3309929) (lf 846758097833033748) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1188959098322862084) (lf 10939531292) (lf 5369102372) (lf 1188959098322862084)) (node (lf 4094058533) (lf 864793387331960860) (lf 1062960569982451786) (lf 4094058533)) (node (lf 1108007568553853078) (lf 76972189581324) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153060609606779068) (lf 129757338239080) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 87970662154376) (lf 1135043456478969976) (lf 882796791798988838) (lf 87970662154376)) (node (lf 94905178124558541550665770) (lf 1117005968560816206) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106390194929471084095471648) (lf 122606686879780) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490065) (lf 1062924286098538504) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736230924) (lf 8855301925681393827856) (lf 990899676335603760) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 927841585239539766) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 12818448432) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 882782500563746828) (lf 3342661) (lf 3342661))) (node (node (lf 12349415590) (lf 1080963973643681816) (lf 8707746009480191049784) (lf 12349415590)) (node (lf 62128917192783) (lf 9298276019115222040654) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 107759119622212) (lf 2023543) (lf 2023543)) (node (lf 3375481) (lf 7231952420594004721684) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 783715955024183312) (lf 8117450179329202356244) (lf 1597573)) (node (lf 15839232170) (lf 1080977167783411736) (lf 1062950674914705464) (lf 15839232170)) (node (lf 133604958691475) (lf 9298276023513268551766) (lf 133604958691475) (lf 133604958691475)) (node (lf 113643749955258445950943288) (lf 108859436556358) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11476787339) (lf 981880387217866798) (lf 101162854842404) (lf 11476787339)) (node (lf 65424633258023) (lf 1135023662652096540) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 76972794044428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 7453151213295266594824) (lf 2056431) (lf 2056431))) (node (node (lf 1946329093) (lf 927820693310242832) (lf 1062942977795948586) (lf 1946329093)) (node (lf 8389140541) (lf 7822239238048180518958) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 6375997476) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 76969035464716) (lf 3260709) (lf 3260709))) (node (node (lf 1826971) (lf 1080943082923098128) (lf 129749620686896) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 954865382027067450) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 909832140035276850) (lf 7449731119) (lf 7449731119)) (node (lf 3277139) (lf 828743699055018004) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483134469) (lf 95660598911000) (lf 81371645739028) (lf 2483134469)) (node (lf 1071961176664260774) (lf 1117012562409111576) (lf 909834883848290372) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 105012487553032) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 120952655151184) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 1116994973108994106) (lf 115454224498724) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 954858789789138990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 1004400583371014164) (lf 6241869853) (lf 6241869853)) (node (lf 8658034785) (lf 846751500763267080) (lf 8658034785) (lf 8658034785))) (node (node (lf 12282159239) (lf 1116985076229275664) (lf 93465468338218) (lf 12282159239)) (node (lf 1564847) (lf 9150449847353957941294) (lf 1564847) (lf 1564847)) (node (lf 15839568068) (lf 122606686961702) (lf 15839568068) (lf 15839568068)) (node (lf 3326257) (lf 909804095509233676) (lf 3326257) (lf 3326257))) (node (node (lf 6509830161) (lf 138546786828312) (lf 891810590539431986) (lf 6509830161)) (node (lf 7315628107) (lf 9150512907644345892928) (lf 7315628107) (lf 7315628107)) (node (lf 62129454063665) (lf 105015709139000) (lf 62129454063665) (lf 62129454063665)) (node (lf 3490145) (lf 747678909788897300) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9597689991) (lf 136350381572120) (lf 846770192460890148) (lf 9597689991)) (node (lf 133603213631667) (lf 131952670539804) (lf 8707773038774536716358) (lf 133603213631667)) (node (lf 120960574963908) (lf 1004423672310235144) (lf 120960574963908) (lf 120960574963908)) (node (lf 114852675792889672658288700) (lf 122609640308818) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 44531361882121) (lf 1080980469741125716) (lf 990883183661023270) (lf 44531361882121)) (node (lf 105565532897448) (lf 1135009371954053178) (lf 105565532897448) (lf 105565532897448)) (node (lf 138553297944788) (lf 990896931314827284) (lf 138553297944788) (lf 138553297944788)) (node (lf 3285391) (lf 7231970428395444469768) (lf 3285391) (lf 3285391))) (node (node (lf 12550627467) (lf 9150404794865009737744) (lf 101160438923312) (lf 12550627467)) (node (lf 614467) (lf 9298140893534214635566) (lf 614467) (lf 614467)) (node (lf 1621357445551800420) (lf 860288695306485802) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3350935) (lf 8117396131735627300876) (lf 3350935) (lf 3350935))) (node (node (lf 100617059377319) (lf 927837185984806936) (lf 7305757431078695960632) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 8043735292514105196622) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 122608163913788) (lf 7718199347) (lf 7718199347)) (node (lf 3342701) (lf 81369229557780) (lf 3342701) (lf 3342701)))) (node (node (node (lf 92918464454791) (lf 138549404860444) (lf 7785021476) (lf 92918464454791)) (node (lf 7852154917) (lf 1116994970222805020) (lf 115455700910160) (lf 7852154917)) (node (lf 5839167513) (lf 860285394758287372) (lf 5839167513) (lf 5839167513)) (node (lf 1056891) (lf 129755190820972) (lf 1056891) (lf 1056891))) (node (node (lf 5570207763) (lf 819734300642705424) (lf 7453376409769309945894) (lf 5570207763)) (node (lf 103916399648923) (lf 1117009267095699540) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 14965669924) (lf 876647) (lf 876647)) (node (lf 3375385) (lf 1062924286098735112) (lf 3375385) (lf 3375385))) (node (node (lf 778273) (lf 7896134284241535614992) (lf 909835981346619440) (lf 778273)) (node (lf 12027736550504384708614) (lf 8855392018564662329398) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 120952655151152) (lf 15772246187) (lf 15772246187)) (node (lf 3293511) (lf 909804097522712588) (lf 3293511) (lf 3293511))) (node (node (lf 1400875) (lf 954865381221548056) (lf 8707755016679445807160) (lf 1400875)) (node (lf 6510223377) (lf 9150548947436481200212) (lf 6510223377) (lf 6510223377)) (node (lf 7986667575) (lf 107764958265412) (lf 7986667575) (lf 7986667575)) (node (lf 3219847) (lf 8117396136133673811988) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 7305757411287486660628) (lf 286725)) (node (lf 11745452171) (lf 1116994970222805016) (lf 909828287583830072) (lf 11745452171)) (node (lf 50033618214931) (lf 1135023662652194900) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 122608834707526) (lf 16577880279) (lf 16577880279))) (node (node (lf 11342520453) (lf 105564391104576) (lf 990889780730806308) (lf 11342520453)) (node (lf 3825508373) (lf 1080969471201902620) (lf 120954064437328) (lf 3825508373)) (node (lf 6510256153) (lf 1004410478438940684) (lf 6510256153) (lf 6510256153)) (node (lf 1007727) (lf 6789032397843495747592) (lf 1007727) (lf 1007727))) (node (node (lf 14161191059) (lf 963849490866044944) (lf 945847186716491814) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 1135024765116842070) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 105015977410596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 6567707499954620760076) (lf 3440925) (lf 3440925))) (node (node (lf 778263) (lf 7896161305839299887120) (lf 990902974870536240) (lf 778263)) (node (lf 14430036103) (lf 1135007169977778230) (lf 14430036103) (lf 14430036103)) (node (lf 16175177963) (lf 12818743344) (lf 16175177963) (lf 16175177963)) (node (lf 3408207) (lf 1062926485121794060) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335435) (lf 963859940119330832) (lf 8117459186528457113620) (lf 1335435)) (node (lf 26941189349391) (lf 116554675683352) (lf 8117477222917199183932) (lf 26941189349391)) (node (lf 8043744303020015894674) (lf 9298276025712291807322) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754200477880) (lf 1004418179181199434) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7453250302387237781643) (lf 1080959579020197934) (lf 909834881834975268) (lf 7453250302387237781643)) (node (lf 93696104730989123407757334) (lf 1117012562409111580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 122604942688268) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 74770012209160) (lf 2023615) (lf 2023615))) (node (node (lf 14228299922) (lf 1134986279256293392) (lf 7231970447087142141994) (lf 14228299922)) (node (lf 16980091067) (lf 7084387489496965791790) (lf 16980091067) (lf 16980091067)) (node (lf 7315726437) (lf 120952655151140) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 76971182948364) (lf 3227943) (lf 3227943))) (node (node (lf 1826959) (lf 9298275985030361579536) (lf 8117396152626348228658) (lf 1826959)) (node (lf 981897982089117834) (lf 8855401027962940342330) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 1004418177570586674) (lf 16040943823) (lf 16040943823)) (node (lf 3277145) (lf 990873288056274964) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9463472261) (lf 102259078152216) (lf 1062930883168501780) (lf 9463472261)) (node (lf 62126769446959) (lf 1117024657037197336) (lf 1062957271447371844) (lf 62126769446959)) (node (lf 7852433477) (lf 860285394489851912) (lf 7852433477) (lf 7852433477)) (node (lf 16846119099) (lf 129757338239056) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892722831) (lf 1080969474624847936) (lf 1062964968028782628) (lf 13892722831)) (node (lf 35737953558553) (lf 1135002774884286510) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389402717) (lf 891794096455729172) (lf 8389402717) (lf 8389402717)) (node (lf 17249050873) (lf 7305712368694143107080) (lf 17249050873) (lf 17249050873))) (node (node (lf 3825410069) (lf 7822203192758487072784) (lf 846774590507466800) (lf 3825410069)) (node (lf 96718788228421268019740704) (lf 8043735274921919152174) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047274535) (lf 1004411579695415334) (lf 7047274535) (lf 7047274535)) (node (lf 3506485) (lf 7231925394598193938444) (lf 3506485) (lf 3506485))) (node (node (lf 319523) (lf 113260972589080) (lf 990889780731052082) (lf 319523)) (node (lf 5436383245) (lf 963875879816708160) (lf 5436383245) (lf 5436383245)) (node (lf 111225898279994892218925104) (lf 1062954527768805432) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3228003) (lf 7453250299084138692628) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13355835527) (lf 95668450738204) (lf 93466273333284) (lf 13355835527)) (node (lf 1089971177395601554) (lf 954858784151683100) (lf 1062958371496099910) (lf 1089971177395601554)) (node (lf 5839151175) (lf 105012488208392) (lf 5839151175) (lf 5839151175)) (node (lf 139105067049149) (lf 1062970465587028060) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 82209907429036952849072136) (lf 119857706958938) (lf 7231925408891845099558) (lf 82209907429036952849072136)) (node (lf 136352328261800) (lf 105564391342144) (lf 136352328261800) (lf 136352328261800)) (node (lf 778327) (lf 122605479460884) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 8707709954294892953608) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 8855274904083629555728) (lf 882808885621522480) (lf 18143888187405)) (node (lf 1728707) (lf 9298239972726016966702) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 105015708942384) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 846753702739410956) (lf 3506497) (lf 3506497))) (node (node (lf 100617059360903) (lf 1080959575597105176) (lf 8707709980683172020280) (lf 100617059360903)) (node (lf 999912930287337614) (lf 9150548944137946316878) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1126035163082014898) (lf 107758515519556) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 3506545) (lf 6936777493816350752788) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 286727) (lf 3441023) (lf 8117414150532183326740) (lf 286727)) (node (lf 15771984011) (lf 981890277923356696) (lf 1062950674377605176) (lf 15771984011)) (node (lf 102158438020455122562727954) (lf 981902372954128470) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 990900776048754758) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885787659) (lf 131952670957680) (lf 846777889042399268) (lf 2885787659)) (node (lf 7852236837) (lf 1080977167783411740) (lf 1062964968028962898) (lf 7852236837)) (node (lf 1549291054145634328) (lf 1004413776973873164) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 115457138689183988937637950) (lf 630578722407284744) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161240211) (lf 1116971880478343184) (lf 91267250389030) (lf 14161240211)) (node (lf 4362575931) (lf 131952670539872) (lf 4362575931) (lf 4362575931)) (node (lf 1876163) (lf 122608700391460) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 7305577262904345001996) (lf 3359007) (lf 3359007))) (node (node (lf 1319063) (lf 9298113855443775946768) (lf 6979977264) (lf 1319063)) (node (lf 13289160840) (lf 7896071256936496496698) (lf 13289160840) (lf 13289160840)) (node (lf 16980484325) (lf 1004403883919212594) (lf 16980484325) (lf 16980484325)) (node (lf 3539279) (lf 990868891620835340) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7158066364012550996100) (lf 1080953530431176720) (lf 8117477200926966628372) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 981902372551442456) (lf 103361878294588) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 9298276037806919712880) (lf 1744981) (lf 1744981)) (node (lf 8389615723) (lf 1062960575552520266) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946296333) (lf 100066497658934) (lf 1062957271447273508) (lf 1946296333)) (node (lf 101717107859607) (lf 138546787385372) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 860278798225293332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 909801896485879816) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237015) (lf 864783497096069136) (lf 882798990822244394) (lf 1237015)) (node (lf 532543) (lf 8855274920576303972398) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 129755190755364) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 76973598867468) (lf 3244331) (lf 3244331))) (node (node (lf 2214830097) (lf 113254932381720) (lf 8117414167024857743410) (lf 2214830097)) (node (lf 5436432453) (lf 1080966172667281466) (lf 5436432453) (lf 5436432453)) (node (lf 16040714415) (lf 97864320278578) (lf 16040714415) (lf 16040714415)) (node (lf 3473755) (lf 747678905225494548) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 117653515821080) (lf 801731996492808228) (lf 13221601413)) (node (lf 1369155863667154990) (lf 100066832859164) (lf 990899677141106756) (lf 1369155863667154990)) (node (lf 51132995510293) (lf 891817738707189768) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727732084829) (lf 1004423677276291154) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 13892706439) (lf 113260637192270) (lf 129749620686884) (lf 13892706439)) (node (lf 8120705081) (lf 1116992774421282870) (lf 8120705081) (lf 8120705081)) (node (lf 68725718556701) (lf 1004413777510744084) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249018049) (lf 8707664918298619166728) (lf 17249018049) (lf 17249018049))) (node (node (lf 1946378259) (lf 9150368766067990708240) (lf 97863514603568) (lf 1946378259)) (node (lf 869299194305118368) (lf 9298113871936450363438) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911015) (lf 1004423674323501094) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 8707664920497642422284) (lf 3506487) (lf 3506487))) (node (node (lf 1400995) (lf 11275075608) (lf 990889781536456754) (lf 1400995)) (node (lf 7315628101) (lf 981890278326222912) (lf 7315628101) (lf 7315628101)) (node (lf 140753663541484) (lf 882808887433527356) (lf 140753663541484) (lf 140753663541484)) (node (lf 3211625) (lf 765693308298412052) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1122313) (lf 113260637044764) (lf 107756703318052) (lf 1122313)) (node (lf 3825623077) (lf 1135002771930857500) (lf 111058459689034) (lf 3825623077)) (node (lf 1108007568553951430) (lf 666609717040283660) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104127525053) (lf 122610311397468) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 79724123619464) (lf 138549404860512) (lf 8707691956389057855526) (lf 79724123619464)) (node (lf 67623924949035) (lf 954876381975183438) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 81371645861908) (lf 1827023) (lf 1827023)) (node (lf 3375377) (lf 909801899304763400) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736280084) (lf 7822284257551779889168) (lf 103361878130736) (lf 85837127663781805736280084)) (node (lf 14295801989) (lf 9150422830154240180278) (lf 14295801989) (lf 14295801989)) (node (lf 16846266603) (lf 111057050353712) (lf 16846266603) (lf 16846266603)) (node (lf 3195205) (lf 8117450174931155845132) (lf 3195205) (lf 3195205))) (node (node (lf 8486322021408760414342) (lf 864791188308672536) (lf 7748515317645549535288) (lf 8486322021408760414342)) (node (lf 6510223439) (lf 1135020364117311566) (lf 6510223439) (lf 6510223439)) (node (lf 8389566565) (lf 990899676537126980) (lf 8389566565) (lf 8389566565)) (node (lf 3277173) (lf 8707664924895688933396) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138821) (lf 89619861536784) (lf 7453367392674450538516) (lf 1138821)) (node (lf 15906201741) (lf 1135012667535654936) (lf 8707854095871248138296) (lf 15906201741)) (node (lf 118211795902611) (lf 1135024762163822678) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306077753) (lf 122608834904134) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403029131) (lf 837765199141748782) (lf 990893079265738788) (lf 10403029131)) (node (lf 11363716799950966112276) (lf 116554675683356) (lf 1062970466124005468) (lf 11363716799950966112276)) (node (lf 51133398278219) (lf 1004418175020449804) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 6789068426640514777096) (lf 2105567) (lf 2105567))) (node (node (lf 1946329107) (lf 819734300642738192) (lf 846770192460939306) (lf 1946329107)) (node (lf 8389107771) (lf 1135039058768003184) (lf 8389107771) (lf 8389107771)) (node (lf 1892547) (lf 111063492804644) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 666609717644263436) (lf 3178789) (lf 3178789))) (node (node (lf 1269911) (lf 981863890047156240) (lf 115456506216496) (lf 1269911)) (node (lf 1663051) (lf 9298023806540972556346) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 891817741525762098) (lf 7584211047) (lf 7584211047)) (node (lf 3342673) (lf 765693303332306964) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 1134996725959720976) (lf 990873288056635412) (lf 2483101701)) (node (lf 131403384971407) (lf 1135024762163740696) (lf 103361878491196) (lf 131403384971407)) (node (lf 64327672045651) (lf 860268901815189512) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599027) (lf 122609103437898) (lf 16980599027) (lf 16980599027))) (node (node (lf 79174300680324) (lf 102265520914490) (lf 990902974870536228) (lf 79174300680324)) (node (lf 9076653869361651925158) (lf 819750800967778350) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555816989) (lf 105013292957716) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067553) (lf 74774575611912) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838921751) (lf 981877087407915024) (lf 909820588586516522) (lf 5838921751)) (node (lf 1581247) (lf 7896071250339426730030) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 7785406500) (lf 7852564517) (lf 7852564517)) (node (lf 3178801) (lf 828739301008605196) (lf 3178801) (lf 3178801))) (node (node (lf 4362346521) (lf 6442680344) (lf 8707746006181656166450) (lf 4362346521)) (node (lf 6241738821) (lf 9298276008120105762874) (lf 6241738821) (lf 6241738821)) (node (lf 62129722695761) (lf 1004410481391730744) (lf 62129722695761) (lf 62129722695761)) (node (lf 3408225) (lf 747678907372978196) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617319431) (lf 131948911812632) (lf 1062940778772611108) (lf 2617319431)) (node (lf 3959873587) (lf 117659019165724) (lf 107759925002308) (lf 3959873587)) (node (lf 121510330785941) (lf 945830694914506760) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329235005) (lf 1062964968028889170) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 26939175854093) (lf 963886881576763476) (lf 846767993437683750) (lf 26939175854093)) (node (lf 136902151184567) (lf 102265856458810) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832845012) (lf 945860935041040404) (lf 14832845012) (lf 14832845012)) (node (lf 3187075) (lf 828737105206640648) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 7822239221555506102288) (lf 882806686598234160) (lf 6107389979)) (node (lf 1153027620231119008) (lf 981880382721572910) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1108016365720617126) (lf 91267250511910) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440955) (lf 7453313345080875483148) (lf 3440955) (lf 3440955))) (node (node (lf 10846928735012479320070) (lf 819750793317302296) (lf 97864320352306) (lf 10846928735012479320070)) (node (lf 12249124504285802430476) (lf 9150666030031676768320) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7852679251) (lf 990895278490615868) (lf 7852679251) (lf 7852679251)) (node (lf 3342697) (lf 882786895388868628) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1188963496369373188) (lf 13087014940) (lf 120952453464100) (lf 1188963496369373188)) (node (lf 4094058517) (lf 954865381221548060) (lf 111058459885642) (lf 4094058517)) (node (lf 9076798001593970114710) (lf 122604942032908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513899808129212) (lf 12818743400) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1204243) (lf 79166716444688) (lf 882796793409601574) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 963886879764824148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 105014769303588) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 74774575972360) (lf 3522833) (lf 3522833))) (node (node (lf 270363) (lf 9150449830861283524624) (lf 107759119401008) (lf 270363)) (node (lf 12027736550504854511682) (lf 8855364996966898057270) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 14965932080) (lf 16040943787) (lf 16040943787)) (node (lf 3162439) (lf 891789699818504204) (lf 3162439) (lf 3162439))) (node (node (lf 11342758024) (lf 1116992771199516696) (lf 882806689819557944) (lf 11342758024)) (node (lf 53331750412305) (lf 8043744303011894837332) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147479) (lf 122608700686404) (lf 8121147479) (lf 8121147479)) (node (lf 3424633) (lf 7453313349478921994260) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138823) (lf 837759150552727568) (lf 882786897804951572) (lf 1138823)) (node (lf 15839084684) (lf 1117005965339246616) (lf 7453367414664683094076) (lf 15839084684)) (node (lf 133605361377491) (lf 1080983764853325914) (lf 133605361377491) (lf 133605361377491)) (node (lf 17181909238) (lf 122608835002438) (lf 17181909238) (lf 17181909238))) (node (node (lf 13624270987) (lf 95663954444323) (lf 103359462211620) (lf 13624270987)) (node (lf 65424633159703) (lf 117654187327516) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439179) (lf 122604942589964) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 666607517010395144) (lf 2056415) (lf 2056415))) (node (node (lf 5704491029) (lf 954842291477118992) (lf 6936777505910978658346) (lf 5704491029)) (node (lf 68723839311901) (lf 819750796135940142) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 14965932068) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 801717702841630732) (lf 3309861) (lf 3309861))) (node (node (lf 1237135) (lf 1116971880478933008) (lf 7785480240) (lf 1237135)) (node (lf 129207314800843) (lf 8855392020763685584954) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 1004413779524010034) (lf 16175194347) (lf 16175194347)) (node (lf 3293523) (lf 846758097832935444) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630618117) (lf 95668450738200) (lf 945837293393559572) (lf 4630618117)) (node (lf 1071961176664260750) (lf 1135026961187029016) (lf 8707773037675025088580) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 74773166325768) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315739) (lf 122610311200848) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301985295) (lf 927847087293972544) (lf 120952453726244) (lf 5301985295)) (node (lf 1515577) (lf 963865989043896366) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 1004403881905946644) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 74772159791112) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642887) (lf 1134999474738790416) (lf 1062942977796210730) (lf 14429642887)) (node (lf 1581121) (lf 9298023799943902789678) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 860285396503117862) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 76971183046668) (lf 3162419) (lf 3162419))) (node (node (lf 6510092321) (lf 95668786282520) (lf 909824986633027634) (lf 6510092321)) (node (lf 6241738765) (lf 954868680561950784) (lf 6241738765) (lf 6241738765)) (node (lf 111225898279995991999184976) (lf 1004418177973239864) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3514795) (lf 765693303735009300) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 138549404860440) (lf 882798990016725028) (lf 10134560903)) (node (lf 133602945163411) (lf 136350717116444) (lf 1062958370958999622) (lf 133602945163411)) (node (lf 120960574963860) (lf 105012488110088) (lf 120960574963860) (lf 120960574963860)) (node (lf 114852675792889672121417788) (lf 120959097700444) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 44533509398541) (lf 1117009268907638868) (lf 91266444820518) (lf 44533509398541)) (node (lf 1116998273120780456) (lf 927847087629516864) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16913244372) (lf 990873288258060308) (lf 16913244372) (lf 16913244372)) (node (lf 3293443) (lf 7453331357280361742344) (lf 3293443) (lf 3293443))) (node (node (lf 14698111115) (lf 7084387473004291375120) (lf 990893079265738800) (lf 14698111115)) (node (lf 680003) (lf 1080959575597514798) (lf 680003) (lf 680003)) (node (lf 1621361843598311524) (lf 891817740988891178) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3375425) (lf 828739304229896204) (lf 3375425) (lf 3375425))) (node (node (lf 96218610196615) (lf 954858784151683096) (lf 7453331383668640809016) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 954876377143345230) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 891820484734795844) (lf 16577880243) (lf 16577880243)) (node (lf 3285391) (lf 990873288056373268) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907719) (lf 95668787241006) (lf 828760191729549348) (lf 9731907719)) (node (lf 7852154901) (lf 1135009369000722460) (lf 1062964968028782672) (lf 7852154901)) (node (lf 8120967255) (lf 801717705861644300) (lf 8120967255) (lf 8120967255)) (node (lf 1056887) (lf 129750157590623) (lf 1056887) (lf 1056887))) (node (node (lf 5570453523) (lf 837748699420622864) (lf 891803991053746214) (lf 5570453523)) (node (lf 138001394393267) (lf 1135023665605214292) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 105015306240036) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 74774576168968) (lf 3424537) (lf 3424537))) (node (node (lf 221207) (lf 927820694518611984) (lf 108857020432432) (lf 221207)) (node (lf 14430101703) (lf 963870382258569270) (lf 14430101703) (lf 14430101703)) (node (lf 1941613) (lf 122610311200816) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 8707773006888699510796) (lf 3342663) (lf 3342663))) (node (node (lf 10994520702000933650442) (lf 963872580610506776) (lf 909828285167910968) (lf 10994520702000933650442)) (node (lf 7583965201) (lf 981901273442500692) (lf 7583965201) (lf 7583965201)) (node (lf 16712130803) (lf 107759924928580) (lf 16712130803) (lf 16712130803)) (node (lf 3375485) (lf 828743702276407316) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p33053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd9498652e986b64ba297dc4eb25f54b5619e92d4847b0cf411e4243867a090a1f6c4ef07d9129e27584a6a6df0d841b943ad86ca0eb21d3c365074d0e961b283a4a573074495c43e789de0f9a1f2c4ef07c90fae27783ea856f0cec15b42bb86760aea15ec33b05790c2e19c830a860b0ce4182430386720c0a0f7c1cd03dd07c60e681f084c70744131426783a2099a216c3670859109e1b3842683d707340f5447789da11da23ac4ed08e911ce2768472856b0cec15a42b986760ae2567c0c9159d09ae0e8826a84cb0744132426983a209a2108c1cf04210e261b1838887530d941d443ab86ca0eaa215c367085511be276846e88e313b42384351866e0d421a9c33706a50d3e19b834e895f13ac25744ab89d612aa254c4eb095112b627584aca6c30d8c9b052db89da4b6a975c1d125d54b7e19d92dea6db01249a18122a6d716942e85369808e022a37fc7f90dfd4d9e0c0816a847f07ac0f7854f047d4d96083812a8e231c440c5474d8ff21d329b1c53b06e54d86036855507114d7e06680c9005d0dae1ac836aa56b057495a501b8866112c223901aa6bb0cf406292d4a6b706c4188935982a605ba9abc1b30f8205bc386c76b0e194d5631e830488f71224242847b14614d4e2d0859f0a454d463dc87f78ff21fda9a7c0610092022a7c0c3b907a63e02926d023086a49329a6c36706c211829a5c4ed0c160e1423a5197a2f63f9421e9196a69302bc487534786ca15f4291430786720c1a9a2c10708554d0e010808aa68301840f7533f8aa6153c357533d84922cf2214c36708514cee2a280590abe4ce603b93378faa1bae3d986eaa66b02ec117430986720c22999c3390c7a0c22997c6b30bd61972120c33d04814af6295855e8b5b08f42d4c5ad0b52148a248c46709213e3695e932f1ede0ee47c6532fa57a4cbc1db8f72a66314ac1b5532f877a4af67bf8f7b079e3daa928c3cb078e0ed491d47c78f8e3aec06e8f368f8f037c0708e868ee71a6c34886268e670efc1dd92508e5f1ecc3b946fb8eba1bea324c5130a2a1922379c555257917ee08f816e81cf1b2c33b408f880206f436084e30b360cd405d82e90f6a1eec40587e50e1e1ccc40486f30fc608b411780e501ce170c2e281fd0a8e015c04780330ad2149c10187310e5e1ecc3f986df0f8e1c9c009850703b604d42fd818b0d1e05343158308845b166c19a8249017608b2996c0c501e14cae3658354a6531ae41a1532789c61b0420084f4a64b07041aa53238c6e1b1c357532186c613bc27683888e7f024c10040f58ff61cfa077c0f5032203ba98fd0af0a5e42c298ec11108590a9619982a4a5fb0d8c03380d10711352e1b184ef25fa352a98dc2a925794c6601792c304be0ae298bc09b074d4c56405873282db138c27a816d26271edc31cc8030e0918de31c86370a454c460e080c501e54c3e2ba85b083db07340f6530d81360ea295ec1cd25794c2e8c883b923090d5e19b86cf05ae0d5a980d30b248e4c0491c530ba6160eec1dc8f86a61749b41e98f78a6130cdc1ab530783020392982c363038203cc03380c707114c0e0e080f4a6030f041dc8f6ca59f13bc06892cea5ff026c1d543e986c609041f492fd80da0e2297dc63f083212aa97cd2f9248e0f447c352f9879e0f547b652f79f064a141e99242a5eb031407752ed89c606fc97684f525e71d9c3dec7bf0f794bc60e080f2a5df0ca433952ed837e0d1a975c5e50222099a974c54b00b60df2973c1d325cb01d438c86e78ffa1b9a971c5a50b9d4b860828629809a048a312c6290d2618923edc7f30fb54b7e307814105714b762f1864704d14b6e307814108e51be63ef86f8a5b3168c2e752d78322063c12086a305754b562d28240825b18ec2554127825a006409352d386ca4b4a2e9d2d1024517362e686950ba54b4e2be80a507514b46081810103514b3e2d783e88cf70cf411f46798cf21a4433d52cd89de0fa23bec7290eef1ecc3be46d78dae1dda003c0070002151c0ec479d8ad2159c830472b8ff61caa001c007000615a410046dd8dba1e72004c00900021f3e2a2837a8db71b6c3e747818abe13fc2f947798db61de211dc33d04751b8637087808e4b1c943fe872c8e471fec39152cb8a8e157a964c7bb258f1f9437952c5827604fc01752c3827a04e401752c189d6031c061802f083612ac254857907510d5619b8354a57f02ec12280e6a57b01b40f752bb8ea6202c3ff4345865e0d1295cc10504cd2dce03e8083005d2b3e34c8695040e08fa4fbc9f7059e0b0456749f795d60b1456449ef93ee2dcc16882c513dd2dce4fb8b73058628524fbc2cf05820b344fb52b7890e121423c8a34a56716f42dd921aa5530aa417041d3838a074a952c1cd0a2a09740f8507fa0fe4acc954426da54a4adc136828121094ade8d6826f213d4ace95990a504de46c295ac6990d22082c184507fa0fe0a14136828121194aae9558285050241f2959c27305124202958d06d04fa451a954d07f25514abe082802f0a3e09a283fd2af04f20a3c83f52afa13a09d48d552ad848e092c4a152aba0d60a3c8b252a9a11e468c13e91e8a2d74aa42dd85b722d54aa68b685bd24694a9e8f285b723cd4a968d2909504ea4782951c06500d206a2950c2470496253a94fc6970d220584255529d809a04aa94dc1bf0685) (ReplayFast.packedGroup 6 0x4dca33546d820a098aa35c14108e951a698c865ca8cf139c19885fd04ae0a94a32c7510d1d518e05e80bb16894e8e35b93a2a8c309040ef81e705c5517e9af8240a8bb0344120545b8bfa0a92a2cc0210245515e2f8811f208951560ad81a8a8a706649665451824e40f2a27c2d526121a4c34a943ca89b1c340b8544b849250e45b054498e161d629d6c1530c664eb40b8544780ae151c36f470589961c12a22c2070cf5510e19887530dc60bdc0978255057151060cc84aca87f1b6c28353ef84920c8c1a793ef057e2b1416a89e916460464098817501b6052aa1ec1dd04824f9e0cf82baa53f05849f3929ea877104c96d543986464fbaa1bc20526e703449b953d1822e4f42a1ac6db0edd50ce0279362a5f3012497c802ea8630664079542f8c7205c29c3c1bf270d50b60828128a6174c2c8b9541984165062a15c38307d550a61bf838ca84f1eb43db5425868a508e0b894218e161d9aa0fd3db06d5507626484f4a7df4fc41028355031a06449f7541b83220d52a0cc25b005d177e2ef8610a82f1b44992541583fa4fae0a9831927d54cae0e0932aa8271eb43c354118fc2170aa07c6930d3619daa06c2050435502e30386aea8130e64a03c59d07b950162ef86aea8071b441aa54018abe4ffe36d8718a7fb160c97bc0bb0b364bda9fdc153062205c29fcc31f0d720d129e1c1af27ea0c649e152e38d92163497153f7a5d612ba9fac4cb27e71adc27a53f1840a1a4434a830903324eca047c249011d4fbe9d9869d06114fb60a993eb8c660be29f4c4af27cf4bac18353e58d724f829f1c6d10ba14f861a2865f27bf1fbc3b053298d824ca499353dd83aa07da9edc7210ee94f6631a83990939020e04180b501dd4f5e96182baa7ab02fc1ef53d38c8e12ba9e8c14f02dd4f3e04485cd279b086407753cb8b16148a9e4c0b5016600ba9e3d2c305694f1625784ad0826137a9e1c153099606cc3db8639015e05c29e0c40104964e1a9c2c59927094efe12280bb27754ef602680b6a7770d149c880e4a7734d4c2e853b78c820564130830aa763166c12393b0a76b03149d9c2050cf54ec69cb87e90b854e762c186b509a2055431883990cbe4e7424e53af8c721c429d6c65f0e1b1c3440353ab811203ba9d4c1570c6a0be29d3c15709394e9603081eca7474ca427a5307a60e05c29d0c413094d4e7e0aa84bf0c6212729cec75d10094e2e0d9938aa737058432384aca7330dfc1f3468186fe0fac2e3c6a308e917062e386810b814e5e0d893958d860d129c9c65f0d0e170a9c8c6f50ecd4e3e062867aa71b1b141a2538ba64e4c4c0b85389818a4dd29c3c6c5068a4bce97984f4a70b02f41ee5383a2ea0f1c7a05381878a3cea9bfc171262613d23f4c7690fd14df60578174a6f713d49bcc7bd0fcd4dde062820526eb169433d53738b5e19ea117c59d045d465e80d9196a66b1b743b85331877642a2994c65f26331fbc3db52f980ba017c0d446df8dbe1c4a3e5c18b0f954bde07285c30dee1fa2976c01f01154b5e1bf8474a583032411d52bf8b4a08f2957c75b0f814a6e08885e504d149363f78660811f0ce404743e9867a0fa26a5c0c12581204e19d93188f0314a43c0423f839a08fa2d6c33d0b5905b60d9816c902300dc973480fa0364932197c32f25d9203697c92f690170744957473387821cca401c03926610dce1b2837290030cd499a47fd865e4ca23fdc4ed1a951cfe2b5873e8ff31b442e747f383264b5a3e7c35b0f9d1f96300861e8f7f1b1c33a47b38a5a074a1a3c32f068d080e0e4820284030724100439d86ba0e723d8c1bb257d13d627184f486ef0d6c1bb437d86b60df2153c333054d076e0e381da83b3071c0ec41d7838e075a117c335045d0a8e19982a285430ccc15042f586620bd2118c335046107fe0e481fe84b3072c12c476b865e4a6a1a1c32f06850d061978340881b0d7c206437986b60de21bdc35b06f510261af840888230d7c208440b86be102a24ec4e509390f7627483dc8933139424c47698ed61da23adc76b0eb51d463b587508def1dac37b418b8f7e062a385c7bf0e151e363df878c8ebb1efc3d846f58f7e1bd2380c7bf0e01004e3ae80128e7b1d7439e47218eba1c82376c75d0dd91b7e3d986de8f531ecc3d4479f8f661e7a3f1c7e50fc51e2e3f2878a8e8b1fe43a247ef900620023d6c8030f591e0e40187828eab200c3aa474390061d0a3e2c80b0f891b8e40586e28f57202c3d5478590161e123a9c80b0ea51d2640587488fbf1f7c3f747a78fbe1e9a3cac7f30f291cee3f9873a8f4b1ff43d247938ffa1e4a39cc7fd0e711f0e3fd87c28dab1fec36a47998ff61e62347c8130d1d2026406868e8f97204434747c9901e1a3a3e2c8090d1d141e3e285068f871f0c28347158f96141a389c7c90a0d062e38a818a8e1f1c4c0c546e38e1e062a009c6e300251b7e36f80128db31b6400946d58daa004a382c1b309c613d43db88030e0a054c0b788010c6619743da880b0ea609fc17b537180a2116c9b742f386620bca17bc33105ed0be619882f88937139424d43df89d20f7a207c35f081d4d8e1b09362a6ab0ce49aa412d89d604b29a0c1cd26814d1e0e79346a68b0d9c9a2531b8aaa4c6a993c1bd264d4cb60e0932ca62f0d9498b531d8bca4c7297fc36525fd4b760e892dca61b)) (q (ReplayFast.packedGroup 6 0x59405686d50a0620f4427884110920dec05f84e7058217f207dc03b00ee1ba437c80fb108602b40904847aa063442421c0fb03960ce419d80770dca1b544218257108d382630a89ba99670fac71d94fd077e388263ed50306760cf463e81f100a6008465981450a5a00ec6d2c0771abf1b9c665c71903a532ce19c833b04f6098c6d44c7d8a7e31f4709814500b200ec03b86e50dae0df42338e5129e209ec6d44c7d8a2a00ec2968c7d19661c7c0e94cb380b200ec3758ca9828a01da63ec339067609ec1328d9698e7540c19c86ab034a0cec19e936f002a005c00c803100a2012c02781f10a26145429f821118e60fac1d4479f8f3e1c7a639c339067609ac0d086a718e631f41ae8091195232cc6658e131abe34446cb852d039215ac0e984750e2e10a43e185dd1c1132ce1ae8339067609ac0d086a7187a311462f8c47038a15ac296847503a610a438b8da518a932a61ae8339067609ac0d086a719c632a46598cbb0a5a07142b5847503a610a438b8cd71b4b17743e14ccb80b20ce419d826b199633dc67f81c901f61b540a286e500ed332e02c8339067609ac0e28ccb0dae1b541be80fd01f6367623284291b49332e38b81d304f614b46d44c7d9996345c13d8d9c98e731b463e827b18e553eea7d950386760cf4a80c55500da07c2a7dc69929f61a9c30f839329b202240f9949329ff53fc30d86191ced53fe6e086151b9553f619d833d074a0e9c289801f03e153ee35581a506760cf41f58381070607c2a7cc57125fd53de00f80b6a9eb15141bb54f3893e4bfaa78c339067604442f2826aa9df15c42c854ed8fb61612679cbd705962dc2657ccaf19e5355601281289a7f149c2dc8562995f32bc69f827d1aa953ae19d833705c153a630982e0a9cf151402c837ca9cb151495e54e38bba03fc20654e18d321a9c3114caf86720ceca368caf05263552a6fc04b26dd537619d833705b9536e34c86a70c3d536619d833d29af01840f553ef8b364fbaa6ac31d0ff9534e19886330f8953463a4875ea7771b0c0dd824b27754f6e9ed81d29f8b01140208fc4a99f073c0e6823ca99b108c23b54cb8d9a172aa02c5e328095326319865ea98f3fe4908829321295116017935f2889531605781af02e1530e33d8241041207842915407817e501aa60c6930d46172a5cbc321172d51a625a86310d6e06cc9fa832128d152fe0b08647095552f606080c3005d0546056815102e152ee0a9863305ed4cce1939332a973183415e54b789660e641f79268a96b0704a54c2db295152ce2658170a9631d343ab54af89a24eb2a56c53906d552ae98c8660a9531b3c98453ad86324eb2a53d2c508e90be60d982f8a94b0b2c09894a38bf20a9a939c48309122fe291dc14108ed3e3625a89bc8e6718c49d1410f9f1a1ccc91d83d324e5042e087810b0351528620d84daa7db2b6458b93ed14b92aa626384c909662aa2a4fc41308dd527626384c91379526e2098460a933131c26484c11539525e0db831d0d7252561668342a927524c4cf83ef1305524e1fe83f317d950ae06785a32855524634885d0a91f25dc1fb8bbca91b269c1fb8bf4a8bb5174614548ba91630a44d183f717e1522ea45840107f22fb2a45c99f07ea260aa44c5af01a20faaa2dc38b03ed04de09b945aa9070e2c0fd547da8da41faa3bc08901e54e360df938ca74f18d49d3545d87de2fc2a24d449133e0fec4d1544987fa0ffc61442f982a618d425b82f9289205c29fec1af0d6a02bc9fe54118f8a5042983c1af0dea1c2c9835447815e06bc1fe93f527174b2407245fd826e17f40c5874f05494a7e06681e704812e56348929e8dc7104c23940d782a60cc40d786e302d6035c06d870f14fb1bfc0a546e38e0e1c0c37f86e301b2052a41ac05703b520c634e84aa8f0716bca2e45bf8476067c15e43d78c664ca2058c0b112ee2f5c5448bd30b0602bc35a84d1035e4eb45ca83ff264e4ca49c587b50f6e1eec34381810f0a18e43c192c70fc6170c2df80e302ea0f5c1248039023214ac59e933b040a0f7c9b98bbc816351dc53e899f124a520c4b484d10b0620c441a86b503660fec8b693a30f721edc3dd86850d0e18b431786ff0e9a18e43f787e30b7e19842f7947d057e52244ae890f27a20464098817502960a9c05880ad288d522616a893ca90f05bca42c17f0295520e26885830d6a18cc0a9865f100a1c2c4879481823206b40b7516d83660fec9fa4a7da8ee45b453e544b8c62197a8b6c6b516de45b455683ff0b064c9c99487bb0d0e50e43f18a6d27df09242e1516d96de1ad40d783ff0b0602bc9f793fd064650e41aa916d1e722d8410b86912716053418453ef835e512c99387b90f6e1bfc31c93eea8ff0924536547d86460d3a53eca7d28ed1c06380874ea8f751240b7547584fa3b1253eca7d16df131c2688aac94fb1ad4a3e81bd08024c9ca3a947b0f721edc5b78a7d0e9a18e43f78583015e4ca4330817502e21a14145827f02fe0a92a3ec6b5155a2ec40d78583015e4eb2a3ac1bd08024c9c3db87bb0c724b1ca3a947b14fa02bc983547b8c6651e62c193a2a8eb100435a824928f2513c52f947515b551e65368705166151de61489a31562134405781af07fa4fd43db863902ea0464523547587fa1adc382547382720ad2a38c78b0f7551be12b82f6a8cf) (ReplayFast.packedGroup 6 0x34be9ff81d29a570aa40f74d258c7a19ca68bc5450abd344615482669a17183c91d4d078712018c1ca4d03807a00dc7454cff84160574181472783b2094439d872699ef14e402281d299c7127c9a24cdd808a52b266bc1b12849334639181d8998b006401280b699770dac99a840c996710ec1b54caf804a098a63ec339067651b263dc225049d31ce1b58c6d8eea319e39087b298cb146c1324c5f8a8a16dc2ae4c598a8a31562de855c989f15142ae4c4b8492092c4ed4c49829209aa622c2190ce930f6022941f03a5066e110821b0ae60842056c0ad033630f4296852b1a1530f66f985391a55066e056819b195d1c3e3a6870e986f144c2c847138496092459a41cb8ae24c320cdc1cb033509ae02c8076839730d40e587131bf9072e61a833b066e072c67f826b1a0630dc61e80391a6a176413c8d07188a192c3378d25089a0dac3b887df29d217ca622c339066e0caa30bc46706f909ae1398d348397072c30b827504de09aa61bc1f329b109ae022950306720cdc70d8e771bb2372c2a294dd03e6319c02c826b06d60cac33784411cd5185e61a8dac8397011461a950304fa365c6d481d30e3e1c6439786db06d617b4a72419b833630d438981cb1a5609f46d441cb986a540c61b8d111a5e33fc2ec8617039630f261bcc352a0609f40228d97188a36aa389cd0b04fa364a0e5c54503960d641dc8d17132a33dc2b48c370e25185e35586990d4e0cf419b94d903e6172c67c8d030c4216e430b8b6517ae022412289a28337066c73b95031c3637f461a8cff1b560114622c1d30a8a1c6436d855d0b72359261ac33906760cf438ac26504c6145401081f08337066c38a8df29093026410847159ce20f14720419b833634d438a8c4b29b207cc1378db48e2b1c5463294d903e609bc6e34715877221244ca87150ad23114a6c81f304de357238ac3b910921c542ea85dd186921260228c4f109130d6022833b067a317c62a81d30e3e1cbc1b583cf07a610bc62c8c491869317e0228c4f06760cf403081f10a26074c38c86db0aba16e46bc83cf07a635eca798c7a8e2b01141ac8c4f03961c5439081d2989f540c19d833d0a7e15140f88061189d066ea81819a9893127c04d842b07560084623c51303e130de01c854500b21ddc375872f06fa01dc23e836a82cb151402c803702c9265619c833d109f15f405282109093074c38c8d6d0db61f3e2dc855c833737f470d8d35008a066a135c33b066e1dd43b786ed0db601dc2af82d10c260b846e5419b8a8a01640b2c1d30e2e1c7c38c86d70dd61b6c1be80770906157a056ccaf2a060ce419d833d015a1424292850b0a1a14ec0f88053003e0084030821104d621241b681651c3639dc6d68d351cfa358c1ad8545039600dc2b481d30e2e1b5c3e1837d0bba11942148e5882cb0ce419d826b067a08440b28d9719fe36a46ad8dab06b615140e280370ad2074c38b86d70f860df42eb8d9c82cb0ce419d826b0d321a9c0e585d90c3e213c0cd861506720cf4108854502ca157c67b87cf0f99213e13e8d2a8f9f15141ad86d70f861f3c2b5856907b20ea4717484998ce31946278c5f187a3114623856906b6151430a81c50bb220f6a1f855e8dd31ecc2b2d3ff0ab90cb62b487c282cb0cec19b80372676052413e8164833734446cb827d1c3505961708d8c815b32bc6398165015a10bc19686e9033630dc62f856518cd1a862458c0e8acb151429486150abe1f343cc827f188e53c462a846701fa175c206419b86b631cc196842f0d42066c02c94db107a338c6368ced0a8a14a430a855f0f9a1b5c3e7837d07b2119c66b94f108aa32ec66e81cb0bb2140c3e184ad0aca4c3241ec33b066e20f4170833b066e27bc6e0483d806a051407d883d29e236b413d8d34908f0df427f840c90870df420686f98dba1dea374ccaf2a06331470d82931a210cb6a7d8c7302ca540c9b884590df20cb470d95031a220ce419d827d28da365a281c5290abe1f4c3ef85f3098e12ec610432d8d32066c35084ab0d4e187ca8181a108ea140c72f8e5108ce1ba434c86a70c3e0cec19b832c8a07016434c86a70c3e540c0d0847506760cdc2a288431cb2119c1be86d70f9a0cb419e83370ac22d545e582470a05210e2a285290c2a157c3e686d70f9e0df41ec846729fa38941cc8a3d1083120461046f98d32066c35084ab0d4e187c0d084750df120f602c80770dca1b5c2a280fb06fa119c72c4165a9f61a6419d86a7066e53640f981651b7902b665794fb18e6540c35086ab034a066c056937108b212ac65946f9989e317c6338c5918aa185423386e9982a12cc6084503946a30545e58c1102921b14259832e865b0b84a7f41698906122c4c84167932a243c240899e815b32bca7d8c73015a334207dc5290c2a4cea056ccaf0d561a64353833d066e02b4a6c808903e617446ba8e411b7a189c0a3861b142a4a8452340ad8d4e32bca8181a108ea02b46278c5f01f6051c6249503189e151401d833b066e30f429681d30e321b6ca74855e81f7317c34c86a701f605a462c845518ce187c62a861508ce28d207dcc5f0d321a9c633861f1c1102b60d0803b0d4e32bca818475085e0ce419d8c7d028a211c02c80770dca1ba437c80fb015a03dc1318cfe82cb189c4f740ad8dae0d6c01d832d06760cf419b812102ce))) (q (q (ReplayFast.packedGroup 6 0x4e9468a827b0d52069c33d8e0719aa39c470c83b31c09101e2a385451962101c2808d40880f14fc2a38545080e310c26b88039cfa36e2280c27d0121135e6a18e0d0121101e2a28547080e02441498cb0880f15142a38ceb012232c401b8d331082353427b84ff0a02185470d8803080e074c38e87df1c3e37dc22d84d69c3713dc9ed4d4189da13bc6a04e0d851232c26dccd4703e601846954d4d8a8a151c04885450a8e10cc221844b18a237dc21388409a83366c9b08d4098a313b42778d4d26c23832621c4ed09de31449b08c429a8713b42778db926c2350a66ac503012233540488e1b19e9335627684ef26c2335468a4ceb8a0618842a38545196202446758e1b84fa3502675c62109da13bc9b0854519ab09f46cd4c7989da13bc63c4503800a188427684ef0a06151c2a28c7925c22102281c841020a00142818629194d32e60f993408bab014470b45039082041472886291082001431086970d4a13ac64b8cb90baa10dc30f8502996313b42778cb0999f0724112873e997321040028e1b193532d6376877e9823119c6084c7185520992420ccf11caa13ac0028c711cbe33aca7c8ccf06ba1884656852d038a210466a8cb50a0e1b6c65c8c558a5a315265ac4eb000a31c472f8ceb29f2333c2b582171969397e0028c7109d613bc72f8cad038a39a46788e550c422104296835d0a0e1b6c7314e7589d613bc04d83ac9cd3159c2b48ccf1ce232d2731c8410f9e32e272fd317199d395627684eb0bae176466d8e21197915663e685589abb1fac6ae4e438ace1f0a71bc6d725d1386e70d8e7b190d0cb60e48527065938b6133830a984f12cc61345818b021562713d4352579387e32985f29aa717b460545038c2a140a699c4ed09de151c2a28ce69a3700940914cb380ae20425f3c2970e8a1d5a002c0051c26001473880a9043d0016310800517ce346c296803d196637b426b871f0e5e10bc22d836b1bca0f046fd4cb39aa600f4310852d1bda1c7c3978d33084e0eec7138cb31c6d354e310842f1cf600f42968d5306d61dd43908dec9c2f04140914ded807a1eca6a9c03d0a5a101c70086152802074a699c4271cf637b431086970d4a187c7008615086628be5178a2a9a37354c68d8d329bc319bc26d4d5987b60dea68dc00517ce35641dd8d1a9ab339ec6874d538782346a6a7c54700ae0762673ce1926c2354a213c457084d33262b587c29963151c2a28c9f99ea4d8468a4be7999e0ed466a4005800a339a420c4ed09de151c2a28cb126c23322002c005077e2102421c6150c363732420c3cb1c45101e27684ef0a8e15146a293611bc1024627684ef1ab24d8470f40058c4238a473780911c2e001464f86211cde14a434b86a51cee393c30f86151bee0d7427684eb09de210c2338e1126c20e2c6a78c5d038e015c2af87cd0faa1b543758407108201da421c4ed09d613bc608839917cd00162178df70002001401f80331be2317473b838b1c9e38442eb84671085385e7148e17193e389602893629c2f0f047344df789da13bc2a385451a9e4d847084ce799c20efc6674c9f877637c2631c10504d128be51784ed17fa12046024a2f89da1a86245927286f7016c2a5837a8c4318846fb8a2f1c5a0ebc72146219c86188464f83b5079a397a310c6210d2e13b435284eb09de4c5c71683b3076239d4731943308aa339c30f86a11caa318c1cc838b1c2e119c712848b17cd339e310845b028a339a72fce5f1c591a86310869709da1a94275861f0d42210460846a189da13ac24186a09cfb018c9904e7b8a764dc273bc459084d10b627684eb09de0e9c1d280250a3610b2738c4eb09de02942be83ac9cbf384c73a46218c42397c72144d789d6135a735c4eb09de0e9c1d280170a164dba72fc6a90d2e172472f83ef07e2290272fc4ef143638be1fd8a1c8c43384c71686210d2e1a94277861f1c5e0e6450d847f143d38be2758a390c421a5c352861f1c5d39669ef865a9ca313b42758e209c5f11fc51e4dcb948a17ac5214dc59b96371451c84cb147d371625b84bf148927fe98489ee8c4327fc6e2869709da1a9473d86210c3228d2712c4ed09d6303c2778e5117c517162e284f49b071e943b74a2f89d613bc98b8e13193e0f4c73a497d89da13bc517899107de25f2517c3fd09da13bc1f98be28b8b4de42e249ff89da272c354869713fe172c27784ed143213ac5178e131c5d27fe6c184ed146213bc50c86a9034e1a5c0ca8a3307ea1b0472c8c9f1c4a318c0f9824113c2091c506835506460c3419489ff13661c1451b4e5989de13b450c84eb145e394698b8e2f873238b2712c0a9034e13b40ca806f01da036c4834d5f9abe01ea70dcc9f0a5638947178e1b06d61dd439081d318ed38ee11281d89c5f10bc2188427192d175627684eb0baa175c64b8107085938966388ca7052631da213c4ed09d6041c2134e2186ce4c7263ccc8b26c231e270dc04518ed384e27584ef1c1315c41d24dfd8c8e05841844df38d7218c49f04dd9839a07d26e5c9b51f1a26da6e3c6cd0c4d3706a1a855c9b6b186c2af4dab85524a941334da982d2059a6cec05b03b1365e4048d938eaa0bda6c6cd8d04fa09fc7484d8d9d2a0a4c7544d7b8c2a12326bcc63b094d35b628a81ee9ac715c41d44d5d8be6160c2ac4d5b8a2607b269ac57d0755) (ReplayFast.packedGroup 6 0xc849895561891623e2a55c6bd0bd6132c39f83212955557e08c811b153155762418934a8cb5194734555b80de07da9abd35709e955660ee81f4aaaf53f45875555837206d449c55538916300aaa0c6bd16292a6e556848715353b36aa885bd1b7336e4aa08ecd21a155466fb8eb7a18a3e9413f9084960b12045824d8d9b1a3ada844c06307cd3b3613f829321113ace759827d1d99553e08c8d46858f0b4c1638b88aa9b0dd473a554b961e122c4e85549832e0af2373c1311cd11b6637386d8aa8f122c4e255438992550aaa2c6c52a874bcc3b555419b723ea2a9fc48117f5357e01b8d5eaa7b0dfc2d8553ba5860ae4a9cc10d035149369268760aa6f0774170464d8c9a1f12a9ac16102b210aaa99d44503a554c601b932900b24b92a76c1410575334666887168fbb53b438d40038fb21f7439587210006074aa22d4450e2d4b2696480e29b3b152c6ce552fa4ea3e441dd925499971ce4665552d83620c7c3fe47ad8f5a1d82a95d1d504f6411aa92c155289a512a6c6cd8d1d4a09ec76847f78fee05ce0b9817702e91fde2f586b50e0e1c2c3fb8805265e19843429524aa5301040e953518bd61cfc9a8861caa4f06bc265873f26261ee43db80db0dfe18e4a434f4f84fa3d3a989c4cb0e7e4c4c0ba55258b721872a91c6b70e0954869b092fd0475547e6148a472a3b120460c551baa360b4416288fcaa372574161890eaa33546416882c513e954665c482c3148d545e49883f512714ace959920f0b724832a8acaf307de2c3aa89c27f1f2d544694d82bcaa1f42bc79683bb217554364e88b1509062c0aa85c9d115f6121c58755098c2a5122a83c417005d5416a748a471812121c6144bc3942a2f4c2438bc2a9ff058418554fd89162c52855d0ab217642bc1db90caa9f701b40f654a580d252923a1c7430e95515e06494569d6f363475b546b8d7e06dca35498193020fbc4ce54f197a2284c2408bc8a9d353a45208485145153a624584891805354e2f58d52816302c461754e5933a268ca68c48b1219519e3199466a99b4a2c2dc928ca98716e492354bba97616f42dd9046a97740ec2dc9038a9671a543518626a95b3c9c06d8eb0a09f431413990848e4b09fc82741d98e4a07623bbc7290eee4ba2a52c2af03dd51c6a5285bb28e1529686785bd218552461e083dca8e316e48604e718c6639c2a35d4a529a20d0aa30c6d706f9515e04c823aa8ab151c2ae54458e560722a1fc19f01d950d60e09308a84b1a54351861ea16f187c17350aba16e42ac1de90a6a16f0ee41e790b6a83f031411d5409a8120b3c1668a46a8132f5c1688a12a803500485383c11e4550061e983b91e494ff61e283cd1e454fee85483d31e4d353e92c927907763e52667c225199e1c946a753f9a5d611ca1f4d2fd07d1352e0cc8d4aa7eb533ca2253e18b52530a2fec4e70bf94bde34e9490819b0334a30481384924bda28fc51f102539f63038e7c9c3f14bc70f47cf8a4e1f3a399c4b50e654f7e0d994b2a7b30ffc9fe53b18d864ec29dfc1bb277d4f0626794568e0b0c5c3825379888e14d269ec47b1a7933ae0de8cea996b12dc65a5363807a074a62fc52718bd4d0605f9408a677055c9ec5333837a4f02706c6d1261104f609e8e0ca65300dc3d94d03808a340a98ec60729994af618c94baa56f06c49fc473f83664fd20e4c1c90e7d1dae362876aa4e744f4112910aa47706340cc80f09f1b15142a390fe9d530fcc05e81bb0ffa4e440714e958ad20802748c44906d514d629a836a9d17127c1d54e7d8a42147c962802f070e11d273ac60f28d539c626593289cd317e41524e63840a37f272fc099012a19ea72ac4f528e20f7a70dc6c10b0652ac8b64e198d461a742f393529c1b078c15d4e058a8e07626fbcdf704f60a4c8e64df7a07a09f47f54db99b72475c1498fec9b7309f413d90489ad750141344d4d89de031c0d44853839a0d8c2aa863690a3214442985229a9306c40dd81b711ed2396472848111d9351e4dd811b153535166a2811f0232282a6a2c9ad02362a026a1c1b50372267a6a0cb610176267a69ed2b714864adc23e8c149a77095c14b4d33a06e42fc14992869a2b0ca49954cf58b4e148a675c249017610049c59326865f1b141974ce7817a0fe42cc83de99ab1b1c30f4cc989d6515265ac155196932ee0d9816e996b06cc0b84cb183624fea64fc29304fe340263cccb500e531ce0228cba95df2bbc57c83f515f5319e5f08c0307ee262a26bc06103e60aa4695851509ad310e1029332945f0fc457848038eee1c7a1acc3590a0713b42778c9e86b3024440183591886101c6338a2f04fa0a4c2818d4098cf00dc29687cf18a3319c3eb4a2f89da13bc673480389da13bc6b593611a79145e022852d089231ca26bc26505f608fa1acc4d70a32145c28984070d2e13b435284ef012214a4628880326c20e2c031861f1a8a18542238a2f18f204541ac8cf504fa350263cc09109da13ac4208461263a09fc6a0435986b200144208c7919ea01240828e75038a01140178d4906d602643b68cc91a75314627684eb0bae1764628931d1a81200e68a8d470122135c28a8cb110062102658cd1505260242401c27d051235046a1850185524ae226bce7d1a2a135c6a088031a860a2404844d79cfa135c6a1826f1a29135e73e8d4703e6)) (q (ReplayFast.packedGroup 6 0x59965ec8249167d25064a9894112b52c6e1248b1aacc71adc72a40e78652039ab30c31d0636249ab2fc245037656544d5831f13d55976417824710412c861228b209283091c4a0565b96c2092461456558d3a1a549774bd192a2091c4d242f58bd60bd25e4cda902ce596423f8906966f2f5c5a989718916284a4a4cb3712e225225a9cb532ca92cde59b8249048a2f225a9cbd10496596a59bcb3704962d4ab2ad655133925c64b882471325594e508824513c94cf65b0824517a54a8650a824513d12f465e8824516bd2f5eb2992a117ae09145b252a1a5424cf2b29d653134527d64fa824913ad312e52389e90492243a509ca131896240412388faacb7092459c4a139426243412289e6acb3279452082491215595eb2b82452be5595e18d8920acab252c1238972aca74a844bb55978d46565c67a565196a22d842408b5496a3122c2418b50ac9f041c22e564d8036009c05b564b839a1a8c0268123004a00b401093530a3e578ab24d309031e0aeaa7bc01529ed587600f961cac8f30a461784cb156159164cf89a709962492b21c997183e09245ab557d8d3a1a8cabe56418b161732b02c9b713e6286c6e58a45140617e427486b32c09576e12b959a970329c45c395db170158fe3598bd48e4f016c393563d9a8a3ffc2de8ff885eb046431982f4ac771aac35481092a7155fe044957eac734104864827b239d576e0d695daac6f479c2dc91e4ac6b1b0c1a15617857207cc15e40a181425872613cc272b6d584635182b92bc607d2accc8f11192091c45455958d7e0d0aabfc6952b3255fc9e69324aaff5664abf858b01de020cad980b303ee56540e686a32b2611cc9a984231cf956560fb85a32b2957fe5428b9106322f52adbcb6f1859309e5b78c26aaff56642b695ff0b62566407780b301060e4c1b1838303f607dc0e692a9005e55fc67a96272b6d57f68e68275218946b684f91ad04fa48ba150c131054157260938112ab331a54ae4959925e2030cb0c55c981de56cc04185cd0d465474ac9934b08ea11cc1bf83872bfa16c428e93c9082e4dbc1ca551faa3e57b4ae48a40ac0b1344ace55ed8916120c60955ab89022a8c9898c1caa3b5814a8e95ed2b925842a8ed6052b565474b0b5605ac0a57b4b08847f141a091c4f055ed8916120caf65605ab56585c2409604ac6715341c45631a45a16e4915562f87764082b14c5830e65422eb1484ae9dfb3eac13f908a9deb3bf42de85b91de93bf677985bb1df957d606383e6aa9f57d45c98315150d351eaa78d46ac5b09f47f7562b87e22a32b14c4ad0836137ab13c69d0d4610742f356258d3a084c183961c99e715143e742c993ea0b2450942c7858e33cab11c41708e558860df81b3037226b2b0fcbd906422a1ab0ec5770421586e0128268a87f063ca1f5617ac2e291aafec5092bf95866af181f6a34747a47f9827f2345585e50a824713d1553eaa7811f145558562f685eb1459584e34e86950ce558465208a11048e27925e7cbd5150a2844aed8bceac1f04f428f54a7ab26529a53fc30f06360c7453f55b3831e56cab06c30f17660c8453c560b942206b45425609839e087ab03c5331abd58165aa8247179557b6af68b50ac070c6cae09601a84205d2affc54f03ed57f628585b0975b05540a98bacabf706c418d95c1284205aaafcc31b063a2ad2afbc1b10636508cae055f586360c3c53d55f386360c7453755f186360c7455955e38d561a7435486952bc557be2ba83a8ab5730a45e9824716c107e60fc95aaabdb304c1238bc6abd71aac35495e9812e02540d455e787fa0fbc49855e5821a0bf413155e3a67e07c20fcc54f03f1288e23f8a2290a311fc42855e1823e26daa18c18d2861577e0ea8230abbb041c091550786ce541aae7c48b2b9d576e08c95baabb3073c0e888c329fe22d2ad8c18f2b61575e34e8695064a19ca95dd2bb299157561ba8476ab7718c425f81552b7551960989464aba7122c56055d189162d22ae7c489177d573613d91d4ab97120c58055c988fe28caae3d30d095d5716264816c8b7f073c0e681d10b7d570e683838cab8306c418d8342ab7f107c2f342f5826234ec12b82f50e8156f625792d3061556ee0b7870d8e1a4cbaadcc4d325f556dea198394ab6b13449ad55b3833e03caad8c19f01e1569ead382bcab5f0c5406b55ad882a11caad5c1f103f156a60cb812c8bf7054c18a85faab4f065c18555a582aa55e4a2555a3811207e2ad0c1cd03a20adaacfd29b25b55676a69863306321ffc32e559ba57a0c640a9947aa5cb00dc9729328ab330b54a1a559786fe561a67ac5ab19e956569b08392ab270d9c1b1846eab2339a412a8306ab1f050415e92db289f07441b385e50a451fce16a944f03ba1fcaac6c1cf039a507aac5cfa11f460ee47d5558984aa179aac3c41508dd56162919583882a4b6aac0c0d30351550e0df831b2a8555fe29d8394a05b0e64816557d895e065c23b557b82362952abcc70d02dd55de1f78e54aaeb0e5c25755738e9a0a92ab8c6b3292e0c742f5924caadf02bc18f8ea892db0fbc4b652f38d8a06dc26392f3292d25864b283ef12c155b649083ef12392d161f98b44aad70ff41f98b42aad32c7c12b8b2ca627046498942f58e921d4c150822505e9559e0da8119015e4c4aab2c1410579558e0bf8cbaa627) (q (ReplayFast.packedGroup 6 0x20b608c960282d302c44168a11105a02c4542882d016205a42688bd482d302c415385a302d24cf441681b50b3e4c34054869d17aa0c8408c8bcf02ea120c3858bc7100a4f1499781610c662e42416c0b102d255fc05481bb048a595c4f28a69105a2d8a452c4d1097a13346004169aafe0a9c5b885a3016202a4a7b88a512e6242c49081c30d7e046451e95fb029a24640a0816892c307ec15781f692331aac35495eb2b012296abf80b1133d07e617081f8905b525c08c84d12c011fde189831f12310a9e590882d0d2a2584abf80b1054e1a8cb268cc50c5259643fb832906aa063c24188a518264b5c4b7c3f317d520b6abf80b1054e25bc4b0957f016220b4153530f8b7a16ec94c502d851a40f2590c0b12afe1a5415387f712c20ca41aa818f105a5964351964d198a18a44528aab2bda53a408c86e325ae4d2cb218beb261e40b2452c4890d4609245a888a514d22d242398119164120b634a832906aa063cb2c86a3133a20ac4168921023212244c48cc50c522f242398b2188ea10542a68b21297528f61708a3caadb4d2c96b85b08e271c4cab68bc0aab706dc0d6891a8fef1fdcabf80b12cb11fde058957f054e556c16880a9036a1a7435187f7155653a461595ed02320c84add8c1f0dc6527c0cb854d06fe4c3c9e247f7849229a45b181190fed5676b32824516cd55b61228b4aaab755fc058896f054d53160d689718232576a4b7c0a92cb2267449089a102320b443fbc4d10fed2126424896e92c355fc0588b528fef0c843fb4955a41a185490848499316091c4a342b38ada1642153d65b133d02c615383fd0d2a0acc4b8941d056625c42cf80b10b1a0ca410e95d7109102c615982d5054e06f44b885a30b4202c435e80a92afe122ca7b949d03e213d40fb87bb00de4b1c4b042a78d2a0acc4b885a301621af4271957f0d3a164c15385cd0432085c2c6835106aa0b540c68955061217e4a6285eb2ada132cace848b11fd53161f78984854f1a541598971054e50761a8896d84321732153c2b305aa0afc19f89710b66094c39b86d70b4602c435e957f0b261a8c245890311f623dc47e80bf036617e423f94c5099213d472a87b906ea4ba43a68475025e0a9a159c0b108fe122cabf81c312e2168c15983fd12da06f435e80a903f628f40378047016e2584af592c702821eeca0e89b2aa872cfc18b8b2692db02c423f848b057e0acc0de89710b461af42c982e112da26b44ed8a09141a132405d954d1ca925b61229543135525860de80e3091602f405d89dc856725c4abf955b2c221734b208219042e16340fd81f5147a011c2d1896d0d3a070c05b95eb012e0acc184896116e2592c8d15611aab625c42d180b10d7a55fc2c9848b08fe240448188fb120e06fc05f961106ea395426488f6ac2339d451e555b92e2556c2d180b12afe122c1f7890292ab0fbc4aa496187de25841898984aab70afc05886bd2afe122c480954311ed53162458906a7f30ee49354bd197a225e24b8c0b1015255fc34a86a312e24fe41a89309061a0c8c194818f147a0ae494d967b2ce54fe6a6283fd12e2531416a955b01621af4abf847f2c22279c05d89b9037a02a4a7b95e309924fe2b08c24927d3278434a89ab0d4613249f4932713d61ed4194878506aa063c23a92d706ea339c4ee555b891602c2a62c0b12afe122c48683fb12e255fc058848b11f624345e4869511ee06cc35e85930d46132427a87b50f0a4fa4488832906aa063c23a92d706ea4f5448153e98b0652aa4b8c0b12afe25c25a2c4c929892c862b68b1b8b1e148a51ec1fb03ea0184af14a079636092c590497792ee269cb2281bf0d8a53543b387bd292613d2058c0a92afe02c44878c4b13d24a842d183fd143e059cb3e8a4a82cf1a544dd869d0d6e0c84382873f140e1ed43db83230f0a18e41a88355280e32d416a818d072e4fa451e40b182ce06e40548695168a02c41fe96552ab60afc1a893090646063c0fd81f500c25844af156558b1a5952aadc16701620ff45a281b901521a54351955b05aa04f41a893090646063cb08d61125364b6cad5555b8b46518c0dc80a92afe53dcaf18bb7156a1adc5b793f9aab64b225dbc1b909c61a7434a86a302324c4c5c581312b5e2edcad5832306aa06340c793f9060d02c65a2816701520cfcabf86a301621a541948355031e1a8c240967726964b5c2d8856d2ca959dea8f824916a902c60dc9677185e2ac419093130162522c0c792d72a3d2d160b380a92afe2f5c2d18b452cfb16342e655c78d8a550a5a2d2ef03722f6c5a29312a5df2a241228a6c82cf02a4abf892502ce571c2d1892503721a7434a94932626269c2c692eeab8f55fc4d186c1124a059c08c80a90d2a1a8c243898d2b8e0ca41aa818f289213245e4816d0dc605544cc55c7924a06e44d394492625059e08c80a92afe1a745eb8b7112ee167c2d186c52bf605340aa8487133226340b384132b8d2d16a47824516894b2696484f497b72da41228bdaacf7122c9efc6bd2cf226e45028a4902a6132c319870d27bd59e612484011356276438289eaacef09242008a6d26262da2b3ac249164559ce96d8bc8ace30b44509566f998a18a248ac247122959b61bf8e74acd7120c4a45669822210aa5b8cb7112ee0b444804b71859a0b3c4874b1b96362dc2b33c24914c9) (ReplayFast.packedGroup 6 0x168c51085930d4611fc2428a37145a527472a84f506ea1ed4a4f8785268228fa0fcc7430b4655fc47b88fb121e244448185eb0d7a02fc1f786950d3a164c39f870528d21ed447f89090f0a0c8c0b083dd06a20c1c1cb82d527ed05be24581f900d61d0c2d1946309e60ff40b78a6d0b462a4435b81b90b261a8c2408a9b15462dbc27a8e550f6a0dd43c2949f26822a9a0b7c1190642132c35b81b90d2a1a8c382873f2a4e1edc15f863906a24c24240848702de0c8c0c78ba917421b8c5d644f38b46518c34a80292afe1a8ca4684f3057e0b0c1a8930917160c8c0c782b92536120496d8c1c89e72ad43848481090e13cc60e8c0d015e2edc16a943b09b63d72384cab50b462fd40dc8593015e13245db8e552a9a56aa0fcc48b03f11bbe94d8d0a83f31d0cabf8925129e269cb2285a3130602fc35b81b90b261a8c243898d1b52524c39f8e550f6a0dd43c2949f26822662035c7430b4655fc34e87450e12594c34e957f0e86168c3a2870912ba4cf40b486ef17720fccabf87430b461a743a28709267a05a44ae86ef036a0b44542811909062f1c1908bcf177202c435195cf293e104ca1d86e300d625dc09781f90f1201bc53e46ef85a206d405882452cae1bbca4b8a6916861d8c3b3848902321bfc3c68b492b762d5c209897701be0384a4295fa92ef164c1ef83dd06ea0e5cabe47098d3a55fc3a185a30e8a164c4bb86bd13ea1c244ee8a09135a02f41fb85eb0e0a1cfca3489f90f6a283c3c2816107ba0e5c51e4b2180b6076a51ec47f278a28324eec2cf048a597c4d589dd0ece0fdc3de873e93eb164cabf87430b461a743a2848b12ef588495092ef17b6518c08c83210d6e132c4bb8bbd291e3954a93837513de120473a8bca92ef132c35b832102320b3441680df2a4d1d165b8897712e6267c48589a112423524b3095950bd6120c08c84890ec61d9c4c895bb13121d143858997052e104c12a95b512ca0584ade497796e258844bb890111ee244448194d50ece1ef41f7873e92ef122c4bb495d97aa09145b14941909e087a3a1d57f0d3a1a543518743147a0b541a89309061a0c8c19481ab031a063c15c8255253659cc4a08c4b2cb21af49ef967901be26e45028705149125064a0895d1f7209242458aaa92bb51fc55849419282257408c848b175e30acacd95bb096212acb21495d84920b4408c848b16c62cb42f58be725792506b2d811912822ed46a18c2e92830924360840116621c145b447f7891625923e4c75328291d2e3fb891b0632257a3a1d57f0b2625041868a3d06460ca44ae8b210e8627d419985f9058a1d2c4dc8a051492095c31986b317911d2e35d96792cb11d0e3a1874b09162e0a3a5c24909162c7a3a1c59306660b2c2fc87431f962acc53d86b304ae18cc373874b0e9a1d543e4818305ed3f2e344848b175d1a2608c813105961a223a1c2490e863ee62458a688e8709247dc848b023217ac1658b2d2ad234ec3a186e69f7304c41658b3302321a2612b81532b5e1b9c3448d939b261d2a590cc4b164259d45c44b21836a2c841248ab1176a30bc08c82571a87591cacd4b2182620b0c5988a6d16d2095c08c92bd2b5e1d5c345957292bb164ca8d895d1642243447e88f711fe244435d83330bf2095c3198bc9a57a1d5c3aa874d1012061c7344b2192ba2c84245895896432574a8d848b05eb26844b2892105ea252a4aecc4b12ba24944b489a7035a046412b96452b3528f6abf8b36940f4aec9f54941805255fc34a8221147a0d540c78a0712822c84b2c856d0d462f24124956d2a3d2f262b686a32ada2d42590c9410052088451e869506aa063c50383fd0d7a1a541aa81ab0052086c0fe859309162c844f389b9017602bc26492c909ea01bc3da81f7262a577a590c24908fe4fa24a0c029044228f434a8355031e15b4abf8940940f15b4abf86a318962c84b2d84811792281cb3b4bc9acb6120496b9676964315b44a0c6a317922504503d34b0b61250696b8bc89233281c4a048a5862a0c5c545470993d6091450b46ef848a2d42153c6fb0fad05a635f963e816302f405d8b42805305a4153869500520b54a0e4029805202c4521869502d20a9c2d1957f0d3a164ca7b967d2bc658141918355031a0c2404c81f702eb011c05b4029854e167c2d1930d2afe53dc0b480b101521a74b3e8709005224845348a8d036a02ec1f98b2100de011c07180b70dde025c3c29341154a4f142418a9e805305a4384957f054e331431480b105a2046448c802905aa3ffc30a900280531a5402380b7012e026401485a30b3e4c34b3e81190d3a02a40ba81ad198a18a4a7b964d0b421a8caf185cd0432162c1aa830926a6063c2418d43278a136c7dc95ad11493ee681b8fb91f960894ab54d43871253a46a1491982d207ec16a957f1231560619095baa9d31a7435184b1095a53a4ac388a4a9d3303c25f8c169a872dfc5d295db182d35060c7835496433004b0c4175835a268408c86b30bd60c8426895bb090605d44cb89910e164f1440281610cba18cc4b24709aafe0a9cb3e80b1155a350c08c957f054e168c0589493155a35044cf80a9185a56dc19081750e124b1c071806f1642300616a81fa964355fc0588d4101520a9c2d19493133e56dc5568c2d064205d438492c701c601bc48cd4f72c3105a6153967d02d1))))) (q (q (q (ReplayFast.packedGroup 6 0x26fa582cb0513a611fc4e54b0589162c123f4c7e912f12e064e88b7f89022c0a5bac47d16012db669e89c915fa122c57c4a0994122ba24aed3950fd31fa44ae46df80b61b7a5a1c1cf04392a8e55e8ae1048e2bea54dc48117c9222641d888909022232548cff5200610ec7fd4a7d8a6e4682525c52d253114c6298852b219d28fe29685330a72495251ec3af2209153e2a781ec947346842298fe2946f0ee48394a239446114c21e9214944747dc21f91ee9443175c2ec8eca943f45ec2258fd6941f013422b936494132b641888a5c94032c3c1238ac0936b0c444da45c58d8217122d3c5a725fe57d24fdc9fb24b210cc92549fb8862111c94849f58bca59a24f6c0411d35277602c805721fd26661d983c522e11e263c48998936b054c66b49b39ec20ed490249af87e24d0243bcbc32b9e21da4ccd6212c15260e0aa84b7197525e6361834692ef2f1c2418a1090ef21dc508495d8d86170a43bc485141520265fe848114551a863f4939488f71a8423d8a23144d1fde3fb83c30762487a3fbd227075e48823e1c2070166087a3c4d621036e06c44db478782221182380c70102951d6e319875182a61d423acc205064e08723aac0a904351d46abc865e8e9f041c2f347478e7e4abc9f547458dc6136a3a1c15b21151c9e2a587268e13136c231410f863a043cae04705877647fa317c54d2a7918b626384f48aef364c73440a18d561aa42bb8211014202740d44331866217e416282570d1e1d443ad859f9cd213ce0bf82f685eb56741259664852f134c3384167837a059a0fcc7ef299105be98c932e801f003cb3e874282cf02bc264937e826f054c05795fa821f134492640b19eb2036c76a406b839e086a014c32112f1003e3a185a3005255fc34a806b001e043c521890b136e286c5228dcb13ca02c40d7832109d20cd40b3832306a205bc15f813682df037c7b44167948a26dc190869d0d2a164c3518a0302a618cc0b389f305aa4c24a21818d031e1ffc15c932f253612c42558dc482cf18cc35985f904ae20243aa92bc826f0cd427483210d661a7434a859306a20d5416a818d031e27cc2fc81371462059c97583071406054c31982571b2d059e3518472826f27cc34e8593026e0c1ca338a02826f27cc34e859304aa4bac09b85fd0e9e05543c68a392aea0f72087c00f0e86168c0b7810f02ce0fcc54641678e86043c0b7806b001e07e401485a301620bd41f98166821f00a43a1806b001e05bc2d180b103f20bd434a86a3052e29a419a810f14e20b541a893090646063c15c929b09064b6c54f410f8d2a0b442d18a8d09d21acc2d0859f0b261a8c2fc848909062a5c54f810f031e0d541918a790c66095ca32410f90ea21dcad686e30a460e9455284db0b160db425d810e852f00a43a1806b001e05bc2d180b103f20bd4168874300d6003c0b781f90052168c05882f50d2a164c3518167023217ac190848309e60b541a893090646063c15c825525360a5c3a387410f1a1d4c1ef92bd06ea342c5d244f38e8601ac007816f03f200a42d180b105ea059c08c8483064213a435184f3064618b45c08b7f16da56bc0978473082612245bd462d836a046419095bb09061a7435184890d1218b45ce8ba51756065c20984ab12ee12c43c3863926f913ce3a1806b001e05bc0fc80290b4602c417a8167023217ac24183210d2a1a743518355031a063c27983070c5a2e045bf86e3024e4052316c1b502320c84add848309121a245ce8ba50dc62eaa279c5930d46095497582970e8e1d043c6874907be1b9c1ba847716fd059e0da86950d3a046419084832b762f8c5f484f316ea0b541a8930925be0c8c0c682552536059c5cc44f3836a046419095bb17d2120c5f186950d4612243448bdf17321b8c1918d4085eb06d42d18aad17da13cc1f982f489e7046434e86950d460afc161835126122e14191818d031e2ec415c82552536566c25884bf0956308217ac5a317da13a434a8321023206d435182f505aa0d449848323031e2ec415c81530c6656bc12a929b05ee04ccacd8759182a12fc3c6897718410bd62d18bed09d204640da869d0d2a2e1409895af17620c8c1aa818d031e0c1c12a92eb05ea1bf40a580db1ec90bd62c986a30e921e1409b83df2baa30520fcc5a3185a2abc5f782d109d207e408c82d10d3a1a543518b87026256bc5d9832306aa06340c7830725d6120c2398c1683f32fbc2748aaf0d2a046435182d506a24c24191818f17660ae4ad7929b02664b6c60b416f801e01ac3a185a32afe1a744cf89a112420b4408c8321035a56ec2418997132205bc4ac82f5064605846fe92d3278905be0d681190d2a1a7416a835126124b7c191818d04aa4a6c3fb8167ab3612c4255400f80d61d0c014816f03f213cc0b383fd0d6e06f42d185b3001e26bc4d580bd0b4626bc2c986a308fe12144d989b1293a13d472a87b506ea1e14a4f93411369003e35b81bd0d2a1a742c986a309961cfc3da87850bd652ac38294690afe1c2405e8e5507ba0e5c00782bf058a0d449848323031a063c50089ed05724a6c257400f86b6132c190873f0f6e1fbc997862f0c5a1a14a5586b708fe4d442a28527189e1f3436b87c3001e0df2384c9fb064608820b3c7430b4655fc1fe89bb13d2287c9a4816689e707e40de8743149627ac1fe80bb0d7a) (ReplayFast.packedGroup 6 0x1e443cc829319ca0f241d98e611c56116ca798e530bae104407b81249c6b026c1d98e2a894710f4251853d1bea34346c18c851ad2373e27484e30b7a37b406f932e9b07360c10c8dce9b070a3c6864cefa58a11c2251c43d19de128c6c14dd58f3210226c1c5250786349c655c0451863139c27184470c2a360c1b544a3878e3754677843d0a4a31d471a843b1a6e1024018803900861e6c3bc8d89075e1444287850b09c230c461f8cab1a263464031809b261a00bc08084a29c6b375463a850b1a4253cc1d78d189b07360c2464dd5887a14342858525008a14f469b83c7075e0a3c1498e351ba308646e894f31ba938d664a8c6f1bfe3232677ccef08792fde031838c97bb13a427284e717ba50a45fb4e1d88ae4d126ffc45719c533be2928d2d008a34dc1e18cee9a6f10ec69b4cef878e0ebc6774d3786d64cd42044cef8a1632747308e2b29e6394a652ce67194238c4a798e568813139427385d7081131a60758d4c8947011c97f83e30136128c0d480eb016d1e5e04d802e89f70264017443d89f633bc27284e70f2e37fc02183c707860f141d78ca51cda39fc71a857129e6396c07e843d08161b743b8836b0a7234da3cbce1d18d213ec67787971cb6355e27384e3028a10d42478d5718671e643d147978f2e142c29d8e7f079a0f241d98ca51cda53cc71a47979cf20d8461992e7194a013c9b784551cda0f241d88e7f1c6a15c4a7c930d0136106c2098796a5cf0f341da83cb1cfe38d4736857108aa3a2c00b936e9c3b39e41b084fb19de012c973936f1c3a396c22a8e6d07960f241d88ca51cfe38d404d857129f24c3420d841318661e5e27384e3182623843cb52e79cf213ec677850b0a7639fc1e683c9076632947368e3529e6396c70ec38b1c3a10d46c486f91aad376e3d3877a9b5f025404d92cc9b1313a427394f49aaf139427380fd081530ce2de8d888f3f041c0174797a85600ba27dc7971c6a13ec69b4797986637fc1d983b11aad13ee6d78ca5186637fc028809b09f61e5c73683c91cfe389421784590716396c6348e790a5a139427392e7001a4ca43cf840a8f2f36bc65284fb013630cc6ff805109d2138c73d80b71cfe39e406a85b70716100c63493010f2d36be6198dff079a0f2c6abce7f1cf639b227dce1d186637fc04d8d5700a213a427284e709f613dc292837726de1dec21784590dba102472d4d57986637fc02880b701aa13a42718e791b1216f42018c4f0f2b1e543e84c339a6e14e46198c691aae387402c83c7075e329471a804d01364b9a6abcd37186631a498e8d5700da0d8c0e683c7078a0ebc6528e7f1c6a013404d802f043204146ed82751b5d30ce61983c7194930ce0248c3309c20f141d78e7f1c6a15c404d930d016e031c07592d10c514cbe20187950e354c766c4853901c232ca98cc6cb06a14b9e01b80b701aa4b9a980c72126514bbe36084f4a57706fcaa252af8676181435752a38b0e4f2a841c5a51d9534d60528d349fd34a8c0f84f4ba1060a4c13e8fe89e533ca413e8f4aa543182c23a50839f4209fc841524da80a0992925c15328f64faa2f0d04320420edc81944778c0e1abc2f084768193032433d523f9bda1c6c39d824e9997332c127422f817e08ba913c6010bfe148a58dc589163548863078ffaa43f180c30f508b8c060dfc96b819f07d5416e12589789e3f0dfc1c946718d8e19c2781cf0304fe3c7a561d51320b501ee301847480f301ec00080789093422c561893b048a2ba2389c7131091467e2b883aca1ff1544357508ba116092c1238928a1172aec124892ea07f533c017935f00c2090280dcaeb127a092c58a4243839a090a2bbc1bb12b9114e0dd8344889b06ec0719391068505e622691752336114c7ef417782f205dc2bb44f38ec61d7c3a6875309e60a92806d59f25bd3fee0a08e7525b62fb4a884fcb8d221a6c30f4fb9a2d645a27bfc69b19a93da634e86910b953c9617382b69d971b342e8474b9d961b0c125893f125a1d2ca644ecb95da372c56986b529913a6e5268a5d048e294a748cdcb062629425edc36317b5372e5298aed06322b4a6e2d60d2bfd365e11a854e97b31b0435b8bd89b27307c61584bf1555350e562824715d5350601a8e90997709249ec45318a7214c20b4c6bd02d1312e0da955a8dcf181cad642cb85961b9a60ec6072b0d30362ce93d4980b00e49bc4bfd8a664d8a5fac60f29d92fb62aa94fa97cf04ec98e4be5879a0ecc7ab4bdb8a9a148a5ded301177a0f141e683b31ed52ee65dc8bdb078a0f347a94bdb9eb20f4c8f64bb9a41e47d41e38f6086cb16bc1b28bb92bdd2f3e1d991ea91cb0f441e18f5890bb186430d919e90132024602485190a2239442e485190a2215424188e090a3122c4284bc987860ec48b84a1f943e111c2248fe4978f3f8c8a8827f23412f0e2ba83a4977b2ef41da83c7247d2ef67b983af1efd2ee601385a8976f2c445808483139d203e407901b089210c481f4b8b9716300a5d9c443088249225d8d19b229a09fc7ef454f80c2153a5d6c3b71ef12eae25e84c917fd2ea679383af1e492e862eb900c945f0f2c1e8917288a35454227c3fb145d11362278fe5089a3f5a227c451089e45ea5c5cb8b14522e6623c8a329717121ca9f497792ee2f4a2e1c6c126f6170a500ca0115cd2e1e4e889c5048e)) (q (ReplayFast.packedGroup 6 0x12ac1d0852486ef13a427384e30716522470a8e5308121e6c3bc87a506ee4ba4246853f1aa218649d281f31b851ea621e818901061f6a3c8c05126dd0e8e27484e30312020c25184e717c6233c46887910f520e8c3e88bdf087a1f6e221844b1cc24dc467247d188260dbc39e83850a1e318472984a71aae116c67243a38f521e4427484e311a2233c2738be30946020c0c483a317be104c1b7873d070e0e142878c611ca6355c67293710956028c292c15b005d0e8e3d4879109d2138c46888cf09ce2f8c2518083031210f41c98433070e0e147298421083e127c29183a3005e014422185248f531e441ca4795802e346a3c8c4a3010606243c88df50ab20f141e38e73039632723c8c4e909c6234446784e717c60e2c025936f0e7b104c60e949f08e21a6c3058197258a148c1d184ae8d1b33d41f283eb073e067c95085228b4f06641f184ae894713a427284e709c6169c6078be9094611c4237819f0d460faa2e4c4471be9169e27184e511ce13a45f484e7181e0d9c0c484a30b4e2ffcacb83e507d6067c063809f25ae265c1d5869307fe15c42e48c1e8b4f138c27284e917d2128c2738c0f087a1a3460f83ff132e031c1f586a30b4e11d4a1f808916111a3627484e509c62fa42738c0f0b46422c2f68c208d070f941f3869d2881190e25384a90d3a514a31fc16127a5156671583af1be9143e31f86430a45100e2d192cc86e7031c1f54083887a020c1e285b70a52062420183b30a1e0f2434185591bbe380c22a837300960e4a341c5290ab2383a287c403087a020c1e2873d0d1a1a0c287468d88861f6a201c43d01060f14201873d0d1a0f24287473d89ce138c6f5861508661e44246468d88061a0a345c04f1a251a0e0c4843d0d06112c219937119b11a0e21e81891af61e8c3cc840926e21a32287ce4d08661a2a201c083076610f41e283c9079a100c6f18def190a127ca79851b1c3a330c1498d0c8807020c1e683c9076610f42018c99191a115424f89f518ea09f463f440381060f2421e86150b6e14a40c4804f26de0e2c22a86830f2a35f2041c43d0806143c041873d2866389472d8c748e7b10f40c4842f0f5212c49b8873c8f5310f421788cd03120e2c3d4804b06c235ec3d186d70fa2362422c8c89198e09fc6cc81d1022217946188bdd082653e41d88e02986333d41f283eb01362646067802e919b10bc1b08189087a35ec3d187990812233422f8c950fa20144251879318620e0c1bf83811322148c31f92fb094e040c051802e98632f7498684a709521a6c0cb8472919b10f42178d7b0f461b5c6c48361031211644668c9918de322413f8c7f076207442f28c8d0ae2148c1c2838117b923361b0804f07262334251841b0832104c5ee838319ea36bc0174bdd89d2139c2718be2919b13a4272899106fe104c466499189ce138c47040838806020c0c4843d00964dbc1c5842f07961ea422a87db9c6a1f4636b87991b12102470547a99c1e36246ed8d7a8107100c2878189087a020c9b88e25085e11641e5868a8f2715bc2b884a68d171a2c726479198661022041c403087a0f2c041842f0e7b35ec21787a30f321024346845519be0a4c693468d99b20a4c6904683885e316c6bd84550f46375462b40838806143c1c98189087a4dbc04184e709c61a0c1bf8bf88d0713a42718bde81070ed400b868301ba020c6b1844b1999020e27384e306fe26440418b008d07112c61c45258896337a287c43d09ce138c2928e670886185424684030f461e642048e5703121a0c22c850e8d074dbc028850e8a4b100c0c4843d26e2143e67482931a61100e28783c70a1e100c21e8ca10a4a10ec204879b0f4a3602292c525075e38c2292c3c3072e395c2948e67194a127c28d8e1d19d2010c6184403887a0f1c1e18683075e149404d840304321a34693828f1bad1a362b894f31ba20a3c69044038a5213a4271843b1a6e102401880450f3633ec3c985bd080602da341c3af0a4a32643418c9508761a2e204879b0f4a35ea341c529093e111c6188bdd0086115c63745258a5232ac68c450f9bf2143c6428d691b9e3432287cd830879128e27484e509ce138c607837f17d1100e06a84028313128c29d85cd0311124e2d194ca88231b3490f4189882210f42518d850b6e13a427384e30312304c78f8bea831310f4292850b094610446968d85031216dc288850f07920ecc6b78d7d0136013ca7984e709c6304c1c58cee831316dc3c88e6d0d1a1a2c0be818703121a0c27384e30c2a158c3e687d50fae1f4439187a90e421cf43ed8d7b09260a4c0e9800105120a3c13e85f10296161437e86ff09fa15a498a87490ec60a941a181db0462093a3c8c5b7009e13a427186150f2a30fc3c884030766035468c8d13813602da3c8c7910dae36241c58d128f2b13a427180e108061e542b14e6d89d2138c070932f26513616696853b0a4a36142de86151b02158c3d387d29b0335ec22184330896399c72b8a0f19d135ee27384e31af534b629d8d2d1a620f3463a4d2d9a5a0db46c080511cb70a4c6374e3589ce138c3d18d7a9b030a4c6c08c6e8ab315146c486150dae15626c0c27d0256041463f4d2d8a76373c1e68d848823128c2088c9d0a760f3473944118946013c696853b1ce6142c21e84e909ca139c2718d810b7638d405b80d50806) (q (ReplayFast.packedGroup 6 0x3b2a62ec0c70805316e30184728937055424d4c57836612dc27a4c3f87fe4fba61cc60f2ac930c68a9827b1fc91a0e34190b0982f0dfc1b94c15841a1e86322830a8f3708242d647798a8e36d227fc3d3079a13fc8d946438c864d8201dc43500751606969821e8a0f005c04545058756356c1becd3526e60e9a055c45b024d0046233854506b6185421985d701560044006837d0ef61b5c3bc87df0f9a141c2c085f289ff0f341ea83c1182a472429391c71fd646fc9b8845b0a1a4734842861517fa1c7438c87df0db6158c2c187810866338c8e240ab8bae151429784670c2a10343cd87990db6357201dc14501fa0d7c01d805908ce1e8428284ff06fa1dfc37d86ed0026048405580728f43051407e803b00b2119c20687a10df61bb409080af00e5305608a83cd2aa1303e24f842a97f309f414782931fcd204e409827b051a46c2409d01504ea3fc2387c1310e1e0b2a3e4c1af015e204a330c3210bd61982381c4d1275a2f742bf87030f9208725f4c311272d2f760a9831902e12e9625f95248ddf1bbc96f449b836612dc9779427093529d649f824b15d9229653f88a514e91ebe325832a8f170ca41aa463589da502a2fdc42f024e05e21eec4cd0bf505ee286859082af0e6431a8157267612743d7817b0f160f72179c15305e52e5636485ca945b118c74584609457050430792df057a07741734a25858e291a3cfc0490f3d201e1fd962887af1d2c40387692c6a2bb44978ad307ae2b9a4fec9fd14820fc450d49fd87de38ba466c6b902aa12fc66b468585ce0aea24ec4f5284e12720bfc9c9144e05fc51586cf119a241416d835107fa27f217bc68505ed27f64d88329064628b4a9189fc93e302bc07248d98da20d420bfc9c911b20b544f8817f061a0ca41918a2d026a27f20bfc6131362289c35e8b9513fa50e40bf8321145a1b2c466890513be02ec51389b1035e02bc1fe84c919d613d451487bb0b1a4b1c5d280e482ff2e544fe8a270d7a236416a89f1057e26c44668905035e059c1fe84c902fe05340aa84f5144a1ee4323874d2b212e9600785ca972b289c35e88cd120a26c40a98a91862a059e1fe816691b3288c51688cd120a26c4b0a832111b227f4a1c832313be0d448b786d1049228a2511c329263123664d88a27119a2414468c3fd2a4523364d881c1119a28ac68a8a2d11a223641a78e0d061a289c51485eb1c3523664e48d15145a233451589b105aa27c4190813513fa0c8c46c94171451264613f907c92f71b44a1a48d9944e28ac4d888d90f6a45b246cc323144e138ca1c89df0b3607041aa89f10bf21ad432583330f8a18c451284df1729234626889b0919b52d44e4482d8b4a4f8a3ffc31702691fd658b8aed14c2091c1888ac7040a2b723edc2d70fa3181431347a994462a423a4c7491f2a3dd41e28f888f4b45ec7a283c723251e5e3cb933121691e5e1da83c7214d1d263a483c707a64a323a4d259079a49223a0c741078e0f4c9444741a4aa0f3492247058d46153c15d46e98ae20eaa36fc6df1ea63d641d78f568dbf1b7c8f683b523d51b7e1e387048d1b196cb0446839e9646e413d90228cbb4a241da92748cb7147428885908487073c1214643a5b61bca30ece7517da2fd230bc33b027254e430282b88b93012409445a7963619ca2cfc59f1a51071e0e386de8b3f1884296859f1c7e16f46bf459f8b3e37c4203855d0f9a1f5c36b872103a64ca4000804118ba33841c58e771c22185c727459f8b3e13ac27793171c7e0ebc714459f993600141498e6e89f3119ca7344f387f64bba207c5d7081d0a9e29d94ee8547013c05b415b82b6044a14ac29509f213dc0ecc1d904010a560e981830e2e13f40c3c72b0401060e66881d2826b0b1412b85f90c661acc2f5859f0e821fd43ff8d3b052a187432d8527026a1d5c17b8183066216d42a0817780821ba209ac5eb0c661acc12b82c50b3e1ffc32d857f0cba17e43fa861d0a4e1d0469d8295008213cc0bb87fd0e9a0a8c1658e690a8e061c09a83310b2616d41538a110ff22902153c44509960484153855c82ef0b1412b81768b3f1d243a9859e8ab3063c98445258c0611ba270ce851d1e09f474144a5838251da0afc15f0a49128e0238796887b180c36786268833513432e440983820d3a1cfc50f0a460e7c25643a38656137ca5f43a182c2191c1834383859a20b21bbc38d29be0e4a0c4c93907fe2c3a0bec3ff12f5020e041843d06ee17241bb83a30946062421e84e709c6102420c836306fe0e0c1c088e117f2143c22e84610b4e12c42698115182e2a7c0be839f0742148c25285e7244e17ac60a44a589c6139c4708105005e01241ca417d89ce138c470817d0c7e4b345d286a319ea5624acd441986ee0e32204c3770746128c0c484e109ce138c1b38559071e10244708bf90836106467a83e507d60e84252849f0322069497c84628ab30d9c1bb83a30946020c0c484e709c60dfc1c088e117f21064291839f0ab10dde1d184a30312139c27183610f520ddc321837f070623845fc841b08320dbc0178cf50742032c966464386c2139c271840911c22fe420d841906de115467a868307d60e844c84409883e104c46c868c86ef0e8c0c4808309461ea421e837706c2139c271839318c2394c6ab837f07060e0467288e117f2143c22d80510c86) (ReplayFast.packedGroup 6 0x3c5f680070032009470549418c4a0d346ed806306c637c400381f5003200946fc8e111c060cec9eb8d310272154412d810d07121e0c63489409c2337e46f881f5069a173442487831c1f4b4c11e4df99be2001c012801903ea18941a68ddb0b9a018c1b18df907121544705d3d71c0717344fb92b32a1937e63c192cd018e21226f8cdf10c4a2eda6f8c6250b9a37c40ee8df52566547a6fac625069a27ba6f8c0890c4a0d342e68d889bdf12046014c13890e304a6f5d28f078a49f26f1c8f9138a092c4e84ddf882e375a6edc1cd0056001a6ebc13b18b537563019622998f284c51fc48716a514c6052821e89f728fc298931e869b18941a6808709f60e2c0378a231baa331c6eb853114461734a82951f085e0dfc6ed8c3d212a186c8604ddb9346291c6148c2f17e202f46ed822106462ed26edcc290d6e291c0da80a9098e4b226ebc5cd23da42a49228a3f0c36268c5238c29185e158c0da87d70e4237b49898ab0998f0e2c27d834d010e37542e6951f06fe331ca454dd58b9a51c451f8d51008a074c38f872f06d610bc22084311a7a11241bf94bb1a52522c24489fc9a5337542dc8d292506283c93e4dd5a6ca49fa6a8cd510b7a530a6a8d2450b7649521a6c4fb00c60d346a84dd18802548a1a6c6f3069a373e36787da869b1bcc27d85cd00c60d34307808b1b9e547a1a6c0630aaa4c8437984fb066e0d341a89309031e0ae40458019008e087c6cb82fb1ad50d3637984fb0b9a34dc6e7834d0282547a1a6c4fb1a6e011c6e7821f0de60ae46e8834d044137461a786f30b9a0bec94d92db2a3d373e0248dc3a8e2370c95944fb866e0d8c0428089038250d434986950d2e1b3c6e781cd17da1bcc062932d271e397ca9d84fa9b9f02242e680071b6a51c49598bb7027611cc0838dc3850e52ea6dac0891b33555c1b24d8997ae59ac5094d8596a6360e509848112912ed62458ab1176a522ca918c2e96470b0c59145a7861a553c6c193f10b4e57c26c1c30d2a9e587c9f885a78c7a169a6c0cd81200a111c80a4d818892112c9124c1b8f064b4a5d3c24b15c12a86aa78ba7155626e42408aa0974f2e9c60d8c2b090229225d3d24b174e2ebc2408a049aff296c6beca5f091626a23fac7f5114a0c7c6e54d7ba2d658c26b7cb7f161d35a65818abf048e2b8a5dbcb05176d357655f82491269356e56282491279355e301860f05c535460038d3b8032022a69bc063011534963658d249a6300ac0128019278d34b68f7843323ed344e8118443203931b6224844720950d9604489d0807f1b6ca2a40079a2600fc1e28365007e16f4689852b00c60d8c63690570a8e15743e687d50e461cbc1e38f2d09f641941128007075e0f0c1b590bb219610c4251809b218e14747454c6d86ca00fc689852b008a31b41b58447222a151c6978c54807f0d94689852b1a5a430c02293db0a5600fc1b58047085e1124092903a9a5b14ac1c585b91a5a41542a3855d0f9a1cac391800b20c613ec9fd4d2d8b7214ac02281d30e3e1c6439786db06d615742238547221d34862a88603071100fe2958f87007e0dac223928c9a270d941c58d1321f2491c2a38d21226613ec7b990af1a4f31549ff8dec9a430d941c58d1321f2151c9238225215e28fc62a87cd0fae1c8c390800703a513ee0e7806306c6011c27d4d139a260e2c69081cf2152349c1d990a69a430d942dc8d131a42149c2a3855d0f9a1cac391800b0716417a005c2250ad2381400582009a4f0e2c854806306c6128c9fe4d218716414a689c3650b72149c1c58d1303a61c6436d85630aba151c6774d1380820d8c031838b06ca344c6908d2720313486020836300c60e2c1b28d13008e34840918fb29a4f011c0914d218716151c62a87cd0e46001c1d982251a42073c3148fc49a43011c0318363094600bc04c912c9a27149c6898ded03a63cc47b680310a8e31543e68723000e0ecc1128f6b1a423cca689c5b90a4e1c6436d855d0a8e344c87a436587161d041c58d27147e018c1b180471a5a00bc1b28c3d039e173492292551a6e16ecac69373105e0fcc4694365839e173469d823d2b1a0d9492292550b7620bc1fe88ea86cb148428883651a6134ee2908d371a6234ec1e28447251534ee217843108824a3c60792929a6f073c2e6924521ee495489885bb044a229a696c09b1a6234b49224d319a6234641d792749a634fe49444d2d9a3249523a0c7411f2234a63a08d291f0934661e28d18994b32948f94d298e820f147b84d27871642b486083c5219d34860e780a5005d0eb61c485130759346e08385c89a1b343417182e7187207046a683889a330ecc91e4d13879a3cc2686cc5b071235340e082dd19f7181415e4cef8c2a43ea20fd5b12476107a674c6cd284a1742672c4df09b6338e24f846099c3528426f4cdf8e86136a3cdc51b0f3533661b183852b09335e0c8824099a30fcc5784ccda9a22672663c9fd091625bc4ce4cc3818e03041d4441f86c60e141bf85230c0e32ac23994bd005e107c70480a699570d8c1c2813b08e6108c2914ca5a41a0f1c7af4ca1aac224e264ed0990c2a427264dc5a5001d326611080990439282e0bf8a0a992b1a4c35185d0991b163410e4c8997da1bcc9b992df26c132163738c7f8b4658ca63ac6c71efe19ca637d193088e45ca630cdc70d46)))) (q (q (ReplayFast.packedGroup 6 0x557c08f89b8869b018c0e6800707160d8c042808917da03144a0834d247656c4210802f27ea081c35186950b4a16bc05393610c3e108c092841f2a0a190c4ce87f50b4e113c3fb8bb3028e27223fbc287217d107e2c7841e8feb190c4ce85a70fea1fdc9059287263627e613f91c68fef16f47c583c7249d1fd63fa844515dd1fd63fa83d123da492498d827f23651fd67ac8f89263609fc7a445a78b4e1fd478983d120311fd62de83cb1e2d169e81b85bd2081108e3718e08884302245f680c5069a03c40d5932d06c6018c0e685550de6001c4a0857f071600945c1938f276607f410a84210c864b6c96784230b4e117451684b1022a041428284d30fee1894302861f057e1ac455087f513f1285e18a8b9693f32a0c4fc96350ece1ef4385935b15ba45b456b49f993f22f5450b8481179927e65038b8f172212044fc4a8397122a144d6848115052e26b1a876114a207e453047f7a65a0224173907e8b4f022421086f325b60d34ad8923b16da189498d95c888474dac95186930d22097c2f344218716001c0448bed128210849678063004a07341b1879f0aaa28b45c1938f042a04441bf80c527660d349968505084a4a8c2118d811d9a553a211cecd171510860888063004a07341b1879f000e02245f68b83271e08541a6932d0aaa1bcc4a0838b26c2183c20b8423084232ac951919f0b1e137c76695510b4e1fda5c1c08917da0d3499686a30d2a08d42d78643022242dc644434d81121bcc5f681cd00c60d8c9e4813906992dfe3348462933b127c26c49418ada15cc9c747c3939e2c44380c48915f1038e4e4848b15f900c666a82e6800f018c1b18ddb01c6001c04280310f850d360318555264200940628089067a03ac664810b0a0a056e96786428063009438080070112038c1a680310aaa4c6ca52894102b6190c4adc37d259d2506018834d0aaa32e415880632642038c00380c501120cf408581c101d60b9c4ad93b3128208824adc235043d00c601880e3000e031404485cd00c61e0c12086a32c6604ec23984172a151c060718007018a022419e834d00c61c0408381050202040c4ad82410a9a34324adc089067a0e2c2aa8cb90c860ac4967937318d24cb4173861f0a7a1a442f393468e03001c0428122806300c43808741885e049a380c38b09f651c461e8d5080630e2c380400781c60d34018800712b6018c0458031000e16f41c580470e81256e0f987830ff70fec1ff83f112fd001e018834d0b9a001c0f9893b07fa0622003c0e30716001c01286fd198a2ef237ec7832bde383a018c0e304460d346ed838b09f600c404381f3000e1fec4ad899d02ef05dc92286fd207105de5bf90f52032151c0bb4b7f808a30f40e987190db6157422485471f6d26767d290552152430422480430a8e37041b5495b804a0e2c03183630f3e13ec4ad90c3198a4fea4adc95b0f9a1f5c391872103a6000402290f51c0a49124adc95b21ea5154922495b987a10c46f59455220d1fee27d94711aa21c0461e842f088210c4694403180c634ec40680e3069a376c1c5806306c6001c0ea855526361fec045934f002e00c44ad899d0e82184c75b84fb0e02074c9ff8562933b08841a482e692b732e415894a5067a088410f82050466365c0d4895b0696058c357853d0a1d256e11082e712833354195480d80c64da2380c4fb28e23544a5d86fd889230f2071c0e328e20e2c6a8834d1282001c01280191bb613ec0318363187a10bc2188449088252ec3cf8d290b7a37aa071c5cd01c62c3c2e680e313a22dfc1a689410b9a038c4ad800702761bf458a8dd52a151bf630982e281c70d342e6838b06ea01bc0448d310dfa28cc4f38a13121a0dfc05d82db143a5964523859d07ee06f435e83df1caa1e3c25886f701c602a440646fd869a35bc16d85cd01122674698895b057e01bc5d786fd18522aac5c1811902621c0416546fd933a0dd46fa848b16ca2e2460c813106fe04640a58bf129161bf43c28c0c975f0d346b782db0112256c4a08007004a376c1c585cd00c614f4a8f837f01a6095419b83632a3e5414276838502761b9c20b84610a4611cc08192d1182a1a4c34d83490ce62ed45c18257175d37d62458ab09adf17340448d31069a250400389491ade2d4a6f8c923048a29aa6b7c13b0916121c5eb8dd50e2534c6044834d0b9a119469882db1b0934c623285cd2a3d26760dc81b51339256e1a68941000e17345dd895b01120b5416c8d8892b70d344a080070b9a256a5ddcc3902224b6a4adc9d10272256c08892db1add2ee62408b0e92b70af461c86052a1925060f98bec869b0e2c27d85cd069a18944a08d31010e02240fa895b14262f5ca8092df05a24acc24584891c2e2aac08c8f9d187a3fd24adcd3103ea0774312834d13de256c6988089071633145dc495b86c6018c69880871bb600bc0fa81dd1932081c186821f0946256c6fa92b292b734c40fa81d5011225041bf8625069a17341c58df92a322eec6f8895b121a51ac4ba4bbb943a2ddca358bba9bf32fc451289a31be30fcc8f6920f1b330ee48ff4d3192820dfc69886430de64b7c0888bed00c64a6c6cc820526d2087a6cccddb00c60d8c04287c38f8600ba698c9410c4a0d34031800717ea006404585cd13ee4acc6cc49418c4a0d346ed806306c6250435196330b5e) (ReplayFast.packedGroup 6 0x29d458b43d7869a05dc09a81f90c86378c0318135069a07e43c18d2102ee190c003838b01160124a12823d1896081410a81fd0afe187c3588625057e0f5c3a5831f1d211d2e6c083430ebe1d843a987ef27da1d2c12584b108c624ca1ebcae915ce294c6e584cb07ad1f6e16682c31591190e0629425048107e60bb86431d3628042658b87037201bc0fc831f292e0b3408c87630ece1bfc3859563029507e650084cb170e2aec35b81b906ea1204571837f03f22b7a321cac7162e091c5764507890235a20bbc135069a018c36787db02ee022c00b8019008e190c1aa818d0322141c34d86a30bfe0904133830703351c0649c82491581190e186813502ee1b3c1a680070afe0854191861f0d46180c11e864310a6357451584811271190e5c08b0e82ef018c00381c1026a1b3c1aa81770a0e15441c480c7043203c2283c1350d9e187a0bbc1350d9e487a0b4c56d0ade1aba09ac169026a36d40bb4169800e16340b48891111a122c41d416982ee05a4ad880070a0e1c044e78363176e12241c2864315f11c06283817702d256c40038363176e038c1c286438dce4a8a283c177069a4d741ba8b1113a62c6456281b90d6e131c0fc8af508430dfc5db41f9817e1674abb4177826a0d340038375084607e469b801b0716001c1a6813502d20124211837500de16346508177037a108412280bb2a8e4f8c2c985a32bce122c4ea949d2cc6271a210c36309162edc07189bf070a4b54951819f0dcd05de0bb89cf08422b9a0bbd3e30b46296c57880af07e63db47c28f270a5605da210c58d048a0b4c560878308410e66245893883f32c4449e81bd0afe0ff41cc882d25c64afc5758b190d8a131c10284f515b61edc18981f8873324f41fe81bd158a091405d858d15d62c649f186b7098e164c2d18e5515e90d96442881b048a21fa0b4c80d026a001c10b836516222c3c10c80a90afe505c2c6878902d22c4c5738a5b063e1c0c268952515ae37f45844365800e086410b80a9026a15fc1b28b1513a6297ca0b858d037213245758b190d8a0c7c381952515b637f45864365800e086410b80a9026a15fc35e848b06ca26a4a0b858d036613244e289d5275a0c7c4e195251bfa273209ac34d000e0e642838135283e085c99641358732141c0e08085000e018c1b1813508120d54349869115ca2c444e7888d0c864f24059870109064b14580470189062c0423984170e012b961cc8507038204d4995833706ea2b9458c8ac513a6166c0dc8aef247656c40788d4d01722bd41fa96630996297a577c1b90152297c1fd931295cb0e6428381352656001c2bf848b13aa26a41fd94aa8c870d8c10d81cf042e48ec078809d297a066c183825b05c504d6283808507320d34003830d038215fc68a8219064603c4321813515b62a0e4e1848b15ad04d654183631622273c4468135297a2b2c2418bbb16012a0e6be8633099606cc1fd93a2945709245638ac1157239c452645078a0e356c498c85319420924ae94853937e092447c47f588e62eda283c399069a001c28386cb0f06018c511858f0b120ca41aa819104821a8c2a696332b1e0b8a321cb191626122c4ea450787320d34283864317764b6c61c85e5287209a23aeccd706a9190e03183990116012400c943904c63b32283c34d0f0616cc0038063071212662848c3687330d34321839905be1d741a686430f061264283475d869a16cc3218783000e018c1b180852b1a507c0628207042e0854120802f2b621a8cb1984731776044422882e504d9190e6a1864305ce16cc5c3861d090635a2321c5b3170e350c1c589f705ca12244aa85bd23e642642d3c5391879141e2d9901b13ee255224cc3ff2a2d0e6603182e7073110a61c283e98c1e563a1ccc78317ea58cc1c482410aa24f9a1a6c0070716018c1b181cd2a0615541a68bed0de64c849a7839925c60fa42c785891636214c3048cd52036169c9b085af0d5e2dfc23d43e997da0e64971834d269e001c2aa86f3039a1b2c3ed84291d9a0fa2214c6cb05520ca41a84423aaae27421f4d5052a3e0d8c96d846d0dce2c6a1ccc063069a4d3c00385070aaa4c841c5839908522fb441685a50aaa161c2118a2d07d110a65f683990b4a174436685b30fea001a1ccc063069a022c023934f000e141c5f682230de615fc1ba84290c864d84202860f08da28ac371919f09320cfca1c929b25be0b5c76694e5073228ec612848b183d0e661cc8beb17362fcc0de83fd062e1cca1ccc3f3073249ac85a923f1ef112663ae89d115d22c2c5798b170932525a3aeca751bc62a0c1259497126e24c424cc7670c6212ec1cc875d09312a0e4978adf15ca339c31884bb0732504c24c4a2b8852018c1a6808b00324d3c00385071456190c379857f2a1629d476682a9253617944fa92dd0c4a54d480d8d63095a12c46f182d12ae258f2515c42926c2190c3798bed28724a6c96f82d72a0a0d349a78ecc8853018c1a6808b00324d3c003850717da0e2c1bf85af01a24b3c9d985710b22143451682690852203c7668c0313160ff4aa844238de64b6c5f685a50ba21b342aa8422933b557447c450780c60d3428347f78b52148c2b9867a8feb15545f686f32a0a20b43fa44238b16161c21147f596da162c2c385a7a5b6108ea278a2a8843296c578956f1625038e24280e2883f)) (q (ReplayFast.packedGroup 6 0x7440e7814d26aa22d40d981d1039e05349aa819d043a15fc2c688b90992049225fc4e5099612fa272c873096a21d225fc4bf11cd0d4e25f9480866318ac31886332bb10c0e9c6845310550a7e3af93150ece0cd405d81bb10020a7c0c542298d72114c95b8818829b05341a98dd90056006c114887d0636048c42f8119060508a615f831d04521f2c0e7821d033a07440e68331256209f482e822520a10cc635c857f021d0c0e0ce81cd039e3f547e182251f6108a618e87cb0d720afc0e7821d0afe0c0c16c88690452095c3fe886b0ec22ed43f788730976512a181c19d039a073c417887a845306dc41c414d86a6226c0e881cf11961c0c41f88b5176a0c0c19888c3029a22b427284bb113621b40ce802b039a006c4258123035a046454a8fd504523ec2445c1d1039a222a41fc89b03a2073440988ad107e222e16c8b20907f226c465819d039a073c464882f8bd645bc87882252255204e12b87cb833a07440e681cf223e451c11290e48e1f020c6e947039136232c190886c86a70d4c44d888486a70d4c449888100d602a435c886303621c0a2dfd38b09e90d4e449889b06a616fc18e886c8b7f0c841a9c89b176a221444588630d7206c441f433183a207340e7830506061a6caa442b7891623aa15ac1d1039a0b5415b82b50d26063c1a942f185b62bc2176c0a918d10a76264887884871a54a0d419d833a0a74176958d1026090c1fb889d105d0bb60e8802b0036048caa842eb83a2073c8a582eb2235090e12181cd039e4afc469429d833a090c467888d113a23ac2cc84e903a207340e7958d299e08ec41588130d461a5434e80b9033206442df830b115e22dc199829d118a0d54a54830d10aa23b40da86bb0662095c89082f10e1d0a7619981d1039a073c12586c30376452c88d90db05da0a6e177829b053a1f2a44ec1cd039e4afa44cc15302cd225e42584811181204e0ce8243112e204c4154897833a090c20083f9119d219e999938710270fd441147c989964e1a121c0d10b5e090a0cec19d1132073c43381b10f92204c45586b9063e086c41f80a9113a2ed438188969027204c3e4881c907f073c10e821b0afe02a45d247c99142204c41f8867033a226436287c9115630dc2c688972c12054c0548c4b2bed1f2632587c898d315fcb0447c99156219c0ce832b0f922ed444e483f907e219a5fcc58d2c9a5822453d233214209f48d7481390ce2fe44098c37114e225a61bc1d1039e0c9c9aa48a7833a226418d81b1114e1b0c62583430ece1c2c9ad883f89922282409c19d113222ac433831f186e1d9c3af870b0ea61f2444e8bb5112e0cac95e8c69022a09fc40947c9833a22640aa84bf0f9220fa634c19d11320c7c0d8815302d602a40354c4b833a2264166883e987b0a4c7f14c37833a2264a4b883e9867132c70d497181525822454c3fb0ab313249c3419d8ab222ac44a88a7033a1b044504895865220760e78c8c833b067444b886702a615644558d15103a30dc0b388a08ab3219c41f81ad0ab222540ce8897186625c244dc1cf05ee593410d4559907e07440e68c391136156416b8483115115660e881cd056e0ad43498558986f067444b831510cd0bde0e78d15282e196c10e42a585ee0a92619c4cb11410676433819d17f3046441f481383a2204c852419d83a2073c1919355060606340cc819d186622ac5fc886706424052619c3370036174a5fcc86706420744015801b107e048c08c8bf91f3d2ed60b08bb498531894612c60505b9307e12d830a983316bcaf74beb81364ef2382c5a50e092f362a3852d0abd2f265e68bc9230e0ebc8ba4bcda30a46341db917294434ac48b745dd94423b442ee8ef8976b07440e7864706152ece0d984c907fa02bc9644bafac9a01aa5d3cafb174e24ca5cdc2db14452e5e366861e971f1a7433a4b898d3619d236ccd4f1f0249041e08f7480ef1b6403b415789660fbc0ab49838232260a5c1c6cb28692e067cb8fc104fa3f3a5bfc31926b11d5eab987568f171b2c3c54b6d8c7232c2572cd2d088e10c490a48db9866103246bc2db03e92136110821f064608423e4c31f29025084a4b463f8c7e136a1b3c59b0b850d861ff87c8824b166c12383fb0b8500b60578cea803b0074572884d11ae236a00ec42f005a0d8400e8367024a203a590c605056d2bce367932495e31b3c1a84aef8a962c82572c01d005a048c9a643dd8c720f7256fcbf910252b2615881ee952b04c419993af290129d6866827b23a5293e1dc9268945743348438273212d281e7948f8e91bf45348cd827d20ed235e2458481140e237c30188d6940f1204ac988d6939b0b5c1a849c787f6160c2e148918de61e0a43fd4012a1d20ee90890c5050248ba416c24b15cd2036406828f102520364068fad04f23e6a406c277052242323a2c6690cc61aba380c74509bd1a0e18c8a068af707041ab45078e022c3a1ebca5114c21ffc5274363836612dc9ab434d896613242608a948603132c0d993a283f315ec180821082ef3d2c3414135911e21fc1238884800f04d46748135069a001c0bb86c703f20f5c2c78589170e28041b1862705ba10a4283436386c6180c444922687af05dc09a800700c60d8c68a808b0b1e162400d922719a907e609a8177069a018c3c18d2119a905de09a834d02ee07e432183d70e97) (q (ReplayFast.packedGroup 6 0x1ac186819d004e047408b88b710ea2ed41918c37035e239c46288ef0c62091401984bf27ca15fc14f411780d6062c0e38117064622040e688d7117a122c4224117837a138c0ce80bb00d60c3419a8815117e22d42ce8bb5186e230c4658155096e1cfc35b8331022e1cca0e3c06b061a06741228558831701ac186819d10d622745da832310fa21b425f8245270d045eb3194690f6a12741b185670f8a17bc08b411d804e206441580bf103d045e2f487250736047408b8549038d02fe5da8829096e0554035830d064630dc41088370d8a4aeca34828b06c5009e14e806b061a067419a8729004e2064411882b0366054c11784e9017e20849c693870ece12c426584b7098a1e340c5883710522094a038c0d08d218ec1cb93a1104d009e394829d004e006c11482eb067e2254404806b061a15fc18186f10c721fbc3d7887d0c661adc263865e8f5f01ac186815316890c0e0de819d0176039405787b085d70ba4035832b17f20a72114c729053a01ac18681d1039a21d40d787af118a08a4477858d053e22bc41c82eb060520e60ce81af01761d9c37a89f0853f067405d806b061a0b041a087670dea25c40724229853a1ca446788750f5e23140a9819d0b3a13a4035830d045200cc35c875f053e534a3d7c89517ba23ba394c29d033a07440e68729048a1ec43d7888d118a235c44a88ed10aa23bc3ff8483115e30e447047b183a207344368863112a235c43e887b10721ffc2418869187221c23d7c729053a01ac18681cd02a61ebc44a95231126235c47a86bd02cd1ebe0ce8729048a0a745fc93c311951ca614e802700362064415822f0e5231a441b472985d21ebc035422f912a548c41b403380d60c340ce88c5119e1ae49df84530ece1d7c37a878d262a1ec4606822f006607340e888af187223844468aef11161ca447686eb04d7120c1354879898e4e1a14ec87911d601ac1868c89117223cc64688c7053a4e1a646c32900d522e6035830d09964e1c463832311713226035822b06520c8c47988b9aa4622e25eec0af035e067405d80e50de218e42688bdc98d31634404c0b72c110d960ce822306c911ee23d8d3d1011312e0579306983f131c2794bd9a14a09fc84040cf819e00ba3dfcf7f0f7d2f0e1fd95c68dc7104c37184d32b5112760aa81b3093911be2378e750c0e099a4e3c4c7138d1dde028810708b204a22b1c77715dd15862de80e100f21bb43eb84f78ac613dc2b04baf806a32a23fbc54d21fd1df63be8d9c803b00743fb4b1b803a2c6a5d5c01d28bd1e6e00e879a8f3f00743cf44a3803a128a1cfc01d073d143e00e850e8e7b007439e415f803a057a5d2c01d27712dce00e903e968700749134b21803a4f5a578c01d25452a5600e9418939b007467a49b5803a38624c8c01d27e923a600e94bc91c700749f045a9803a16a2469c01d2791233600e93528b5b00742d648c9803a4c8a31bc01d0c6d230600e92c2916300746a548ad803a4b12291c01d16e500be00e802e86fb007429142a58ec61d7c3a6875305490326969837d17860322053d23b014d22ae7818f2e9143048c7cc4851932241a228ccc390a231484288851d0a32214244ecc3710d51c960e881cd05261c9244dc12d06550e260b88388912f07440e68cfa901b0c344064885863e233214bc63b052d21ce04c962489cb148427242ef8a420bba42fc159183d20fe36789cc905f06ec82d481d8bfe3352409c6c517b1020e0418cd29003020c6f347cb810638f23adc0831b411d560418d1c8e07020c648468f81063912344c0831c9118ae00e8223033a4d7a2fec3190eb5043e35c810e8a3f06cc9ab44e7862a1a221c1c1b707051396304960e866706b498942f987fa559a001c53300050bde19985fc85df182428f42b5899a2eaa14dd3732a4108ae0ce822b048a0924463422bacba06720b8c0c7259905363018cd4824b00ac00d812280d7226c03581d1039e05349aa812510da0c5445a412580d607440e7814d26aa0494187886a824b0c6c035c1cf029a0494035822b10d2226c64688ad033a05c4458422b80d607440e7814d26aa204c435822b113622d2115c1d1039e05349aa819d056a22e40b8c247115101ae092806b03a2073c0a69355033a0cd40e688b710ea22bc0a987cb175e087417b82b50afe231447593b103621b0c2cd82470106435c115829a824b01ac0e881cf029a4d540ce8171024a231445b8875056a23ac2cd82470d862fa43b4875503a2073461c88e109ce073c0a69355116e067419a89b5096212f4473863b0f7e23b42fb868f05de1f2a175c3410d7e0afc59088ec824b05c40e881cd187205340928b430afe163444b888b02e207440e68c3905d60be40ce82232b32091c23f88e285f3222c0e881cd187222a4a8f42eb837e067443c859b048e0baa092c17102490bae1fd895c824b06741118885056a04d409242b5903a05320b8c1d1039a30e415a888880d70534035932b175d049643188a9111d01ae092814d033a073c03588c510ea0c4410e91170b1a091c475406b824a05340e7806b043a02a42c682eb10da231c0a981b3099213cc3db8639062a05c2175c0a9033a0be41888879048e0fec17542f9829a067428881cf0036445c123887905f21324474912909a644ac46e936f088e449a092c1d1039e05349aa886b116e) (ReplayFast.packedGroup 6 0x4f8c213837081231aa434b80910ba20224213c4ef13fa5124241897c812310b404881a70d520904354869709da1744a8e8d76880f1a5c352861f09da2eda1b8ce4b0526347a048c37101221ab40d384d686e30dc469c8ddd051a068c6d88cf1000a4b84653437186e2068c6c88d090526330408280050c52320a1b8c1a3051e0a446808cad020a00143148c7686bf0e942cf8405084e125a048c0911b9a0d7c6d9828f1a090d7e1af84eb074a136c2cf435f812237343108529080e13ac27681a31b1e38846df85d706be0e942cf84ef0c9619bc6e483711b6e10ec68281c5052600146408843262e17cc6dd8e430fd50dc604883711b9a13641498d0489b30e942cf9371197d0dc60488dcd0346363c1d2859f09b219bc682853d05260dc465f8105025513660488dcd074a167c2758d05052632fc26c865f08b614f20d1c1a304f209d469c45039216241c23f890e8347095428181a28b3b0054a2c45038a0609f42ce865f874a167c2758de08b3b362c34b86a50c3e188435484ed1d02172c2dc951e8a071a5c352861f0c421aa42768cfd1a3e17442de951e83471674684419591fa0b04480409183460e942cf80911a72065428184271a46197c15f869709da1a9431184670c321bc46208149146902460d1865f074a167c0ca82bf0d2e1a9414480910c461a7c217845b1c0214e4022836b0eea1bb46248c6b0de3012470b469f89da11ea32fc65f0d3e36c20d1c1a31a720a2c65641a3850e0a246784195857e1a9434b8623057e1a940d181d505760652095c45b0255065615f8697032a27fa34fc2891a01197e139826f1a71180623385d90df2538a2ffc049024516762ce8ddd04ea36c225ac4b514b1176623392e88b3b09f41478d90892f13ac27684971c42138c66d45778bae17646918e511a0115260028c968a5f194c60344e99b4e119c6cd44e39cba0a4c6914497885a33c4656827d197910b664f8db104f634e21d2c3a509d20ec41db8de9085a0e9427483bf0762188424b83591926381c1c5862118a635dc10b8ccf1ac1125e1d284e90762188434b86a51c96187c30a84971c7239dc728884104fe368a24bc4ed09d6125c608442d89c60e9627584ef1c2610b41d244e989d237941e18e2289d313a40d38697032a14bc289850b0a3614742718e230796323c2a484f104320d546b8801d140202245a9454989d2388c27684ef07264d840fb84508a5f13a4258869f0d2e138c711853b079616446228c8e8a334c043eb44e98d521a5c2e841c780b2071a271c4e307920ef471144e39c660ec4723442d8a2613ac277842d262e0e9c271801f1cd64c8427483d51916329c64b852f00221882274c4b11946001408a845e89c7138c6fd83d5190d138e1e783d1194512fe30085ff0d462bc4a65448f898e0cba237d641174911a625984f288a73bf4149962c87d33c641498f2c872f005c9764365837204642659486821f0b3c2f58583021d0d8e35c84d106a702bc1c14331898e4aea181c30313be122c5a64303890a121c4f440e38f86038c57e848713a50b7e1f4822997da39d20e3c467028a03f424787a30dae1e64423411788b23892019c46f027611c2013c7710ede1f7c36d87808047166c4e3401b838e0cc401381170b4601ac011801b0b9e022c11483030066206c06e821905bd08a6011801b0662022c0e8802b06a6048caa880e11035071e0e38331022e07440e686930da20d947928228838f009c0e3811686a70744015801b02463632198c117004e071c1a98027022e376419882e086a707440e6851886631b440c542b787fa21e214ec6b50b0630fa115c15506a5045e11581171066205c245882a845707340e8811704560a7428c88b2853b0adc08b81d1039a0cc414e836318720b821b1c1170a210a7614e82cf05a2212a15bc117033a092447882b710b108ae115833180d65934194868c86070744176d14b05d7464c13e907484570a6408b822b13de0b8414e42df83a20a7e78e8f3504fa3d12114c2df13ee0a7208bc11704560744015801b045241f4834827f114108a61148123186108a613e829302463f42019c1d10065045e03583290452045a14ec1d1045f4594835827d228908a616d8dd8838f168c765418b8b46174208bc81b033a223c4498cbb10c502fe0de80e480673a9ca3a8eb8804f00cc01383f307fa233a019c823004e0fbc415402780d60c340ce80270b3600cc08b82490176062c05f857727760f54433418b837a02ec12486c10f1e1e1437b87b50fc2039427a83d527dd02fe08b8027017e071c9c28033033a1b040c587e727de0ef41e08cea805b132401641c7838e01aa0c5c19d00d6062c0e3c8d5065222fa0c5c1bd0176092437a80e50d821ef427a83bf2709045e05f806b106e045c1948820824b104c2384117904600cc0ce80270b3601ac186824710ce4e340df895d0ece1e341de9406817f00cc08b8819017e548c40f4117804e00cc0ce82490b3606f44e340338066009c2d9964d0d1900ce0358329006621bc0ce81170176009c12480330b3601ac186886d0d8615dc9dd84530ece1e341e09384822f2064019c82b00d6045c194819d004e09240e88033024a047408c884a8067067405d82490b3601ac1868032822f009c08b88ee823b3f947e8827d1f31045e65d819c806715dc17693ba804f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4802584c8bd18c129e653c831b062a2e4253cca85061e29e257ec4cd09a2301a57bcacb16262c443ff8ad6959350c41844a7185b60caa51acaaf14e21ffc53c46fb936e29149e08a26841b083437d8306918754040fb48ad915a11ca45ec8c3159222f2461ca35011207dc4618392959325b4077808914692afe2c68a8b8d9229f6a1285ca94b300ac6554a3d94fe372a51acce905c5275e26384c9151521ae4eb925110d51c9e11287268c6b18d41ac4617822a185a518d63b04c519de3648676944b2d0c66a4a1985fe09924ffcce508c5167e2cf909e873f0e041cf49f38c760d621a2ce59068911e619d8478873702b41cd49f198722fb46854229845230e24ebd24324a23dba4e5c6e72c65271e3048684936712cc2648a58913b131c44e48ef8676230401781a9021a0af23cbc79711de3c8a4cccc250c3d224e4498ae692fb2c1c4ea8481162525c61e583b107863daa250c46308c2128426d44c18992130452a48f5961212f452d48f384be23a244ec4d114b5106620c92a106f9209609d889c8c170df4305882491e32bd4a5b8b0c91df1e5c5d448e591ca482c1e38f5c91db16942a748eb9e6e45741e3915691cf41bc8bd827d229123861d98f7c91af443451e90f891ab43d41dc9102919f05147d248cb97ca26ca464c9c5059e274a463c9d505a22c62462c4c9065d230e8419500917f41b48b782931fa922f6a0b82e091731ffc4f948b789da0f1c1d78f3c8087010c7cc48b5992a0ae2394c53314f90b2639482c9051240f2459c1b5124122be1618b8490d321a41688b2290d321a44f448a1976e038c44ec41708e1225673e8cab17cd224e4e2848115c5222e4f28b5116c1220656b8633162521f635e86b3185521ee08d811f135521d6222904490e30c0c5a4886f93ca12245b041a18d4e068423a46418c820c2a436cb430c3d21ae1d78f7a90d30b144eb48678c8e53fa431cb43172d050e00f814290b30464ac0485586062d2220fd55f083e28a2423c37102461674423484b9552364a423c02501a5211603281ea90871dc40fb48418736101a40cc667103120e630483588e8b007c3a248378b7a038449d4833800e0e32415c39b03dd20a60d981af1271209e2b7864106f91d1600a87448c6b18d4305837c904b0e142ab48238902282a410c1b91201207e9c78695286919169db830b0c8a0df240dc50f2b7d20663368358902f58bc81948159e1a3c641dc8f1090132ad42618aac888b1124225844524a51826306860906f9140e6d485028fef0fec1fe89808fd7554c5144143804a050a3f0cf5f0c2a3d8a3e1c0df01c213823d8c6650cd60d623d7c7af0c36186491b47afa3d218548f247a7a5a62ef23bdc77b1ec9028e0518d628f1f1854a2e477fa966532a3bdc0df01b63b822a9c55315911dc6a8083908ce71b1c339474580422dca399c6c507051ca61648fa48e4b47a41498ff289df301430a84ef0edd1bee130837c8b3f167c917437596860dd237cc6cb0eb9009e30a8447004e3012078c1c101e11bde15495008dbb0a2c85246af873607c2356c08903f51aa6082802e8c2f185c42846a580ba422234fc69f0236047c47b469f920a046448f4697850e0a2c83e465f850e41d232cc15f0955195e0c981a501e1129e28784a68c4746348c283bd23210b26143828b21890b1e16382c91449188632c86572519185e1498c308be752fc42745db915a11c22e9c245157d167e149900a87d30fa47ca43a5874a099a2bcc27d22a115de94d939b1c411526146828f1fc913e63f684ef8db613da276cf3b22e60ed48b844eba61626648c483af22f113a609c811289c72b7c5ec8f9e80d314ec00e406580d201940d444d98222179468844d78a524b2a252c473027604a224ec04906e1125e31e83250ce912461d483a70af212aa23cc60f02823fec5dd802f11d205740d44005800a1fda23bc005249905a60028168885b00143a24427800a185a20cc00508ed10360028d6a88170014af44407800a3fa21d6c005255d0e96002940482170014085439b800a4cfa1bac00511910dc600285d286bf00149684359800a1aba0d4c0050351068e0a986330831048609081a315f2069e2408af68347121c5ba41219392272c23c89ce81ef2d0c3114091863e4aea039c61529250046294801080271c6436d8c4e800b0244002869709da1a94310861f06b24f745db400586be068c0028da7092e138c9708548800b024407b800500260e942cf869709da1a94310861f09f211ec6358c4d0526116c61d401386ea0da41c8400581ee1b5c3b68013024e00142178cdc80271dec3d386dd0efe1bb437d846701ee07141ad8091074a13b427781a719e231ac07e8435028a00d40908059002610342058a31143201cc248839b0bb60fdc35e849c834f0a4c420400583460e942cf8115024e116c6ca92e1000a321a07bc35f074a167c69c85771a46119c21981a71a1e03dc3bd86dd081a03f40558cac81ef0244620835f01ee348a0d3c09118820d7c6918d39180a1db436b80f789f21882048c1a7012221041af81a3074a167c02481270246385c217845b01ee36c46808da71b2a175c29b8c72834f0d7c0d183a50b3e13b427584ef034e012409381231c2e167422d80251b2a13a41d68d9f075e368a0d3c84101231a5c352861f0d52069c2038091094a) (ReplayFast.packedGroup 6 0x2862238c93105be0eec1c5804b01160184352805f003614ec23886130c061fec9b7918f1e7e45fc83a918521b60efc5e6918d0f9a115436b85d9231511c629d801b176e4dbc73a84710e7a0b8c22a885d11e22c42635d07518d33f741499192823b185c08e45c7879a0ecc7bd44198b8e1062418d23b10620faa498cc6918d624c47a14c6b879a0ecc79e4c699e7e46141e0919092630ed48c447fb93fa1fec4c0893112dd2a6e28183ff2a3d144e2898941274924c61f78a9a8e8b012c045874512623032630cf3f230a0efc8c64c5d8d0e4f92629c4df2936136a626c1690b2106860d0863490730cec41c4c499092087ca4487a6988b1bf461849319262552a620c81d163527fe2c78a2491232244a4449f9a06e27e49434179877627fc0bc4c3f8d760d820f4c20903d1304e8ef83b323cd2fdea4492d297332fdc045447d88fa2e64520447d88fa304a2bcd07b0af2468261dc27d229d30de8c9827d2295180e301807b294e56c41cb4c319a6a0e844274c2591d203c25b9caed048e2b1a09acbdd02692a4e1cb8a7d16e621224d8ca97152612044d84601a1b645fc8a586012315217642e91610c2a459255bc249156d3046547892307ee2aaa3a3ca5f16222c643a38ada981b356c58a4bf9939a0faa393d1dd23ca478487691250b7a1c9a5f3d29f132108fea6c806129ae031411f41e983d20df25f2c573043505ee28d817a94fb00649a146cd8d9a29f25d5c52d1995286616b964880d32f7403440a78182029a3cdd4cf1755142e285879a91c72f7447145ad97ba16b22f1c5e314312f8e2b88cc290fb1aec43e44978d96125a5eed58d0035127e24f84550a160eac012850d08552f6604380810112006c017439b83aa0e6a516c571145910a62148e748cc31acc3304a9583a22a525eacfd320d62bf6149916485bf007416f8a9f808e0e5c05b4a1b8b16007400d8af1119a155a16fcce905bd10865568a9f090626da16fc5cd0b0e162c2108afd05c64f8c2d285a105be2eda1f9c3f307fa524c50d848317c52bf6173842082f3137c5ea817911e7526457e8a96884300741cb84210096022c02f8c61192a007400d897a916f23cc8ae4421803a17342c3839708420ea4276c38d000e0eee45b84ed230a0eec79f442198c210841c64bd58f4a3f7c1499076972f0a34147900290eb21d41e28d9890eb48141d7920e841b00bc0acc159041916ce2208874888b111468942bb857616ca5a2cfd720de09ec8a4452fa2ea45ec8bc917309e214ba43ac44710e92b868bd906f05263f5a501ca0315c12c8616494c6940724cc1228abc90b306b442c468582a6520200ecce900391396272831d0d0925b61478279210d23b657382cd139d09865f6839280fb0ae4ad088c0803b23b405980b5003a01f4130896d00d6505c4608a0292db25b4476c8ed01dd12b625784ad08aa137a476c01d00fa23b41304ac9805e23a405348edab62325415c82bd11da4f8c173497190d649a47c183bb248521ae4b8886a94070b9c45a4705843e04341084425884a3d0c9c08f3e884b10948b983d3232110961e683c722f10bee501915c85772d141e183c923e9043610f82fb044100762e68ce904c20cec00e80b303a202d4460858b0b0e182403e8219282e0b9c15d810d042e4e245f68ac90dde2eda086c1d101d603a4030810d0351007621286250039187673a8bb6803b1874212858b04c207442c3860900fa56c407782bb0e0a018410d8085152a2c844c880c503d2097c00e4b21a74a084428a961a8c3b08549c4842504c201f430e42d395ce2c4416989ce950b42542d391ec8c3b18745db48f3a2b60ed479b442584c210942c581d10b0e18245cb468586422a12272caaf06362f52212c26105560aa42c581d10b0e182403e86850da24c0c0788ba5010a23ca03ec26109ca4eac9e7806b1642317403e85cd2c8202d405988c10b0e53e430482bd03ca078c578850f11a610942f3407d80d601f42e64b2184c24eac05a80b3279e01ac46084e501121734b208c950b0e01f415e81e515e20e4c44a936080fb162c2c38609016602d416a82d9255207dc07580e900fa23ba272c2610b9a161c2c593ab016a02cc10c84e500d62bc430481e516412ea6ad08b20821b04344694b45a41e47b41e7920a9407458c1e29156841f083c1be48bd91ca2d141e58f5284c3098445e86ac9173290c50188b914892dd6105830a8eff16343bf4261acfa0982106c06b041a0c224bdcbb701c6529c23983872a0d16ce90b91f1078a482a182c10d035109862e6897b0b660984182821715912c2655488f495934bdc564497b92da0982182c5cd0432085c97b806b060a0c24086807f11a509860778261117a25ec58489f68feb00940ae8e2c84c317342d987f50436082c03592f724760c1c64a858b26ee535c45e807f010a00bc1308af1119a155c1c58b748feb2c242d992f7042a48ec18592eb2b6232543fa4b858a8a349a2d9c8bd12f6035458485b3065627dc51e908f23ca3b4c296953123ba1bcc65990ec8b672e1458488bd12f616cc06a85cd0432085c9c494d7147a27dc89290ed22aa1c9c00391dc970b03bc45e897b161227dc45e897b06562c245c24b9184ca41fa5c2d5b1192a25ec51e8bb722aa001c23a4b75871a001c4754b51a2ae0f1c79b4b4591ca47c2591cf5d076a)) (q (ReplayFast.packedGroup 6 0x9de050805f060a03a4075807f01fa0b8c6b3849d04ed03f6419830500be0cec03f80eb01d2127432b8d150166011c07e88d302164b6c16f846308f5195e17380a104ef3f4c17d806b22aa234c084827722890bee10c82fa8b93269461583f717e509e613c8f98860b2a7c02f410982120c122a7c35f025113b627689ce85831f6c4e082c1138914c6561906689db11f44d444959ffe426413d91a888fb270ca9189d488e3205440b83c107a6405a22ec47d171510c610f86e70441106e745851b181d103e11f941e87533f64238918285bf0cec4608cc909b505e6230862529ba042c01780fd83a20472078c0a11acd02162768bd480f741b42d3916680bf01ec02f8531010a03f403d932d00be195a042c2df00f60214078805f01fa27ccad8838b08ba0ea41b9948914021a8c34a854f1d361c142648221057a0c3416e862701424acc95d8ae881fb01ec02f808505be03c41cb804b043e15f4045806101fa1bf432b40f180be11748c880850716463c8bf8f3f009601ec1ea918d232600448c58455093e4dba02fc08500960e2c22e807b05be15c4153853b26de03c402f8be30f0e01fc09a8179004a02942ff821b0cd621b417380a1298d05e63748d63005e134c20d883080bf021403d804b0a764dbc1c5805e81e30b7c042807b054e012c29d936f0716117483a805f01e200942ff8c6881e356c491d853b0dd2358c269812525f60dcc4e694250a21017e1cb808b0dd2358c02f805d024a0faca128bb6810b20cc2128179010a03c4060868d109905e622e907502f245741c68063050e022c0248fdc82f3109422e907500f60e5c042936d22e63f742248cdd0ede1b6c2b883a9231e0e341bf81790c260b5c5e686f321b505e6516847a81fb0e5c44983a8810b20cc207845d22ba03f403d845d05ce0b7430295b1112e10c483a8085071a05e470b8c36886310946b180250bfe2862207c80b014103f653e839708ba45cc79f807b084a28bc3748571231a125483a8e8b23161a5c21885c919ba3f743b680fd0f32103c3d2445d80f60b7c22e8a2103121fec16f845d14420e2c45b8189159252241b98a010d461a541fd862729fa274245bca2108ba0b7c45b8aa115261a342284a9387162a4c2284aa19e6e41ac1e583cd22be458c73d8afd1fa52a4e1b994b301411fee996840917061fec153821e944320cc45b845d00f610942b88cc301e22d4431280a090a7214c4e849f38afa087a464d06b1fa609ec8a2484d9ac601ea32fc3fd1805195e10f857d1099160636589f288bb117419b82df116e48ecad881c11a9a114222ec65f00f60b7c16e8605116e11741c588c90b02031c32b48c999aa0a9a22ec83308ba0b7432f80250bfe2a4a22ec83305ba197c45b95b1112e021403f802f159201ec16f84250dd21174093838d02f310941c08c4102f11176212833b2b6248ec6a681ab2cda181420d88c908ba1a9408a84b109a60af424c838d17da0f849da829b065607f455083fb1b8a2882564c2df08a12a4e3028a1999aa05e2464cce308c522de16f81889127001ca4488488d2f01ec16f8697084a001c6244697872e28b40248b988cbf01ec17383370d2e0b8c03d82df072e197c9b688b7112659b423d48b7871639d454d489385be01ec1cb8a2d084a2a6c0038e748ff70c8c4274697ab6248ec0e08d4d01e2030432f468d818e03c232fd2d31ac6087a32bd42507d516062c0807a8c8711d42f345139eda0efc91c418983120ff41fd893a89db1a5c7cc82891fc911c6149907084f30a4483e420f84f20a3c84241f998a22f32053c65f1fb9028646482cd05a22baa03dc471014e345410784710cae13b428982df071656c403d80a7265a373c10f80f101821b3c0e083550646028423b81f90096582461295f5116d029e28980a708e256c410784ed071601ecafa865705be1a34363821f04420c347e587fb0c863a6c50084510992224c4bed2bb10170afc312468d814e0b7c23884ed0a26087c11086e72b62083c1c5880a8a2711c410784ed0716012c16f85131a2a1b3c0e083552bea56c403d83231b9e14ec32b85910d1a0acc2b78c2508ee22de66f897d08a22274450d0bf238e09f4943451389da14ec053820f05be04d4289882b8d8e1624436451385be11c410784ed0716029c28995b10c86202e03d95f514021144449897d25e62e1a053c0a712611fee0308d970e8b0eb441546e7840a0caa053c4712b62083c276838b00f6012c16f80a71a2a14ecafa85910d1a15bc6128cdf0e89029e10780a718523352053c51309da012c1c5820f08e20b7c346807f0a7616442b98ac9014e15bcad895f50dcd1d164be8451113a4632373c62505ba181415e885f10161144635451389da14ec23882df0a26164228eca952c36066a23ac1070bfd083e3a2804b08ea001c23895b105be01fc10780f1018214744509609005d1476ad8853b0f0e14744508c24841f56c409a80e3176e0db495088250dce00bc1078ac88f0f34542c84745906611d623883bb071656c45db8e7508ea0b8c34988b7286a27da352c1050f0d11e623c81d1187111c63fd804b01161a942388a7d0bfe012c3a28a7d05be509454983371b9e1b3c1d288f188a255423a2c2df176e012c045805f000e11d435187448ff720cc23843e787ce0f94a448191033e0282301c6cf0c0a) (q (ReplayFast.packedGroup 6 0x23bea12862b0cf523062d3907490eb21d409488c1020a0af2472c1c306e10c5e1908316914b229453f8a16862f0c5c52848c98de622f666c9360881f103c4bf83f1130122de4d083ff1855033e06580ce914f109c631820e8ceb225c33a858107020f941f580cb0dd1225e34a8b8e9123224452d4893936623d2448c939161e2b0461f8b1091131a4c5c443f587ea247234dc39b163511ce34d8472841f083c8d648179872205c96d4875802e3552436ccef21ed21ae2f38b1a8307151c0c1484d815e05b233ac06b0b1e18dc33a484b91820af215ac34d056920ce96d847a897312e42668aa490632efc18d8a96902f27d46fe929a8d4f1a9c453481588c24bac09a420f841e57f2353c96d219a09d48e943f9982224841fc8a8c8d371a6c35186a70c69109e2cf8427218a0a447d2450f967a0b444ed44af8a1e12ba3ccc0570a8e1e6221dd1ed08764822406c6190c363e4a145ccc5253909c6138828b04e63f9a138d01504e246c23bdc77b01be0384744480b9e7245a406e8ebc8ff748447b183c723ed0d1635c83448efb0294622437b8efa0dea014d6610052246a3eec7fb0fba28423fdc2d1059a2f4a3eec2cf14851f6e0d7890a8f8f06f40d988f6896b132c25a4799a672157230ec025020225ea236c46108da18723b9c1c30edf102c05b47438e8623e22e9c5d315c51db64ce893c8e8b16945f34743938a09144df472790ce136a392c41508c11c26af38cd112711c061ea8f588dfb1f740e9469790ea47d45e791ec8d1b480c30a92068caf0f048ff46238b4e476a2d9c5b3234914c6955852f0a6245ba058c7c7016245722b2c5470ac91876230846308d61c020b1cb232415007e00f816300c9056e0ad83928c0706dc4bc45c9851e47822d9d21104fa42522bcc9cd02e1158e13990688aa71c948474531851241b2297d2ab22a90e86a5f92eb0741144e45e88e523d914464e683e48a0b2c44200893c89c72a5c5df8311173912765c0853104f60a4c8914495a97e0caa222c5b3088911e62338562884f0a3c816440f87fe25ba1f9c987120a120c4c643d187e6140a045c86b12e2022c289417d87e205f2182c5c9060a26841fc8bee860b0fd4200898485f709f48db42ef9f2a3d3c79642b5856a2a5a16fc3f117bd09de1e690ca84db492413e91b2847f261c4c48481120905e62c489fe826b203427140fd97f628a42418c0881e316a421640e98b5e58ca053c6d302d1022e1e88bac80ff283423f8a1480bf017c078808b060a03ac05383370d9e180c1aa823f00fe001c191801d284a0dcc23b88f080ff0c1407880a700be03ac3678355066e022c301807f07160c8c00e942506e611dc136407f860a03c4053805f01d61b3c1aa807f066e08fc045860301d2011c1c68d1504320c8c07e84df284a287c63584770a5e0f142bc40fda84a187c0bc8daf1a41029e078830500be03a4075807f003a022c02380a7026a02cc07e812185ba189207ec60511dd029e078830500be0074090838b01fa52cca70837308a2457411f80a681fb03c4182805f01d203ac03f808b008e0b7430280fd01662224477426d88a20bb211fc0e901d61272090c1210c4a03c2090c05f060a03a407582dd0676127407882dd0c0a0c1402f80e901d601fc0458047016623bc0e88c39024201ac66a8709176a0caa07ecc3908f22eec0e89457005d022e078805f008e018404580eb01fa1b3c1ab826d06a903f602f804700c2022c07580e929b2073446980f1003a09dca598773084e1d14a6b823f0de61b1ca448205042e084c969838d0e86337c07e82c12566553c42591e281fb03f4311427785ba01842a9805f008e022c0e688d301e2536407580e90216375c1af80b3055e3324282812119aa117c7e58cde82b7056c5f640fd803a2a4c8af83b122b503c602f804701fa0e2c182801d01d603a4078833705be09dc1a7930917061a4c34a83eb016608641918ba9093a2bdc22884231afe11f408c94bb1fb909de17180fd01e20cdc02f830501d203ac03f838b008e39d424e85111a2a02cc73a833711a6042c13b42df81e20cdc02f830501d203ac03f8047039a02cc469810905be0d3c98482130d2601f411f42df81fa0c14078805f008e0e2c0e680b3066e03ac074807f11a6042c2ed8d1505c60cdc085835f039a09de16f845f08f509b6109823e81e3017c18280e901d601fc00e80fd071603c409a827711a60b9c17789f704da00743558dbd07d61142136c05f01d603a417789f7003a02cc09a838b008e0d7c085810904da4acc2ed950c84db085c10c826c85df0cec084947284ef0c1400e80f100be03f41c582e70c3a27dca6b823f1122081410b821325a64accaa78c1323c103c602f830501d203ac03f801d01fa0e2c17380f104ee18744fb916122ba456486a82fb05de458a17dc21900d6234c1af810911910bbe2db8c5f2a1a1f342328e3684ef0b9c078805f060a03a4075807f039a234c1af810904ee27dc464427780be0c1407580e9039a01fc4698109016603f41c580471cea0bbc03e86a30c1a4e949c781e906da11ea07ec05f01fa0b8c182801d01d603a413b833708120bec10c849d1b86108a17dc05f05c610245c1833701d203ac00e8323093a0beca8c8af707f6029a13bc83304ed09b6003801d01aa103c3938e9b04da125418d85bd15d1) (ReplayFast.packedGroup 6 0x54722a6c33b11120af40c7819f06e1144617092a903ca12964448978886f18048c9918d086e462a251c1070bb511b644b82b287e7006c0bd94ef0a22103a1ddcd110a2a34aa1bac10107e50ce62d3896885ff08542d8832a85fb0ab417f835884db22dc1fd83fd1349018e031838c848745dc2d39078847f1df410d420d91e6137c69940e984da42a2052c33904c5018e1ca808900c5022e0af84ae80c70e5402f808703e6006c11f856d0d460294a1280630c5e0dfc0748207004a2eec45684170116085c10c824305c1081e0438bd901fb081c40440e986ea3062045c4df0115018e11f856d284a0e5402f854d00c603a4007820d077603f4b3784a281fb029411f839500be509403180e901fa0b5431a423f872a022411f42418aa2177a11fc39500be090416c82db03e602940bd846d094a08fc23092eb023a55446c2908b081d08fe17e92eb04ce203c6eb871318d611741ff823e894b1e0c11e8205081e0854452859e88db02940bd849904820e5402f808705b207cc95c81272cde11b4217805f05b20b6c03782bf094a239c14f83c71181129608a8a1312320bd45a98131102606e40a586ff0f7212044a4908b081e18b2236c79b1bbe2612120c39500be029412084a505aa18dc35288f5023a11b440b46a58c6e129412086a4902f1dec28182492a3d1a96217839500be0b54052817b0d4a27042d388c120f2542483e46a5872a017c16a817b25721264352840f06fe2a6a352c39500be0b5419b808700c6083c10a83230692212c1b885ff111600941bf80d28c6f0e5402f84a505aa029431ac12702f611ec1bf840f084e55441918264894b09041ca80fd094a2cdc251cc6b085e006c0318ae1023a169c1e383af0d4a3c742519072894b090407e839500be021c59b966f014a1264170833b12da0eec22b92db1a0e0f8c47240fd85c20e5402f808703e612944ac871318d618d410b8219102e03f231ac71312e231ac1e38ae0894b0b8400d88750c1e11ea120c39500be021c0f980a5047a1e6c10a84a50d4a27d412082e10eba1a4c31a8ce108c118d611e82070036018c3cf88ad0c690906120819f177652e44c244a5872a017c0f9823d042a081410380870f06029431b875d05aa1a4c252817b081e131426f826513f1129600d80630f3e129431a4637872a017c0f980870f360b845dd863589322612306d0c50b4e49221f9c2e11c2e585a0cdc5890b1e19944d3409d810e022400d819b0b1e0fac04e8cc5019d0296052838c813b07cc10d809d0c7a082c5ec81590aae183417041cb8036331425140a5872a0294044801b02f102961ca8089014903f61f983ff01f90226044805e814b18d405282190cde25b2052c0a5072a18d402f858f0b12006c5ed854d072a018c0f980870396085c4c0862f0a06547c1ff966f18d5072e2a6821b039608341dd41cb8d4603a41038a591cf9029600d86350336029419b81a51aea103c9668995043618dc173419b8b12163c19486650cd6269a052c39500be0e542c785890c6a198c00d8063010e029431b819b03962f22331c1f300bd18d61ca800703e616242c780870112006c31a8215065219943358895134d18d61ca8007010e07cc2c4858f0c6a085c33188958a9a26040074663872a001c0448637081e59bc2134637872a02240438daf016d18d61ca80070112006c04381f300c616242c7821b0c6a53ac05246358d46003c5ed8207112a03a2052c21b003616242c780a525a6022c0cdc6630cd218d400295c2814b086c1c087830c6e029496680cb019e05640cd47b185ce0b840fb82b103ba003c3d849c195c24ae4473499f958e2c5c124893e85eb0bd45e84981847a202414d86a314b125a680c8293249125664c08a1e82fb05f463342438476090c11e4937897a308a25ac8f9127e24e448989372aaa046425a86b706425692445c29b2a3e09243bd484b92b2202e4b4899e8ef7222cb2889c113d11bee3bd880a898b137c093949911e6131424486fa8b63209c0cb825d06150f9e12e884a87c3213c1f3406780ce034a106c3e10b610296035884f014a08324fad64f08c5269e41c82e0813b1e0c10d819b0e2a0272440d16923260a3c83a47159836213a04ec09d07d90f5e1eb8a5e84731c5423b8239146121f64fa82e28ea3296c5888b1311022b5c08c81ad10fa22743a84407866e0b5420381f692d324944d3952312d125664f9848b12b127fe48994ab12792026315823a899f08d44c844c5901213142678c2c91870b5446149f5a4422eda4b2cab7159925664d089590ffe25924f9c8fd121e23fc3ff891093c346347c180db1de1270623f848b13c126760168ac4930b4bf41204981942612245eb407ba2ce45bc223807a86eb4b4c96041cf839e078411a837492ff085c07748bd917a54024bdc1f705b2540225cc2a90e290d3683b828f0b4e45ea15ac34d09720ad23fbc4490b4d0c3e1878a50881f1fdc2074979963618dc2f349719e3a169c79d484b99fe212a4b7c1dd03ed25b64b69383231925b65178f3b07863cfa0f6c1f105b207b2435c21b0cca16242c782e705c207dc30481e5055221aa43bc47f129121c60ea80ac85fb0bf408e424790ee5414123887085fb331c3894197832e0bf415e491d8562313247ad2eb08c123c67e5830a8e9f08f42d6823b0d461a7431581050e9d)))) (q (q (ReplayFast.packedGroup 6 0x56600d857302f218947e58063011614ec16d883f02f612640ac85528ae7162c2c388628aaf162c2c38b431b8d154e0c4820e8a631ebc1f2802907fa139221ac38117f1071e21a81c6839753dc0e5420d89920832297c01d0f0d14761e485c6864b0c94692450b97ba142a0e8c1d10d510fd600d801d11b90d9600d801d111d0c16190836482fb05f41fa93c10609125e58684b7162111e620a860a88e709c4a16907e887f09c470b907e87f350e460643f598220fe42008c1107ea0fe221dc0e101be3a3221cc8692a320924a8d442d83e60e52215c43f21c506e60dc87c687d716a433d4291950a10ec90842858492257a138c29104e20a1436e8f9e850b0a141418fac8523154c5cb909d05223e721d6c0a12ab227ba1a7c7dd07fa2dc218bc43910760a14144909e8573231c168828185f2297a134caad097a3082120c24102f609a4031853b054e1644159856f0ae6086c02780b7012e02549668309081e229a134c269048205ec24c82810afe062429882b911223034245885285730d4434a834f032250e4034867b09da07f43a382d1075a0c5c56e831514c109061408241144509a6134824100c614ec2c8828102f6126416a856f02b2066409a426987d60a0498c83510d260d3c0c7826902f612640fd821b010e02040fa81f10a3a0ae2134c3eb05024c640bd849906a21a44349834f031e063466294f7042e0c2413482b903e207d21f5c281263205eca1c87f317210f9621589548503022c1f2828101420624a6343e58502022c1f583e50a764dc4236808b085910e641d85c9212910b6028907f020a18ac5f393b328f910ae30c861b25150f96140808b07ca0fae424853087cb0f94140808b0a5e406cb378de30436122c1028a7907590f9614080a086fb18241be89cd03ca0e042ab42b58c46423a140c08b050255641f282b52cda547429843e5811641fc37881fa875b423c8f491db0bda169a1d5c4c909662a9a1c3c82706110a060458281166e14c2140c1c301160cf483f8281056a4dcc068820504bd0ad62078b20850359bca06947c84e30a1c14082892029099e13891a282b3099c0ac8264855b59c45eb4241856a103c12082e32cda2a6a12fc10904c508a62148e750dee08a2120c08b0d96066419b82d50f16063c0c882b5081e0ab409a8387026a1a0412f800f085a09041f54387866e50e42d78476856b066421342ad91121b2c19b8675081d0666045819906960cdc031853b065216440b48e7b022e1e4c0bd832301e212643c880510036048c15682d50562142c43e42ad8c2220941bf840f11422aa46138a35041b134449b419980c601440cc8cc502450666031853b00a2385c0918025020216c4031808b1cf6045c19b801b0a76162444488970d96160424b8979075611cc1aa8515032211e40cc867b102d06661aa81910422238c3ae81e905c504461c085ab07c903c6132833b055a05a2053c38b12f5027653a90448117018c053808b0bbe0a9c10c811101e2318403180a7011608542ef809d022203c429d817b09320acc153820d06de117c00d832b273606645a98aa91a6506662d6867b11de13640cc8644841b05ec153853b26de0064195820d27360ad4215843882230a9c29d840f07e64b3c1c5897b031103c62ef806301160a9c26f84550c7e0caa045c0630a76178c2c885730ade0acc153808b014e027400d821b2866013c22f813525d615dc94d8111075a39d41c380f08bc7022c3df80a68117018c29d85df0b2215cc24c82a7043650cc0278455003653dc04584da8bbf018c29d85df014d08d616c81f7046a578a2efc01b105516c65f285908adb092cb3345519b1a36e441b95508a4b4a1c30a9282899f178caf288408273200c6ac40a7814e0b9a078d2b5005d029e1708139013a018c29d81f7071603c4053443f9f5e0a4c82642bd852641d2053c33b07e6029c156955081e30b84031813903ee0e2c73a80f1087e027459b825f023a0c9c337929b08bd097e54d88808273075405681f3013a018c29d82e105520ac426780a681e310fc04e801b00c614ec19e82e103ba07dc28582070b22182409c82bd0222097c078845e887f14941734439887249ec21f90368a4b018c29d936f009607dc0ea80ad05c20ac429280a7814e1642292d2a903aa02b4031853b26de012c04e84cf899e0472280cec101ba3d02267c7b1026910e681e928108724a1a04ec501013a017c03184cf08b2014400d817905ba048c70b860502020af4153815a8a03027417344cf9c4a018a21bc1df099d066e0ef8990813b027410a852500c6045c028853b1cf6006c0cd859102f614040fb838b1c2e10da280c5010bbd144661d90788337085410c85890cd628940cd812310d61a8c1ba443787e610da04ec0630a76154400d80630a7616245128e7b112e149408b82e10a220a6404e81f688f34b342078c60813b018c1c5809d081e436c8bf8479231515364c881f08a4b153410a8063022e014429d936f003615b42c8817b0b62142c29245b18b620b6495c85df82460cac08187a08b630b8496d81dd1b1115b62c4866b144a066c0918e17001e589c2d4454d80c614ec2a685518b2215cc2a845258ada516c2928d848adb284c1708bd725b659aa2a8d66f0435153600d806300a214ec2c48a251cf6225c08b82e125b614442a681050f36) (ReplayFast.packedGroup 6 0x206a6382910a26115c0934073875a0ab2019c289006609cc378908480670a2401994ad101500ce16882890bd652b4488401f8052018c29d801500f6022c191801f024e0204a2d847b00e64a6c01940818052022c00a801f09be01ec093834b06920b541918337042a07cc11c839311864dcc0be9550803f00a4045801506960d2403d82d506460cdc03182a70a76006c0bd84990332164415982650ade05a4308801f28b601ce1f99550803f0dbc00f806d08d6153466f845e803f0754056836f0e7a209400f854c805301ec00d858b005207ec0fa8087192a4bdc04083770aaa2bc4039942d26ca179a039c01500f6162c0408377005207ec043936f043202c407894c708f60dfc3fd80731949020603d8029019602040fd8087031a39ec3bb8110831b006c03d802901964bdc64a81fb03ea0e342aa8af10de2190a0c5c7270655032e00a807b005202c497b8c9503f6021c0fa85870b16085400d832b01960e2c0c58c1d294e39d43fa418b8a062c8404283fd07a225dc9b9815f848a1dea078c34f0591032e1c684a108c21554a27830a81634f8c64d8084810307ec37892f71c1a1b449f1818f0b4a22d40404029816201ec2c3858b002a0864014808703e64dbc065842905c24f8c26f8c9b12d900a600a807b192a02c42c5801b03ee032c1bb842d0aaa0dfc7128af10b02086400d92a910361354aa881e91b72524c01486150139032e23d80b180f6162c00a801b192a02c417080f103e6032c2d082ff1199032e00a821500f603c40f980b105c20cec97b8c95085e161c2c582190036062c0af885f032e569c0e18bd90bfe097415581a9013e032c50d945b07a20ce43cb418b88f24b6a0afc01501620caa078c0b105c201ec00d81f7055207945789583002a325497b8219072a179c3bb81e90a0502c6217807b0b0e162c00a821900360cdc36882d506924f8c0c5846f0b4a326c058808703e6211c0788c1d28b623d44b8810f078e2d12087c8c122e503c600a807b0da2062c19b93e30b4a0d2400d858b0b0e02c40438847047d02c6368818b02bd01ee02f80f1002a086400d807b065216242c7866b01ee0284114407b848203c400a807b0432063405080b11276244c49f893d021e24ba0c6c0f1002a01ec10c830d0afe0c8c0c484ed031a02c415c8750848303c43124229816209020c6c93f13fe24e203dc0f1002a161c2c582190036155c03d805f072a325400d93e30b461c2459080510c3a048a03dc05f00360904058807b13ed05e62c6837c81e305e400a837d02f2063429d801500be08642bf801b0b2215bc1c280f10eee16740288e7b0cb2038c11484b481e3063429d81790b2205ec00a805f01160c8c36780f0870b063429d81790b22005402f82e7033205ec191834b01e303c42a8811c86fb0ca40454179803615cc0bc424191f20e6449e420d9dee3e2406d919283d304743e19550831b018c00d857300c605e6171801b0b16161c03d408183f607d4040839b03e1056644e843b14c1038e1068aa9155e12ec552401582b200542c6824080f72edc0718cd91ce900a603d89970976268200ac1790b0e162c0ac801b002a00a419b940311b21b440c7818d00be0b540c581e9102a0e2c9f18419047f326c1e88c6a83d3006c23a86f1136a4f8a0c6c1790052500c0c8818f0da200542c5801b072a0dbc0c694f7016e026c9f18393174a100c4e5418d802a006c0ac81790b16161c01486d111b208fc171837d072a0dbc3049403031e063410d93e307262e942d185a5139607a41f3961c86fb05e4014859d2806063c36880150b16006c9f18393190a2e921a6cb6f156a1324616423f82f200a4368818b002a161c2c5801b02bf07dc9f183930b4a22f2014c15f00be00a20f4c8c917da4c6c2d18be7069a07a2014c15f02b20b9c014966f04e100a60af815901420b9c058802923d224fc2f5893c82bf00540bc8159070a0dbc239815f042e1a2c05b8097012a08fc20192f70612229425684db08be09c494d81f305c230e41e8859e847f0dbc0fb81d5015a07ec20e82e082bf05e464a8473002a0e141b7815906fa02041c5815f04e207cc50d85e50269057e97b801b08be136c0af84ad04e207cc170821b047e2a5438a437d802a0e140bc85870b16056400d839306fa11540fd82e119b2140c37d822909ca52744eb848b2bf10df60bc839325ee325400a85870b16056400d81fb05c233641be4473870a005422d817908b20dbc088d2f7192a162c00d859d0f2a048c70b81c30cb21ba44da85e70ba22bc434c811106be034c0f0945b14350df60fb82e125524d842f3837c870b05e400a801b071a11cc1c28179002a11cc2318461072a02041c68c7f0ba233845ec92b5253604d2239c179072a021c04092f7192a0e340ac801b0f2a048c3cf8e17020604041ba85e7060e585c57888a513de14c41c0949323c10e16392838515e110ee2648b12883b25843b9434d883a13a2114c9e10876140203dc4c70966266a00ac47302b201ec17381790b16161c171805f072a4dbc00a93e306ee16941148c7e80f705e4239858b02b20ddc2bb81f30716154c9f18c9b098a137c2fd834d00f515de0bc858b08e60ddc2bb8581a7c61694461457782b211cc1ca81f71c4a4aa409a45538b0e162c170842908f511ce0ac80e303f6021c23941798482)) (q (ReplayFast.packedGroup 6 0x94427b84830446264c0f8877725b5101e1d680a523ae454c04481f3239a46ac31285bd0c36268a1d6c0a522a6475c2038ed101120eb449d4407a11a454c8eb93292a621c6c8de873b08072fb48e682230b7a09421f9c0d5003d004e296801326510f9e29680132a510f46077801e877f007c8ec43ad8b7a47321cdc24700c50e26044801e870b0c8418e8a5284f322fc2a48278860318cc18c830086fb2fd45f686ee868f143c16782cd13d10cee64c8bd8819f033c9cc40bfac262e52039c0e5017e01ca19ccd49068d0c2e84983b92135034e02b80d2858b14cc37e40878bc2021c80e83bd202d0ac60fa805e84d3327430d861921a1095612a80a713320b9a12ac33b29b60b82123c01d003d029600e80a483c3567c61c411585b61dfa083c7e90ece1bd43c6949101c9030e9d582548183017c07780c100be0d2c08a8269048e070419b801d01aa18a4970812706e200ac0818107018a031c0618b0505ae211410c88b108a234543f28aa9260a0782061cddf13e20b8a060c24703820cdc1b8806b048e070406080c3018a23a40e8810706aa1b3c15882e2822b04540e089cf058a2c44367835514b60c2c68a8b12861706b416b8acb09a2576c1918ad6858b091c30982e30c26070419b812306e2385c08380c5056327c45db40f380be03ca150c2a10d825502150cb0f0d762c42134c12700be116c1ca425580be03ba123c049009a03ba101c569040507662a581d8846b491c91c83bd248508a61e78a4e842b0ca437c41e3803a08540f1893c842b007465041e3803a078c208893483c71b3400e84650ed9034e01b8da480bb01740694101947245e2053c0ef0052040400e821700c60e4ca12938f014d04061ca80ef005201a4093845b1f9619c43bb80510246040c25580e31c2e0b64a5a86a704260ce204ecfcb0ce100a601480ee80f70d6415886ae805301ec014806b00d2013400e83a500c6085c0fb859d1c2e39ec08b839308da15549c7809d03e21294369891c80f700a4034804d0c52167470b8107072650c40fb821d0aaa0274170896f25b621cc6188388805301a409386290f2a041c081810100f60c8c68a834b0382353498882d503ee027442086490052116c421407ba5c2049c314810305c20864083801d12de4b6c1ca845b0452547446f82ed079209a403d91a083c33bc485f89dd0429077e81c928b02c70a4c860406980d203ba04ed43103824c44203406980d207dc0e68163013a3f2c363881d0d3619ca04ec1f71a2a4aa404e416383ee01a468a832702c64aa440e8c7082c701a410981f71a2a027416c9425271e058a04ec1f7039a50c417081e303ba234c274801d023a547420b824680d30eac04e81f7073607dc04e92a90f12509426c95b318b60aa40ea830b04aa02a415f801d00d24ed49c786b1114a085c162837d08ba0d0c22f87630ebe12c43a68753070a0e0c1508a7280d307dc00e80c503c2077c10e806302f601a20efc1f703be0aa411a820508ed0c2e04e81f706164aa41959425276a0e6e37b839286170aa40e093110735058ea808392813b04d410c801d2862084c1d682d505b20cac60a886706164bfc34e81710316038c5d881792aa202740b1878e875b0ce41d5d31111860e4a19cc33906550e9629d806287370d2c26743998b7209421c3cdb90b7209ca134c3ab04d10e1600e8a4913724af4502437d803a53c20ecc22500b607621bbc60f2a39076e2a381da869f3a1427f8ece867323c417042ff97c20fbc60142c99dc610cc77442c59af63ee215cc49714bd0a4631e867282c7058c2dc963884e7114c8ec90d304f6412a136c06b070d0976b158aaa84833bdc758827d1d9108fe031821e845352fc44d4215902207a4299929683d314dc40841e58a5a14a429390d283533b3c75a827d1e0105f60be8eac83434a640ccc27d23a9065e93c90bb04fa47020c6ceb31dfd05f6763827d1dd905e6864929504fa473a0b4c10d18ca1c120b1d0cb208609ec8e841118b6a1932039cd4900e606d44b940f7835a1f6a078cad91572092449640cb821a0caa058c01f0441029600f85cc811711c436c829310fd01ce6a480731421021e1e783b9205d02060128417115901ee30a851080e706f44104033814a0e92014c4910951007e00d8015003e16242c7866b02f203dc00a801f02f21994335858f064e19bc2c483290b1a01ec10c8215006600a49b99559081e0eb4908909504fa4694a368b208053520c0148073069e021a039c01b17ae003c1628839123100a6a41801b00522f5c5a9800f034221da019c0150432007c2c683290cde05e4289807312d9007e00f862500f6007c16d8ce9011500a68ae8f370796457a00fc015043201ec00f8081290600cc04380290a760fca043d0751e7e464c8ae917f0a6e00f430c81d30e321b6c68b918e806701ec00f8081290600a429d83f3002a007c0408029054e08640438073064600cc7c4926f077e4a1c73d82c8810f005410c8f5923fe0efc0b18e7b16410206040801f00f6005410c88eb0f4a07ec0438085051209cc70b9068806700cc5904081803e00a400a8219042a0204136840f28924dcc2f587fb087259b440b4081805205ec00f80150432020403994c70522144c6ff86de810308641918081016249243068449085e5142058c17b16420a241398c632109) (q (ReplayFast.packedGroup 6 0x66e697855a802f005c012819a81fb005c07e41838a5a060a0f3c01f043903f601280fc8337066c3cd40cd838203340f38695283e084c1aa4091899602420f4c2d5144501f600c825b00f905262e6840e8213111c224806881d71ffc558406b845249b41db928480134044805800903d2404c2db8e991f3e01a430a851909ed002603590050716402c0f49013200e317c2a2835b03d2404c03590050f9a00247e1832d07660f24804900f07d62e8403440098f9a1b5c2a28f9f03d2404c7ea83ad076603ac004400b8e561c8c00540eb87b24b4c804406b83d2404c1e2900a807f40440f49013007e3c2c1e6900a807f02b400e900b007e022474c89fd02923fcc0538450807f07a4809900b079200fc06381e92026402c2db80b3015200740358e9925e203ac57489d114ba2c3c0b986390ec205243b540eb815a3a647ea80a7077e3fca035c0ad00d6017c075852303e60424133403f867a3ec401f8f9e867b022474c41e9803e086c00f80891d320fcc00e80d500d63e7c19e9005286614ec034802903d214dc15382b300ae01641358171271e3ec480393612a02183c040433d9f3e0da429c839b1abe05247f941f98c2a07e205fc58d017d0cde7d58f990b723ea2123c1df219d0696056804f0edd064e64c8175044105fe83d83b320e5047e201817f023e26a2056c419015a07543558699067a0cdc0c9824703ee02245a984a9166d064e20c86ab034a1a640c9833d066e03cc25044a98d320cf419b921f1b0510666c38cf908320a4c65b44199b0e33e463e8418894b185420844a19092007c2e5449fa18a4a3477b928b24c216e4009449799361fe2244cf4301ba464223dc057175e185499b84d688e3036c0708f86887700744e841e383c624ea03cc0e100f1058e1dc83cd07aa4a2c0b1903900a24a0c22d90c1285a106e13e84fe82c70f340b143b987723caa1f5c49f08aa4dbc00b801908350ee61dc8f1700a23e4c13e8e171e990ef6082805102510ee61498f9285170fac0efc43b07720ecc922815b88760ecc1de928b08e2056c22d82932071056e21d83b3077a11c429981df141e056c77980890515056e720806f05160354659803102b6442a23ccc99016d11ce01b81d2877b10ec1de83b3250511c621d83b3218110ee21d926a88a7116c26f443b87660f249388d1924ee42e4055829320610fae1f583cd11c10fae2298f8484530f141144081803202021d2c521087505760ae8b7481ef06cc07b41ef8b160e920f5c1ef0a2a073428483eb03d511be46181fa839f0cf40e7446d92f607ea11ccc35047110ee28a843a88d70f049d3421b84420fcc10d44658302059a123c2470b9d0bfe26895da85bf0bfc1fd82de84bb09741fd83ef151d117e170896f05cd0b7605382dc87e702244bf4385870a2bb418d8a6082270e942c840698226412c03484652045044e052806900c6400c8118fad0a72007c06a80891d4a05246af406982263c6c0348ea5011240f400f904b07661a2c81a43d18f9a1b5c0044113a07a01a47528389079a412a034cfe500d2038481e4069a0920f4478d8069209616e405281131f5a4ca438c86db199a13da089d03d20920f4478d806f072601bcad9943100d2412c2dc8527009e33b41df9003014e0d941d983c9206a41141f9936f1f5a127c08943f380d2412c2dc8ced00de029c1b295b32862149c22a8fad0227117c135931b022501a603780a519da14eca1983f308da40ac81e83bf2006007c01480690b2225047d68bed08bd0f46235904b01520f42236d5311f590f4603783d088d70f3481e4465878a40f201fc52d006e015c972803f0f65117e01b903d1f7a151c1d68fe4807f1c641ff803e88af09bc03a4453878249aa21dc607103510e645c82d1115d10d65968b3109162762214c96512551076543856d1235106613e8d64882f2d4c26382f48423311c10842558206048a014c219005100c605381fa8053105c99582551112022466a803103ee21c40144031911200c220bc08903f609542c7806b003a50c420e8b1b0832105a20ec897003a56e4a7c8171082d1066063843484ab095420c84d301120e54077845529f207ec0ad441984aa19bc20c808904e239ec1c8441984aa568c3378255003a18945db837f082f114418b42558cd2022468a8254882300f40fc44079196483c32b8f5888070464abd43bf8292186c2b0426b81aa234c029881083e3345c13594e680eb42340f890eb239a475c2a380751da200dc201407580ea0e248ec4075a11a101c01e8f51008a46e403a81f121d6475c2a3852d239a16dc2ae87cd0dae0e2c8de8d59077d101e0f890eb23ae151c8468403239901d604480748807454c1d6cc5118a901d606a81f121d6475c2a3908d0a5a36b4768803700ae01d437286ed0e461f5c41a855f0ef20a6430991ab00520b8a0f8c3ad23b20fcc0f843ad83e203548a983ad239a037c7a883b3077f1a2c8e143ada3720f148e641f1a11a454c8eb81f1237233dc38d873b075a101c7689531080646f21d6c1f123720eb47688089239a0f141df43ada11a454c8eb81f1237233dc38c86db0e3e1bac2d38dad00de01e40fd80a7003e47642dc848909ed07c6846915323ae36b405283ad080e3b440fd93292a624b94053871f0e361c648de80530dd61cec36d855500f247340a285bd1fe2) (ReplayFast.packedGroup 6 0x44d20bdcfc7204a3ed40bd8fda825716dc662804723f20f9c1e480e102564802224c44925660ecc1f391fa88930ecc8ae444388920382031ce7b00c510ae0479326853b2484555829d14d108be4dd82cd1511086e11784570ac641f2058c21b0161100e601824b177d0ef6024805107290e266369021089649621c3c4570b650d0626f8340806700ccaa84309872a0074a2d845085db18cc3868b7e85d7054ca3742bd86ae10aa0cec389032702240c9417b8ad2076208bc701241d043e8c9810f057a3f72087d18f021e18548c9410f821e0bac970914a821f043c0ce91931cf646342bf817b20ea463c2968d73022e41d479f803d0f66463a08bc71d0e321f7c36d878109ee157c328864f022d0676176918f232618548c8810f02f641d4296819d08b2116c8c5918d0bae387c3f686db1a2e45fc184838b1d7d0c268c791930c2a05ec8c8810f033a116c8c684592316175c70f87f10e424ca483a419d877a043e087817b98de464c2218433231a462c1f58e7b141e24c208bc5410a86100a089c19d0c2a389a031c01f003a0fcc04480c302f6126432d80630a760a9c08b81130432029c2bc84a70ade50c40718309018228f42289228823b0e1c08e44e58be201a226fc2bf08ae28aa26ac8d3287d133e04d801f0d2d131634f8d450496107a25fc1df208d12ee0d681af13e512d630294b3287912ceaaf84ad824e0022254c6c7052d12861e683b8893f0a2c949428d851a0a3c03444578512115a1f0c8db09190f1e02780b7003e32621e1c07f2a3e092c2814399a9120f82106c6532451078e9468f89007a4a2c3d985b90e361cec3a483d5250e0f0c10680ef093e0e640f1822303f607dc37b80ab1bed0f0e7c4803d25161ecc38c86db251a14cc1c58c4f24c10ed684182e6833714b40cd43af93aa160c4e84271863e1f22070cff91fa609c40708ff484e33e741e38f0906d20f1480085a7075e0f0c7fb8ffd0ae253cc3d442178ad60762070cff91ffe16f40708e9700960e2c044801b042e40042e683b307920f347fb8ffd1e120fac04d86250bb6547a070c2170b9a3fe40708fff0b7a01a43128615162a1ab44d1421783823fe410b8ff7076a09c210bc2170a763ffc7fc85bd0ae2007ca7c82190a5e00743568dfd14123fca1dac3b504323c22249c0e11abd12269428655250d0e7e97d839507260db41cf43eda85e0fb2238c3f3271d0c2e185909085fb00dc4f6425b88e21222019c03305fa0d7a11ac28704b501ae0358234883315b448a430f861e294c18a8ad2861f0c6c187440d81120e52088c9bb059e26b203fc97700fe12042458bca8107020c08844038106504206bc08301ad0fb6041871087b3020c3e2404387b2010c83743d9808a01047eb40c9a6e603221d5c23304210d5e08e82a901090d0690c909704fa469a182c37f07d90676295836a81071a240ce87030eaa0a4c041827d25c21d6a0cec689033a1a3c1e9880107aa1f2c182845b01060a4c3aa43058eaa0a4c0938082833b06740e0c0c3003d06763aa868904320a3c3874029805250ca0b6ced91daa0f347434115a1220f4c84d403195462e9c111803081bb258c4ab898f1312132caed40cd957a033442a8031022a1c4c55f8b49169e21540ce80cd0062045438984bf1b8e045459a8031057e0c7400f80dd06610456018894713be06d442a82db05e2299c5118b49064604645a784cb1652576c6e78b1c819b277c0668115059a2cd208ac11510aa2e6c55e4115822a2af45338b4f1692277c42a84cb0e7e1edc1788639064610645944115806207044a340cd8062251c5a483fd14ce00c44a380af169213240668b3513be06d442a811905f22d3c18280e503022af40b681150d822d2a182c9df0062251c17c8b4f099206d442a92c70f7613cc5a5801f1515037642a8031128e10041fb8b4b09262d02066c9df0062251c5a481b5019a0d043b3870b003e0374594833f13be215453381270232260c20c8009168e12c4195863b0ce103765a48031128e277c0da80cd06821d9c38587630dfe299c093811900120c9c5a7809109960c1406e873285ff018c11041c187fa2d22085c5eb023201a2026ca2702322a5a018c031009a2be40858a55139206dc00e8afb0d860fec26492ef0f821da4a4a410b86362952076c089014d00c60448030819b0c6c533404d809a282c06695d116990336026840d0d9e07041ab8355163a0134533804d141604640d6840d1a2a0c8c5a782ff1651013620681c114160674062804d019a52d4367835700be0d540768d150432084ca0f81eb0042100c085426b8d6a52ba085c05f11e6137c8218ea11f4e14cc135404d87b2012402680ec819b103406281c1033a022407680cd103e084c20440cd8382031407683ab05c60334469810b106511de6a98c08881b103459a4419862a1a12206c01d17822efc3608a0b1502351404492f5286202a41fd83332b8a2f140a98c431719102e13d807485bb046400440ad815a0b721ecc0ad0a9d00c60568030814f02b4053407b815a01ea12fc0ad04bd0bf605682fc877f02b43b743b7815a2062032c0ad00c90016056800486e302b423b435f815a10321adc0ad0815042e056810a86b302b41b8433d815a0d7a196c0ad06b1099e044936c84b70a240344229862a0022083c1bb0496166405e8107105d))))) (q (q (q (ReplayFast.packedGroup 6 0xd8c4c54343837a16fa16fc13b0cbe262a09dca2902760b7c1668bc086630b34514413b82762f0416fd505296a005209dca29027637bc5fd413b9532300c1fa813b05be571a196c127083e0382152c2db087909ae057826a8433054c16681b1063604c412b82a5068619f433f875704310c26952864085cb271c17242fd922624e4265893e85bb0c8416e42eb81ee06e4459406b881e01aa096c249025902fe19480be802b0054a8542cf8d7e0b3cafb412582c204943238dfd278a0dfc9694015802a2c5c175893b161e297417c89d0802b2c3c1848ae90d8a0bac49d8015061a0c9c17e8a5c86130ca400ac0150f7e108a00acb0f08460bac52e84d3161605541848329002a31d2184ca5d05d624ec57486c502ce0c34504863d002a19ca17ec89915b10bae58782eb15d20c2452e82fd162e10ec196832315b253142458acd0af600fa196c43b05d62ba457982808613297417e8b1709962c3a17ec2eb1a2a2ba2175cb0f0876122c01f8b0f06121b1421d81b706ca0bac581802905fa018495d84f5061a1f0463a8769292e2c5a184c2cd08750bf609d845085d72ee421d42b985724ada159c4b1061a4e1a153c41d083237c2122d2ad165e09144b3426d877a50b20f7d40907f61f7200fc029003d070686281e3021d05c686981c1243a0a1c0b880688383022400d826d038244540f9804a83830e2c933929900c64a340f78069234231643e686d70eee07020f7d2990716499c2a2928d008207ba136d25904da0e242d3426da4b2169c2178d1b13f507be1d691a08383176494841718de2115a031c533149500a6044943100c6022400e840d279a102401481fb0a7612641f9826d147a18943d7803e8053103401481c080c702241c9839b05d6018c04480a705d607bc00e82b308e22fb41cd82a702e24f34213808906110bae044839b005203ba169c1452c0d0a862688c4a83030c8415041758b660e1c8274159835e02bc09c412d90f60332051c5e90bde20f2030c1590962018405184cd11262be41758ae70636273c573812d127202bc4148175161e06249dd824b272e06043b3870b05f905d64e78ae70c7616342548677007e0b4c19386bf15ae04640ba42eb814601842588893099a2be4096863b05d50bf608c816a825b2234196858f0b1228944e7803f025a0224a18412d85fa04b2196c089095200fc4e7863b05fa50c425542fd8826572a175c01f01cd028e52d8061896213244d984c10c7601843388d7e80c326a400f863b0902295c20986e3095635e43518c170145012e53e83970096018401742b98f5a4e7a150c6b708ca511a140c48b007d09ae268952d063e508a115c0a701820b9a112c5f31a69009601284a284330c541754217864208aa083c3f1020d020602282fc80fb009403e402b805602020efc50d074906ce00c8374807f00fc588417582a657ea09fcc5d12b900fe09f8b1507f6297c0ef8b19007e2b6c09f8b150c660c640d981d8827f297c01f8adb02a6077c58c83190d6e00740b3893c807f077c10b813f003a00fc0608174827f274c0ef8b1914be0be449e403f83be00740ba832303be2c6452f813f064200fa10bc1df042e24f400e81750646102210bc9d303be0a0458c41df94be077c58a8217064e0864282822504d62bac1508e6305720c6c9c342a183be086458a893d133a297a135c219127a085c0ef8b1514be50e44ce422587f2406a10cc2191a2a2bac0ef8b151786297a10ccd150141085e56d81df042e2bac68a893d14be054c1508a90842f297c0a981df05422c5418883fb099204fc28f41e782aa059a0efc1e70b1a1b240ef8aeb14be0284ae341e78b1a1b2419488d9176e584c7b48d570659077e00e893d07ee4b6457a41d9898e51e20e5c6b70c5905d658a8a5f15d62c6458889d3063e0fec1668330827f274c08c8a5e827702240638681027604fc26a40838d6a020c2fa861e82b714dc299928c8273160c135405b80b6026604481ca80b702240ba809900b608640f3405b80be016c04481392cde077c25f87f724a904e60ba801f07160264046815b03e604e20adc15b243504e609c81df24ca49d48a08217222504e60ad919c8257110c2d3405b8256043c095808902ea026402d852d00be04e40f9801f2cde089446a81d90f9a1f5c005872119ee44ba112d2470a2e40ea0ecc5b928aa23520c1c1090b4d04e6044805b0272086434b413982ea02640f3412b811205d402d805f0272133c0f9801f2cde04ac02283c5075a151c46b412b83060ecc87c812b2041060e80b812b21e504e6044805b003e13aa02dc08900b604e41d9838b02ea0264296805f030607cc0878f8d2cde1f3c3e687d70e461c840e9952900023f2471d8fb683070e2c0ba87950afe112407041398716022402d852d003e04e48fe854522c6483c0bdc3ad18b20f6c1e8413982ea0264046801f0a5a017c0f9966f02f63f8c8c890e1230204e4a94417b82f6497c88090290257151c095417b8a8a05ec10b913f02563f320bdd10d1f7604ae02083ac80b7017c095838b011205d400f809924ba481489c81f323124414b37805b044a40cc020818282570e2c023812b0132022405b412b8112017c0ba808d025647fc89b925b03e615a408781d9220504ae0ba808d0a5a017c2db812b03e659bc0bd952907ce1c5c87e917d0016) (ReplayFast.packedGroup 6 0x48d2062c0c51ece035400f828b246903b61e99222818b0314076922b005248d41e480ab246103ce0a2800881db00a4911922b078a48d206ac09b277a031600492370526428a02ac05501f21b52060c1450f3102d605a8f270b4e111c7c440b5816a3c4c7c482931e4d02d67c4803d1eca0a3c79340b3807a083a031c53700c502b60b4821f041632ba036c119062a035a02ccf2721860f5485f40538112014c758808900a6030c77b82931d3e4b84120405381120e54029805901da2c8202cc369007a03b418b405386d2007400a8053021e016405980ad00d902ce01480d5016640ec0a2815b1abd02ce01480d52c0e0514a5d40598186014c04494312622007400a80590b0601b44678061018a03cc0d5801d002a02a44d483af138a273c62184f313862db43db406d81124c441b4803d02da0e140364053818602cc05a805303a203047d28369003a005401e80ad02da102410640c186d2007400a8fa5015a03040b6820d96e6043a0e8c0c3016a02cc0298059028a00741d780611a2a2e1c4e289cf065e0a0c9c340598052430a029c02901aa014c02c881125ca14cc94440598052035402c805705a60832029c089005203540ad8cb31022014c1308fb703a243a413e910e841b497c5f6910c83db455400a830f2c6d075e1938290809b049c0708217009907361668bc2838f1a842e041c18b5e4ed20cdd07b187a46820c3c28b2a5d05d651b906e82db03a401e801f015619e2036c01f245a48ac0ce8ee1213e043c01b85271af611cc03682c4815b05b401e801f02ea02b4106922e82eb02b4916416d81d2192c22940ad8c421222036c71909fa1b6c3e7403d81d201b401e40938e2e15a40c3406d80da0f940368613003e198c115966f038218540b1928880db024c1c98093003e02b409380ab0baa01b411585cd021e22840b683490f160d320b6c45f17ad01b602881230f2a1554036825501561ddc0e68dd703da4d841cf895a815b024c31281fb007d024e33186f102e900f6074803d2216443c30a8777220e10cc3bb91070bae007c886910b015644240878e1f0b7213e201ec0ad0eee00f485e85d70866007c86180930c2a07942a3810f28e2156c05587d3217e1f7c70f403d812602b430a801f03ca0144087803d0b7205b497084111f0d05b613e91ca807b151c2ad819b0f9a000401e87231c7609f470b912104263d22056c01f01264314946810f0b9a07042dc816d0029024e00f928b2182024c10980ad04fa4722056d0c125164a247c28bfd0e3a1f7c3bb927d0866175c056826d08b60f5429240ad84fa387c8e4928308b609b2049c10f2182087c89e927302da4a2c29b81c700be3bcc02b803708e60a5438b80930e4649ac0eb868b0532030405641c7a5160a24906416d83ea0ce40fb4117803e087a074c0a5021e071c074924502da3db416392450a4e045a163c015021e42a41118ded247e1c6c38c833f0e761b6c12894550aba13dc06d90f50a7e184c77581dd19720b1c8f640e9803e05b45de821f109e0434074416d85a205b415f842d215209be02d81f682db42a48f6828704de05b480c400b98f6002c39b42d185a2043a19dc01f06750ce615f805a85a300540e3c01f1aa105b697091b2822f007c92341118fba50240888347005a2dc201dc40702da00ec8fd8f59022e0ce4905879107d60b4201dc34307d600ec9b880e0807700d40a2803b1eb63d540e3846700b20fbc1fe8c7906f10d0e1a183cd0796485a1a1cf6107923d7201dc3cd23fa00ec9094339a3f63d6408b920b26e21154168c0e100764822142c31d13a904260848fa1089642c2122c245164e0a141228b92845f04240bb421b810a4b8410d411182220b441174115822a3c8215dc2bb0d2e134c1d3422997ee089210bc11b2bc1069e1de835882d7546ca8c84010871041e0dd81b112450376198898901ba041c5ce8a9709c6100c0578bbf17d21d9c3858153131206ec0b58119144d041e06e833113122efc3618403144e0b3419c875f262a041c066822d03fa20c43b3870b152e049c08c80e100120c9c603821717fe219c0d382d915f1069e54b833101ba2efc361898908060b3419c87670e16301c10b8bff024e046400492eb0745041e19880dd177e262451382cd286e041c5ef40dd81ba26c419f8a0b01ba08a40938119067e282c1a182db034d0d0e070833f1416373c24082c316f108a60938a97067e282c08c822901c20b0c6e78b7a81bb03741528af884530b6c57c40dd868603741788a5481bb03741988229005a0332114c3750686049c5cd9439023e08a456a437586860cfc505812705e20b7457f434381ba0cfc50582eb06460c341988401024e0d0c53b8329153a18cc0ec434386620cfc505834306ea0ca45d1437586621b04186889886870e246e88b6b02320b0c07082db15a9037619f8a0b05d6262448f8375131e049c34f834300120e1c4c3832301ba0e2616b900c870f0cfc4114375973624ca1b2c11915390d0e190891e866304dc00a42df89920d0a09bc1370fd6302209bc13717820b7c54c8b9b05e2302c60183232a462e7a09bc33106ca04dc3258477024e107c034413786ca302435f8a290276262c54c8c0b083e0c6c2598327026e2e7a1b2c36518160cb45148a9905b2049c20f8b7d063608640048327173d0d965148a990276)) (q (ReplayFast.packedGroup 6 0x4dcc00b80fd0b2607540f9801300050076002800b05aa0c8c15180950692097c1ba83ad003e0a2c07c82468027007c009801d0a5a54a438b872b00aa0724149927880ab007c1499142803b3ad483290bb028a072439886eb00f2430a009c2bf00261e7402a83b3003a0804831401d8766149c2dc87310e5a1cac37086db0e721f6412782510b0a00743fe87670f1a01ec05e8cf307bd01ee00e8a8f073a055413540559d5e41840a282010e621bac03c90b48027149c2dc82bf008254a45d587170e360074395873b04a2004c74a82932275004e29395290e2e01042dc835d0766159c16287fd0d721d8c3b3874d0f1a004c754844d17e22ddc0c294a2802701040e2801300aa03641ef8bf129462dda001c3750152007c15f84bf00f616e4293809700063f1c1d98fc8800715a400182010b0a1cc4396872b0dc21ce438b824f04a211cc0dd8e9d1d522fc454795810739025e7d183b31f4901ee7518fab20663f34a22932880170014151800b159e005c351861f2a6e03f2005c0a50546025c1ba8005075a084c169834d0152007c153800b05b20d041b68119026212fc03d80c1013a0baa060c01f057e3e9c821805b0b7211b47508013204d01ee3c4830d057e12c40b994251f961c1c37f814b00de07dc060866d00f5002e05283ad065a002c17a82a70bd601a408c83408017034c25880a5065a001400782a7075a084c169834d0152007c15f8667064e19b4122807b06be054c0fb8db904e61274167805b0b721854005905881a702941968005001e0a9c151801f067236bc26481490a490306195815d0612344200dd30f29990016052811d01a60304109801b0652199c3368373000a0a6c0a682e68037005408e805f075a0b4c00f801b06920c8c0838263055606941ca401b81a60eb4109801f07ea0dcc2c182732636515c11d823d0a160a8c0cf94250a7a006a069c15b01f6017c1d6821305a60d34151804f012a04740f580d31d2601a47d78fe1006e07e2069c01f03ca043c05280150e5205140cd80d30b6e437a0f5c1eb17da4dcc3a28015089e043a0f2c2931d89047602f839281f7017c75383ad1f3200d483c907d028a11ec13f80fb209a41a498d9070818301841d680c100be0b4c1a6801f1fbe41dc8cc8ec10a6609ec0a2914d0776034c86e40c180be0eb4109801f00c2083c1ba82a3012a127c0f2811d002a33a49ba803f0c2a01a477d90cd00820304009911117da498a08ec5b9023a432c1499042841f0eb42318445081a29541078aff07360c8c57c88d115a90e6e1cd83b5006110360528329006104760309296820f047400a401d803a041a0cac01d0329102600e8478822300740884245803a0912203c01d147d0f0e00e83c285470074151416b803a05aa175c01d082d019e00e806685cb007417540dd803a037200dc01b05c90bf600e82fc804b006c012404b803a006c025429d803a0a721e3c01d078d100e00e84ba87f300742624149803a05220d2c01d03490fde00e8428854f007415343f5803a1d2a039c01d00e5033e00d80ce80bb007402e40f7803a03da078c01d01e10fce00e8b36855b007415643bf803a0efa17ac01d05e90fc600e881687df007442943e5803a267a1e8c01d0a0d0ec600d8a24875b0074b3741b9803a06e21d3c01d0e850e9600d84ae87470074a49439f803622b20c4c01d03110e6e00e8a02872f0074281438f803618221c4c01d0d3d0e1e00e8bea870b007480d4379803a378a1bac01d0d150dce00e884886db007448c4359803a2dc21a6c01d29ed0d0e00e8948868300745094339803a2d4a196c01d17ad0c5e00e955485a7007466242d1803a512205bc01d016d070e00e81c28593007448242c7803a2432160c01d128500be00d802e8577007449a42b9803a24a214bc01d12250a5600e892e852300744b54283803a24b2136c01d11fd098600e895084bb00744a24241803a252a115c01d1205085e00e8910841f0074499420d803a26320f7c01d12e907b600e893883a3007447c41c1803a23ea0d8c01d129d065e00e890a82df0074483416d803a23f20b4c01d121d03be00e893e818f00744a940c3803a23da053c01d122d022600e892480d700744a64053803a2402026c01d124d00ee00e890880530074035401b803600760148089014e0184029801d002a0fec029801d08a2031c04492f1018600540548ae7139e296c3618382805300a404492f1018e014c044801d03f61142014c02900a6007435688ed07f60052014c0c3007602240fd8029003a0134077937303821b9c45281ec81df014c00e8450809b014c00e801507f6280410d403b8076014c00e81ef011207ec36387d1058100ee029801d007601341fd832c807700a40298089003a00ec4fe825d023203843ca943105761e54029845b0baa1ddc1a0849107920ec40cb403b8052014c00e803b06fe03bc63a807f2a3e05a418d83fb084105a69538052807700a4044838f06e657d41b686950aea00ec14b92fe81df0224077837f003a084c10d93730c4a547209dceab0276007c773413b9dc20f347448ee91dc2031400f8ee7078a3b742db83c907663b9476f83eb01360a4c1648009277a116c00e813a82b7017c1ca40f9ab9a12fa076c16f27e503560d8888505720c7c1e08df2818b007c91a80c501da0314054801f02c6) (q (ReplayFast.packedGroup 6 0x1168d0907b008a111c04c90e1233a151c0894099a0f600e476186630512458a01cc19b075a3d0c01c91990796043a01cc039014a066c8d0919d0c2a116c087893104b60fac8ca8433066208341fd80dc807345e483d853901323f8c6a087750e4241ec29c803903a502661d68424812f0fec0cb407f8886012a033c01f0811016e03f815f072d01360c3828b0cba0ee200cc0190099015604f80668097012c04a801f01d247d484883cd00b63d4a025c0950096025c05380b301320152059c3b30d1901561e68054814f029404dc62505a1025e9089095164200f42e4404b812a007c907921b0096481484d838b23fa15148b18d2701323d82025c01f2436483c025909b0a5a458ca4191fd0a8a05ea025c095003e483c1c591fd07b6012c877837b044600148b140959dae07ec75d8007007e185476d4093a16609f48dd408f803e0272046c2d90969022600f8c74810f023c27a4025897a035200cc01900490206003838480f7007c073407982e23c02007c00f000901c600f87a680db0fec0ec405f803e052200ec21f003a02b202ac80d0fc101361de81288083065416682c3018d001602f8395003e0014019c3c7044100260e0848b0361001600289a914b6001c1404005800e00fc18680050066010405f8323009a00244e78af709060df45804009800e00fc2f580090d7a122c26581d1138611f406f81a2809b001c01f89d501de231c56e84e700da2b44099837d160d0106003803f000a00cc00f83a70142046424180e100820ef4018879529820e7a019c00700660b9a020c5d3057500ce003800505c60afc18680bf064600cc4ea80ef15ba046406b813324422c1a019c323000e00fc5418007007e1acc2f58009061a00cc08c81d100c202bc0d14033800e00fc004830d00c20bb2004c1ad035e0742002c007000a00fa003cce9000e0dcc367801507de00cc08c81ad0012288c1a883e506460f4435a80f1099617f42dd9522801333a4003837307de0b5c1fb801f006600241de81231c2e040c02083d118ea3f2c1f2830709965314078404199d2001c1b98127077a048c6ef83ef05ae0fdc09882bf006606b41a48323034e03c405c825700da054c17b82ba801333a4003837307de0b5c1fb8131003e0afc019800906520c8c1f280f100da0bf4a62400999d2001c1f7803302320b7400483e5062a075c078403399d2001c00a8a4d04920a5a018c3bd2bb9001e003815a8053000c1e340078c4a001c16b8ce9002a005c67480150c4a001c16b8379284a121c018848100520dbc6ef8be680532b8c12582ba800f04741b4801f19d2001c3798783002a0484a1c8ef508a200a4a5d946d016500a6a1c8145284a0854276402184c609940108d6c803b097c11b8370802f20b40f6400b852e092c529400587de122c1e84003800600141d6821305a60d3400f800b06ea0a8c0468017003a07dc0148bc7069a0b4c10983ad000a000c1ba82a3011a005c00e81f70052007c026803310a21ca4a94403386ea084c03880330546023438b872b04060ba42b483750082043c1c9846f0656192c16285b7051501361ba80551fb500761ba801f057e016c0bf810e802f007c1118017003a01347cc8e931f7e3f840499328809b0134038d07300ab0ecc087404d8e5201040e987170e563a54019d1190766446a00ed11d1fc641ec8c48729008254ca005c003000a0eb410982d3003e002c9b9801703ee00745e3821326e60eb4002800303ee00745a283c5021d00761d6800305a6007468884d90a36465c9868ae10b4e28da014cdab0971007600f917920f604042d3400b8006001400581f70ee2001400183ad00160d5c0fb400b803e0afc04c805b02ea41ea001c00505a6000c0058329064e007401484b904c607dc155804703860efa014c00b0652029416983ad000a000c00e82a7064e09141868029001e0b841a08377054e046400f83b7080e05dc13985a7079e3e9a014c01f057e0b641a0836d0232095c09882191fde3fb406b85b903dd00761ca801783e6081a005c00b008e000c1ca401386820a9c17a810b0659002e0018005075a084c0058323002602dc04d8095003e0afc0e1835b02820b8400b823b03ee016c674958b068204641534017816e070c1ad814105c20b4c0f988ef0ee1004e0058323016e026c00180050426007c15f81c306b6050c15582af031609bc855400b816e0014005832b06920b540a1835a801702dc00582bf00b6000c1d68081000a29c404d8095011a084c18680a9003e13ec0e987170e361cac39d832b067e0d2416a835b04be04bc24b8013003a4dcc00b8028803b00742018032803b01341248a6f003a29b43ff8a62809b013404480710ffe029a019c033049a01c419a813900aa085c2588119010d01c6148858304e501560a983ed044e1272019c249003a04e45928b6909ce27aa00ec1ff0939004e27d8081038a0234054825319960cd405d80330026100c00e40138962004a019ca73156603ac53d401d87da054c0a788bb140a1b540388d8c802f005c00e86a30d3a179c0ef841509b9007600f853d11c5004e2318445026d002e05b809b003e000c85583ad18a5000e00283ad04260b4c186801f06ea0a8c02780a500160d241a582d505b60d6c0a1801d0006003c06781490065000e16d82d5054602341ba80a90446) (ReplayFast.packedGroup 6 0x244068816b02b20902068c06b01ae234406a4091886a03445998097173605fc59380d90582024459640d185822cb406e8b2702fe034206ecb2d13b2025c24082a5165503260618b688013042c00480f70191002653680dd0d82042c59e89e901fa002400f811909022d54194830302c22d6c25b81551099042e0888a6d067e042c06e4111891603c419f89ab02170d1c5e140fd87fa0022052c0c3014903de06180a50d7a002400f8329043a07f424580f11356121420080cd00f6278c62b87b50ea603dc19289d881ef0c549d440c381860022068c31d056d032624589da8187030c536848b1355030e0de83fd03961edc3f780c301920be44f440c98b06132c33040c381ba122c07840a5891627aa048c4010121025e56089bf0502025c0958ac7057200140c08a4c812f001400f800d00a60ae400a84010122160c5634091803e0224159809c811b116c114851c81070224363832706e1020613b8a0680ab4a640b2926680771ad41ff858309a200ea029cae700aa0c3c029405580a60c3400f80810439014e029801f043a0154040c883110e0a5400a8205157601842154053802a014c02a832714a6042c576405595a6005402a829480a70a544e281b5002a2b9c0408aed00a62b4c3198dcb00d902060298ad3007e0a5400a808915ce0c3402ac6c11132294a029c03f00a62bb4193808880a7007c04080c9002901061f1805480770a843f3880527250096012821701fa065c360801f008200ec02980a5259e08ac2cc81570eb209b2029c09100a6030c07e819707f6048404688c501060442048c025042e030c07b809101fa065c27987b50f0a0fec00f8041007604ac194878b0322043c10e8d35012e070400789af259a08aa04bc041003e009410b8329043a34d406180f7012203f40cb84f30f6a1eac01d9439259e09b499d822a811b03f40cb83fb018603dc04881c102420d9a041c025042e030c07b809101fa065c27987b70c721ed43d5801f008200ec04481d7061a09b42358cb4804b03f40cb83fb018603dc00f8091008200ec3258583004a201c26d8301061a399413694390312020a012c0fd0b060244020803b0186014c18f8025273a0484046822a8123010401d80c3096e065a041c041007618c40dc80fd0d82030c62b849b0f6a10141ec809102d2050436785c50b86020ca3440918bf217dc0b692db02dd010607e8097032e07440618091042e0c8407e804101a2548c136832305e205a4085c5eb186503460618053024209c2048c0fd032e0fec04882c9021604ac068410b81fa065c1fd809105920104061805302420344097855881a312140b440418082085c085826d018603dc0cb80fd07f6132427980910f6e0f741644091832e007c06184a900f6014c1ac95c6808301040cb408d8b5e034407e86b501864dcc9d981fd0d0609b2020c0fd07f6030c0208271011a014a020c08d0082014a046c0c32872548c136404181860cfc048813706b2023402041898b3607020c3c31d10f105ae319831900d90586269940f0dc5056e050832e828f02bc16f414185e2001a03dc63b09a601ea04ac07f012904be186808882570ca404440678b06019a05ec42f0179045600380468117007c045410b82c2310a080c10b06520402085c42f00fe011c00f800d021e0e3412185b70c3604bc1bf83a282030c8c080900d056207740a04101885e01fc00f810b02d6043ca3885a7007a2c82042c085020e09a4312807f003e51c4074814702023e92083c23500ff041c03f806f0256012a083c06f0096007c84d83c5212901fe037804b00fe169c037804b003e0da408a8387061501fe037804b06d2007c03f844708824874572921900de012c50783d31ec5029e2de80a6817b056c03484e5020e02f2096c12d0711061600a8a5b08020a5a064c5830019029669a80c8802702940094111814a04420bfc0a5048905ee05283c282d702940b54175814a0cc200ac0a50029057e052829c82bb029417f415b814a107a0a7c0a5075d053605283f88297029411f4149814a0fca0a2c0a50559050e05282f4828302941f84139814a0622040c0a5010104de052837882670294a824131814a1172097c0a52a3d04a60528342824302941a0411d814a0ce2089c0a50659042e0529518820f02946a94101814a0b4207ec0a5058d03ee0528a0481f3029459d40f1814a279a075c0a5143903a60528a4681cf029452040e1814a28ca06fc0a5137103760528b6480d7029403540d9814a2cba06bc0a516bd03560528a6a81a7029451d40cf814a215a063c0a510b503060528a48817f02945b340bd814a30ba05cc0a516b1011e03380b90136011c78e809b1e8a0a4c782805108b650b414f40b98136011c7a083c9021d026e04f809a816f0a4c027409b814a043c42e809a81670f3478240a78b6e003204fc003075a09e2033c01f0019013e13c8085003e00340018f45008f0f340874021821a0aa40104017814a011c194804f002a00fc03383790916005a033c0470652013c173821a809f011c00380030435011e033804f008e0e5204cc0a5148a160c5204045814a502201cc27500e9003601c8ec3008a45e4006838b230100360229179233a468430a819b0a8a0264217845b08b246648ca85d7001a13c4087400d88ce0f84246800d28c21e8a04cc1270335)))) (q (q (ReplayFast.packedGroup 6 0x441b4803d003212840078011005e007c0cc8170803300440078369007a0e2c3bb801f014e087c01f808d003204c201fc03f001e0da4008803d071600bc00f817105de2e14049403f801e0da4008803d005e007c00683cd053d00be00f8369020a0e2c314803d021a087c011c39900bd0046011801f002209cc015806904fa106c0018f0680570a4c20540118046003c001838b003e00bc015801503e6043410f929b0e2a013402180690c2a00fc27b87d70e422ff478a80111e1d010e00f806f05260f9c03c81e3079a3dda01fc01f07d23eec2089046805f007c00680b70166043a015c01b052652ea011c00f00de0da411a804a801f008c00787410b4d003e00f800f004600ac01f84fb0cc6010c001802f10da014c13e8f7524ae4d8c2dc856480a701d430a91b480870bec0b8402f805e09f47ba9257082243ea01fc00d075a00ee47383d3053d00ae007806f08ae0252011c023001f1bc40c1800f0006041a007c02b003e003a015c03b003e01bc04a828720423c3429993630e321b6c80f802b1a7d00ee037803b009250b421785a722f60a2404a8663075a436412184a51e7500ee00f800d0a66010c0e9871f0e5e00d2007c10d0296022c38a81f3001d00d60218ae1143e0daa017d1b51e8e1044873402b8c36407a011c22f0b4e05da010c3ad0161005e1088116801f007c010400b801e002c01780171b9e0a0200bc017000e0054033802a802f00d4011801707ad00d6005943900120c8c017801500561ad4011800f062e005c14b886110ca061404384b107422c22017c02314b500b6079813a8057005c0118a60804b50e40044023802e008c0128add062a005c011802515ba054c077801516261b040b34025802e008c07780151626002ca1c802d0011008e00a86b50b06002c00783170272008c1b0800902b250e417c8ad6804700542c181ed06020a0ca1c8009000a008a005c1390016003a00bc00f0272005c005c053059a0054361806100160e0c0e680af03d9002e029801514b6002c19740178272003c095803f002e35fc24581ed015e02d2007c015139e1b04015800f135250e44e1815315220092015c035005e0c34044802a806b04dc0298015004a273c200806102b500be09b8053002a00944e7840100c24e1a015c13700a60a1401281bb13aa00540a7806107fe04fa007c009001e273c00a8025005a26a2007c009004a02ec00f802b06521e2c10e81ab032207f400783ff049208b400687350f7a1bd407283d5015e4c9c4db400f8256002401280bb067e039c07480df07fa1af424281470992282c00784f500f61ed469a80d30f0a4d0423f80eb060a0382015c025003e00bc07380c107fa00ac19180fb2a46037a015c21d03fa0bc407480c1004a0ff40dc81cb0f6e18e43da93150d6e131c06380cf0176037c5d98321005600d4076815127a21a1c03b8057046100be012801f0492003404c8583005a26f2015c0af09a20c840b94009807600bc0048b3f0056097453282f913b50026015803b005e097407c86c100120c341938a6511320242017c02f001300ac04b800901860bc4058802b001200ec4ed803b04ba03e420080a906662992004c02b007601ac59f8089001101ae04b82f101ba00ae035802b019a00ec59c809705e221ba035c03b167200be19180c8805700ec59c80c90646025c03583550d261e2c5b182f1003e087410589e514d20b742ce83bd0ef600ac017406b80762ce4064801f064a00ec59c8a69031e025c064832305e202744f28b6310b22d5c092877a807701ac19f803b00da0472035c03b00da29a401d807d059a01ac30187670dea1c2c03681b7067e0c6c08c824107fe02bc9b38072813b01b45b0407d80762794036c009014900ee036806b0146092c0dd809d011257cc9ca87650fc62d8c01d815e80db01ac051824b03760274044806d080202fc417832f0ece12c43de807d074201ac247846916b901f605f809d011201b404b80b90c0a0b6409e862700fa10bc95a802f06de57cc15a40bf814601ac200809d0112092c166818713d502e603580a3019a02e405f84c3063a4cca05fc09d011202e4066848713d502e64f280cd013a022408d8b63063a12b2051c241037e0274044826100d60094a4b87670f7a307a04ec30d013a028c05c806b2666092c26388a914dd02e6186809d014601ac13084c707f625f2051c30d013a184c186806b067e2d8c08e82411146227c2c181bb07fe071c4ae86870b2a165c0518344813b007c03586c3067e027431284b1057e1e24b1a87670f7a13cc4f2824106a629a2035c06b01a202fc00f80d70d8a036406680f1011212a406a830d03ce02e2078c0d1017e002406b40d981e2121c06b40d181aa03c41b1806a80db01b404880c902862cfc53780bf04c21004188855880db024431980c901a201ac12e81b9062601b2068c0c9037a034407c83fd03961f043b4949701e103460de80910c660324068954300d90346189824b056d032604880d101b1029605280c881b303644f580f1004a27946e889aa81b3279409580dc81a3034406c8b6301a2036407b8091012e007c5b081e906522c7c10e825714d207f4165831529620bca07bc09717362d8a06cc0d901bb03dc00480c881b3025c16d862481a302440688633012e0b9406c8a6901860bc4186806c81b3) (ReplayFast.packedGroup 5 0xb9c1708299085e007c006805b007618540138663006e135c3e687d50e461cbc57781db00620004a2d853500a1009e01d805b0086011c02880270b0613ba01ac05b05320d5c15e803b03ee185426b87cd0faa1c8c3978aef006a0e2c1d4404d80aa087a00ac07f007e013402b81fb0029003e0078080802f088c00b4075844604b2020c2230081001611180048027088c0094073801e042202cc00f00b10026218800880df117c004406d801e0cda02ec22300b901ae111814880d3088c0a240678e9e0022032c7830011018e111812880c3088c090405f8446047202dc00f20f1015e007909880ab08cc004405384120022028c00f20dd0136007909a8097003c7cc4043801e3a9a01fc00f20d500ee007907c8073003c78e4037801e4132018c00f20e100b60ee8008805700641e68272803322ac007c00b001e07ec0158019005a031200cc003003e00c401584fb001e340c0e9871f0e5e00640c68037007230141e98f92807300648da827d24ad00c6001801f005600c401bc019034100c601880ab005600640bc803704fa0f547c94037803213fc7a640318006007c0158163003254aa015c02b006200be00f8032805700bc00f802b00060cfc2968019001e340c01b87b307221c6c237873b0446332c12685b905de036c0d4402b805e003c60081f70056000c1a4805104aa019400f8323043e069c3ca83aa806305741d68038805f00c41d6802f0073006456f4031816200be001802b003e00bc01b83bd001e0e440fb80392a0211b40188042806f006401d800c805f000c015877700a2003c0fb852d003e006401b827d005e3b1427085dd00f23be46f685b901fe1c5c38c821f007203d436d83c11dde213c174825905325404627817c805f00ac01b827d0eee01441b4800f03ee007c10f8039005e012c055803e8097003c0fb852d003e0154a80846d00874b6c02d403f844a14740f1402f803200ba01bc01f005600fc028800f03ee00e401b403f8032003c1a74039803e087c119843703860cf201bc01f005600e499487190db61c7c37587170dae00dc00c8075001e14b430a81f1022613dc23685b9012500e600c8369005f003414f83cd007900ae00f8003003200ac139806904fa13fc783402d80320a3c01c40198016006400781fb03ee300400f803f005e00b201fc0b10032003c0fd8c0103ee00be1a58349064608e200cc00b0032007c017802da5c2018c04d800f051a04ec0168493084d00be0588019801e07ec001800f03f607dc154801f015a087c086820918e2143495481cf14e100562dc801480230eb4110400f833a003c008802f00de115c04a8003001e)) (q (ReplayFast.packedGroup 4 0x12c13c83290062013a003c0010006047c025400380160004003800905aa000c40a40098052001e00f8001002208841a583490646007416a800a800300043128007024e001c1d68001000e003c00f800d077a002403081231bbe0052004c53d0011003600f800f085e003402883d312e100260a5800900a60ec2003c0010c4a004c003800f003e01cc0ba814d00d9004e007809f004d001e0008013001e007c00382d908c2205400192eb0031004e0078012804f014400f80270019004e025801f08c2185c13c8003021a4a6a007c013024e0004009845b075a023c22d8777077a007c1108059092a385c071800e8027004c3128000802b017c24080628027007c0198001284a000c08a82d9003e004404180ca802300acaa8400180020044034801f001a000402d80450b6e043a008c001057e0044050802d13dd00460fa800a8003007c00a801f00260044001801f0026000429e83bd043e0b9c1708bbd072a15f4091838f0365000600982e100021ddc96d817a80270004009802f05ce0b841ca866306762eec0bd401982ee00641e982728027007c0018001002600041708327006a198c0f0817a806b01ac037401380260022000c001007d00c66a385eb2c2a17b41b2400185ce0b840238001003e13ec0938034804f0f4c01c4001807e) (q (ReplayFast.packedGroup 3 0x141338049024e040421f4009800a007c0c98003003e00140248123024e002c4fa853d0f2a11d408180010cc60ca41a481a7001a01741c6804100110036001804900ca019c109807080170014001801f00020da41c583ad0326087c19180230079001e16d800a800b0014005800703ed002626d83810749001e00082d5000e008400140078006007c3ca859d00020c8c1a481a7075a005c026400380060214001800583f6002a001c001003e000c0048007000a0b6c099807500d90026000801f0006001c00582db001202c416a8025026a0b4c13140098652002403680310035002605e8174800f0004001800705b6) (ReplayFast.packedGroup 0 0x400180070c49000e00480010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33053 : (runProg 6 (evenMask 217) (s33053,get4 s33053 0) p33053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h44 h76 h78 h82 h86 h88 h90 h100 h102 h104 h108 h112 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33053 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,Z7116,(R u1 Z3 1)⟩,⟨(R Z1046 u22 22),(R Z4997 u76 76),Z7663,(R Z1046 u22 22)⟩,⟨Z2050,Z5846,Z2050,Z2050⟩,⟨(R u127 Z3049 127),(R Z6568 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4206 u20 20),(R Z7216 u82 82),(R u100 Z177 100)⟩,⟨(R u26 Z1299 26),(R Z5141 u78 78),(R (R Z7822 u104 104) u122 122),(R u26 Z1299 26)⟩,⟨(R u44 Z2249 44),Z6056,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3234 63),(R Z6712 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4740 u76 76),Z7368,(R u65 Z434 65)⟩,⟨Z1482,(R (R Z5299 u20 20) u112 112),Z1482,Z1482⟩,⟨(R u49 Z2516 49),(R Z6184 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3437,(R Z6883 u122 122),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z732 15),Z4880,(R Z7537 u88 88),(R u15 Z732 15)⟩,⟨(R u100 Z1797 100),(R Z5643 u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2755,(R (R Z6391 u88 88) u116 116),Z2755,Z2755⟩,⟨Z3668,(R Z7015 u122 122),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4006,Z7135,(R u65 Z25 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z5035 u76 76),Z7693,(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2122,(R Z5864 u112 112),Z2122,Z2122⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6602 u104 104),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4354 u112 112),(R Z7244 u82 82),(R u65 Z237 65)⟩,⟨Z1362,(R Z5180 u78 78),Z1362,Z1362⟩,⟨Z2328,Z6095,Z2328,Z2328⟩,⟨(R u127 Z3256 127),Z6744,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z481,(R (R Z4764 u78 78) u112 112),(R Z7416 u104 104),Z481⟩,⟨(R u26 Z1519 26),Z5440,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2538 113),(R Z6211 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,(R Z6905 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z752 79),(R Z4900 u112 112),(R (R Z7566 u88 88) u122 122),(R u79 Z752 79)⟩,⟨Z1912,Z5691,Z1912,Z1912⟩,⟨(R u127 Z2837 127),(R Z6423 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3706,(R Z7043 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4069 u76 76),(R Z7167 u116 116),(R u1 Z43 1)⟩,⟨(R Z1180 u88 88),(R (R Z5051 u76 76) u112 112),(R Z7747 u122 122),(R Z1180 u88 88)⟩,⟨(R u44 Z2147 44),(R Z5964 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3163 127),(R (R Z6642 u104 104) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4530,(R (R (R Z7275 u82 82) u104 104) u116 116),(R u79 Z328 79)⟩,⟨(R u26 Z1395 26),(R (R Z5218 u20 20) u112 112),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u38 Z2359 38),Z6128,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3272 63),(R Z6802 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4800,(R Z7486 u116 116),(R u79 Z557 79)⟩,⟨Z1627,Z5481,Z1627,Z1627⟩,⟨(R u49 Z2595 49),Z6244,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3563,(R Z6955 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4924 u20 20) u76 76),Z7610,(R u79 Z792 79)⟩,⟨(R u38 Z1934 38),Z5735,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2882,(R Z6482 u116 116),Z2882,Z2882⟩,⟨Z3764,Z7069,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4121 u20 20) u78 78),(R Z7194 u82 82),(R u65 Z117 65)⟩,⟨Z1280,(R (R Z5072 u20 20) u78 78),(R (R Z7781 u104 104) u122 122),Z1280⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6019 u116 116),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3203,(R Z6691 u116 116),Z3203,Z3203⟩⟩,⟨⟨Z372,(R Z4678 u112 112),(R Z7318 u88 88),Z372⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5261 u20 20),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2401,Z6156,Z2401,Z2401⟩,⟨Z3326,(R Z6832 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z660 79),Z4841,(R (R Z7509 u88 88) u116 116),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5504 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6324 u104 104),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3615,Z6980,Z3615,Z3615⟩⟩,⟨⟨Z950,(R Z4960 u76 76),(R Z7636 u104 104),Z950⟩,⟨Z2015,Z5820,Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z6536,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3826,(R (R Z7092 u88 88) u116 116),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3880,Z7120,(R u1 Z7 1)⟩,⟨(R u86 Z1053 86),(R Z5004 u76 76),(R Z7667 u104 104),(R u86 Z1053 86)⟩,⟨Z2104,Z5850,Z2104,Z2104⟩,⟨(R u127 Z3057 127),Z6578,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4230 u20 20),(R (R Z7224 u82 82) u116 116),(R u100 Z186 100)⟩,⟨(R u26 Z1303 26),(R Z5146 u78 78),(R (R Z7830 u104 104) u116 116),(R u26 Z1303 26)⟩,⟨(R u44 Z2258 44),Z6067,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3239 63),Z6720,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4746 u76 76),(R Z7379 u104 104),(R u65 Z446 65)⟩,⟨Z1497,(R (R Z5303 u20 20) u112 112),Z1497,Z1497⟩,⟨(R u113 Z2525 113),(R Z6192 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3455,Z6889,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z739 15),(R Z4885 u112 112),(R Z7544 u88 88),(R u15 Z739 15)⟩,⟨Z1817,Z5650,Z1817,Z1817⟩,⟨(R u86 Z2788 86),(R (R Z6399 u88 88) u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3683,(R (R Z7021 u104 104) u122 122),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4030,Z7143,(R u65 Z30 65)⟩,⟨Z1135,(R Z5039 u76 76),(R Z7714 u104 104),Z1135⟩,⟨Z2133,(R Z5869 u112 112),Z2133,Z2133⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),Z6616,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z247,Z4362,(R (R Z7250 u82 82) u104 104),Z247⟩,⟨Z1369,(R Z5186 u78 78),Z1369,Z1369⟩,⟨Z2343,(R Z6102 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3260 127),(R Z6751 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4769 u20 20),Z7440,(R (R Z509 u76 76) u90 90)⟩,⟨(R u86 Z1541 86),Z5447,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2543 49),(R Z6220 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3505,(R Z6913 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4904 u20 20) u76 76) u78 78),(R Z7575 u116 116),(R u79 Z757 79)⟩,⟨(R Z1920 u102 102),Z5696,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),(R Z6438 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3730,(R (R Z7050 u82 82) u116 116),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4077 u76 76),(R (R Z7171 u116 116) u122 122),(R u65 Z63 65)⟩,⟨Z1192,(R Z5055 u76 76),(R (R Z7753 u104 104) u122 122),Z1192⟩,⟨(R u44 Z2151 44),Z5982,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3175,(R (R Z6651 u104 104) u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z340 79),Z4546,(R (R Z7287 u82 82) u116 116),(R u79 Z340 79)⟩,⟨Z1401,(R Z5236 u20 20),Z1401,Z1401⟩,⟨(R u38 Z2363 38),Z6136,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3292 127),(R Z6811 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4807,(R Z7491 u88 88),(R u44 Z585 44)⟩,⟨Z1644,(R Z5490 u112 112),Z1644,Z1644⟩,⟨(R u49 Z2608 49),Z6264,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3572,(R Z6964 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4930 u20 20) u76 76),(R (R Z7615 u104 104) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1938 38),Z5740,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6488,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3773,(R Z7075 u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4138 u78 78),(R (R Z7202 u82 82) u88 88),(R u65 Z128 65)⟩,⟨(R Z1286 u90 90),(R (R Z5098 u78 78) u112 112),(R Z7799 u104 104),(R Z1286 u90 90)⟩,⟨(R u44 Z2198 44),(R Z6027 u122 122),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3217,Z6696,Z3217,Z3217⟩⟩,⟨⟨Z380,Z4698,(R Z7325 u104 104),Z380⟩,⟨Z1447,(R Z5265 u20 20),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6163,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3355,(R Z6838 u122 122),Z3355,Z3355⟩⟩,⟨⟨Z689,Z4847,(R (R Z7515 u88 88) u104 104),Z689⟩,⟨Z1712,Z5508,Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R Z6363 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,(R Z6991 u122 122),Z3619,Z3619⟩⟩,⟨⟨Z961,(R Z4964 u76 76),(R Z7642 u122 122),Z961⟩,⟨(R Z2027 u104 104),(R Z5828 u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u26 Z2972 26),(R Z6544 u104 104),(R u26 Z2972 26),(R u26 Z2972 26)⟩,⟨Z3832,Z7097,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R Z7125 u116 116),(R u1 Z15 1)⟩,⟨Z1075,(R (R Z5008 u76 76) u112 112),(R (R Z7672 u104 104) u122 122),Z1075⟩,⟨Z2109,Z5855,Z2109,Z2109⟩,⟨Z3068,Z6588,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z201 1),(R Z4246 u20 20),(R Z7228 u82 82),(R u1 Z201 1)⟩,⟨(R u26 Z1307 26),(R Z5170 u78 78),(R Z7842 u122 122),(R u26 Z1307 26)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6075 u104 104),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3248 127),(R Z6731 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4750 u76 76),(R Z7394 u122 122),(R u65 Z452 65)⟩,⟨Z1503,(R (R Z5308 u20 20) u112 112),Z1503,Z1503⟩,⟨(R u113 Z2529 113),(R Z6198 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3462,Z6893,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z744 79),(R Z4890 u112 112),(R (R Z7550 u88 88) u104 104),(R u79 Z744 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5659 u112 112),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R Z2800 u102 102),Z6408,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3689,(R Z7034 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,Z4041,(R Z7149 u116 116),Z35⟩,⟨Z1155,(R (R Z5043 u76 76) u112 112),(R Z7727 u116 116),Z1155⟩,⟨(R u44 Z2138 44),(R Z5887 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3127 63),Z6623,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u38 Z265 38),Z4458,(R (R Z7256 u82 82) u122 122),(R u38 Z265 38)⟩,⟨Z1376,(R Z5190 u78 78),Z1376,Z1376⟩,⟨Z2348,Z6108,Z2348,Z2348⟩,⟨Z3264,(R (R Z6757 u82 82) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z518 15),(R Z4776 u20 20),(R Z7450 u116 116),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5452,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6227 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3524,Z6922,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4914 u76 76) u78 78),(R Z7587 u122 122),(R u15 Z761 15)⟩,⟨(R u38 Z1926 38),(R Z5703 u112 112),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2855,(R Z6448 u122 122),Z2855,Z2855⟩,⟨Z3739,Z7057,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4098 u76 76),(R Z7177 u82 82),(R u65 Z70 65)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5061 u20 20) u78 78),Z7764,(R (R Z1205 u20 20) u22 22)⟩,⟨Z2155,Z5996,Z2155,Z2155⟩,⟨Z3189,(R Z6662 u116 116),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z346 79),(R Z4636 u112 112),(R (R (R Z7291 u82 82) u116 116) u122 122),(R u79 Z346 79)⟩,⟨(R u26 Z1410 26),(R Z5246 u20 20),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u38 Z2368 38),(R Z6142 u104 104),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3299 127),(R Z6817 u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4812,(R Z7499 u88 88),(R u15 Z620 15)⟩,⟨(R Z1654 u88 88),(R Z5495 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2634 113),(R Z6283 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3579,(R Z6970 u122 122),Z3579,Z3579⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4934 u20 20) u76 76),Z7628,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1942 38),(R Z5747 u112 112),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6503,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3795,(R Z7082 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z146,(R Z4166 u78 78),(R (R Z7206 u82 82) u88 88),Z146⟩,⟨(R u26 Z1291 26),(R (R Z5123 u78 78) u112 112),(R Z7812 u116 116),(R u26 Z1291 26)⟩,⟨(R Z2237 u108 108),Z6032,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3224 u122 122),(R Z6702 u116 116),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4722,(R Z7352 u122 122),(R (R Z403 u88 88) u104 104)⟩,⟨Z1467,(R (R Z5288 u20 20) u112 112),Z1467,Z1467⟩,⟨(R u44 Z2465 44),(R Z6168 u122 122),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3393,(R Z6865 u104 104),Z3393,Z3393⟩⟩,⟨⟨Z695,Z4853,(R Z7523 u88 88),Z695⟩,⟨(R u100 Z1754 100),Z5605,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2732 113),(R Z6372 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3637,(R Z6998 u116 116),Z3637,Z3637⟩⟩,⟨⟨Z969,(R Z4984 u76 76),Z7648,Z969⟩,⟨(R u38 Z2033 38),Z5835,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u26 Z2984 26),Z6556,(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z3849,(R Z7106 u122 122),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3978 u78 78),(R Z7130 u104 104),(R u65 Z21 65)⟩,⟨(R u86 Z1122 86),(R Z5030 u76 76),(R Z7684 u122 122),(R u86 Z1122 86)⟩,⟨Z2115,Z5860,Z2115,Z2115⟩,⟨(R u44 Z3087 44),Z6596,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z226 65),Z4326,(R (R Z7235 u82 82) u116 116),(R u65 Z226 65)⟩,⟨Z1341,(R Z5175 u78 78),(R (R Z7852 u116 116) u122 122),Z1341⟩,⟨Z2316,Z6087,Z2316,Z2316⟩,⟨(R u127 Z3252 127),Z6737,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4756 u78 78),(R Z7403 u88 88),(R u26 Z471 26)⟩,⟨Z1510,(R Z5312 u20 20),Z1510,Z1510⟩,⟨(R u113 Z2533 113),(R Z6203 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,Z6899,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z748 79),Z4896,(R Z7562 u88 88),(R u79 Z748 79)⟩,⟨(R u38 Z1873 38),(R Z5683 u112 112),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2814 63),Z6415,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3697,(R (R Z7039 u82 82) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4050 u76 76) u78 78),(R (R Z7155 u104 104) u116 116),(R u1 Z39 1)⟩,⟨Z1174,(R (R Z5047 u76 76) u112 112),(R Z7741 u104 104),Z1174⟩,⟨Z2143,Z5959,Z2143,Z2143⟩,⟨(R u127 Z3152 127),(R Z6632 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z300,Z4502,(R (R Z7269 u82 82) u116 116),Z300⟩,⟨Z1390,(R Z5210 u20 20),Z1390,Z1390⟩,⟨(R u38 Z2353 38),(R Z6116 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3268 63),(R Z6793 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4780 u20 20) u112 112),Z7466,(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5460 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z6232 u82 82) u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3546,(R Z6948 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4918 u76 76) u78 78),(R Z7596 u122 122),(R u15 Z765 15)⟩,⟨(R u38 Z1930 38),(R Z5728 u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2872,Z6460,Z2872,Z2872⟩,⟨Z3760,Z7064,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4110 u76 76),(R (R Z7187 u82 82) u122 122),(R u1 Z92 1)⟩,⟨Z1261,(R (R Z5068 u20 20) u78 78),(R Z7768 u122 122),Z1261⟩,⟨Z2171,Z6014,Z2171,Z2171⟩,⟨Z3197,(R Z6670 u122 122),Z3197,Z3197⟩⟩,⟨⟨Z359,(R Z4658 u112 112),(R Z7310 u88 88),Z359⟩,⟨Z1429,(R Z5255 u20 20),Z1429,Z1429⟩,⟨(R (R Z2397 u78 78) u112 112),Z6147,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3319,Z6827,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z656 79),(R Z4834 u112 112),(R Z7503 u88 88),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5500,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),(R Z6292 u122 122),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3595,(R Z6975 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R Z940 u20 20),(R Z4954 u76 76),(R Z7632 u122 122),(R Z940 u20 20)⟩,⟨Z1977,Z5751,Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R Z6530 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3810,(R Z7086 u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4178 u78 78),(R (R (R Z7212 u82 82) u88 88) u116 116),(R (R Z166 u20 20) u36 36)⟩,⟨(R u26 Z1295 26),(R (R Z5134 u78 78) u112 112),(R Z7817 u122 122),(R u26 Z1295 26)⟩,⟨(R u44 Z2243 44),Z6040,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3228 u122 122),(R (R Z6707 u116 116) u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4734 u20 20) u76 76),Z7360,(R u1 Z408 1)⟩,⟨Z1471,(R (R Z5294 u20 20) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2510 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3417,(R Z6873 u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z727 15),Z4858,(R Z7529 u88 88),(R u15 Z727 15)⟩,⟨(R Z1787 u36 36),Z5632,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6378 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3644,(R Z7009 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R Z4991 u76 76),Z7652,(R (R Z1021 u88 88) u116 116)⟩,⟨Z2040,(R Z5839 u112 112),Z2040,Z2040⟩,⟨(R u63 Z3025 63),Z6563,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3861,(R Z7111 u104 104),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R Z7117 u122 122),(R u1 Z4 1)⟩,⟨(R Z1048 u22 22),(R (R Z4998 u76 76) u112 112),(R Z7664 u116 116),(R Z1048 u22 22)⟩,⟨(R Z2055 u36 36),(R Z5847 u112 112),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3050 127),Z6571,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z179,(R Z4209 u20 20),(R Z7217 u82 82),Z179⟩,⟨(R u26 Z1300 26),(R Z5142 u78 78),(R (R Z7827 u104 104) u116 116),(R u26 Z1300 26)⟩,⟨(R u44 Z2252 44),Z6060,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3235 63),(R Z6714 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4743 u76 76),(R Z7370 u104 104),(R u65 Z437 65)⟩,⟨Z1494,(R Z5300 u20 20),Z1494,Z1494⟩,⟨(R u49 Z2517 49),(R Z6186 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3451,(R Z6884 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z734 15),Z4881,(R (R Z7538 u88 88) u122 122),(R u15 Z734 15)⟩,⟨(R u100 Z1798 100),(R Z5647 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u38 Z2767 38),(R (R Z6392 u88 88) u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3672,(R Z7018 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4018,(R Z7136 u122 122),(R u65 Z26 65)⟩,⟨Z1129,(R Z5036 u76 76),(R Z7694 u116 116),Z1129⟩,⟨Z2125,(R Z5865 u112 112),Z2125,Z2125⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6604 u104 104),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4355 u112 112),(R (R Z7245 u82 82) u116 116),(R u65 Z238 65)⟩,⟨Z1363,(R Z5181 u78 78),Z1363,Z1363⟩,⟨Z2330,Z6096,Z2330,Z2330⟩,⟨(R u127 Z3257 127),Z6746,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4765 u78 78),(R Z7422 u122 122),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u86 Z1528 86),Z5441,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2540 113),(R Z6212 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,(R Z6907 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z753 79),Z4901,Z7567,(R u79 Z753 79)⟩,⟨Z1917,Z5692,Z1917,Z1917⟩,⟨(R u127 Z2840 127),(R Z6424 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3725,(R Z7045 u82 82),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4071 u76 76),Z7168,(R u1 Z44 1)⟩,⟨Z1181,(R (R Z5052 u76 76) u112 112),(R Z7750 u104 104),Z1181⟩,⟨(R u44 Z2148 44),Z5968,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3164 127),(R (R Z6644 u104 104) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4534,(R (R Z7276 u82 82) u104 104),(R u79 Z331 79)⟩,⟨(R u26 Z1397 26),(R Z5219 u20 20),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2360,Z6131,Z2360,Z2360⟩,⟨(R u63 Z3273 63),(R Z6804 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4801,(R Z7488 u122 122),(R Z562 u76 76)⟩,⟨Z1629,(R Z5484 u112 112),Z1629,Z1629⟩,⟨(R u49 Z2596 49),Z6248,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3564,(R Z6957 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R (R Z4925 u20 20) u76 76),(R Z7611 u122 122),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R u38 Z1935 38),Z5736,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2883,(R Z6483 u116 116),Z2883,Z2883⟩,⟨Z3765,Z7071,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4122 u20 20) u78 78),(R (R Z7195 u82 82) u104 104),(R u65 Z118 65)⟩,⟨(R Z1282 u90 90),(R Z5089 u78 78),(R Z7793 u122 122),(R Z1282 u90 90)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6020 u116 116),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3211,(R Z6692 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z375,Z4682,(R (R Z7319 u88 88) u122 122),Z375⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5262 u20 20),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6158 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3327,Z6833,Z3327,Z3327⟩⟩,⟨⟨(R Z669 u78 78),Z4842,(R Z7510 u88 88),(R Z669 u78 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5505 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6346 u122 122),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3616,(R Z6981 u122 122),Z3616,Z3616⟩⟩,⟨⟨Z951,(R Z4961 u76 76),Z7639,Z951⟩,⟨Z2016,(R Z5824 u112 112),Z2016,Z2016⟩,⟨(R u113 Z2956 113),Z6539,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3829,(R Z7093 u88 88),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R Z7121 u104 104),(R u1 Z8 1)⟩,⟨(R u86 Z1057 86),(R Z5005 u76 76),(R Z7669 u104 104),(R u86 Z1057 86)⟩,⟨Z2105,Z5851,Z2105,Z2105⟩,⟨(R u127 Z3061 127),Z6579,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4234 u20 20),(R Z7225 u82 82),(R Z188 u76 76)⟩,⟨(R u26 Z1304 26),(R Z5147 u78 78),(R (R (R Z7831 u104 104) u116 116) u122 122),(R u26 Z1304 26)⟩,⟨(R u44 Z2261 44),Z6068,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3242 63),Z6721,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4747 u76 76) u112 112),(R (R Z7380 u104 104) u116 116),(R u65 Z447 65)⟩,⟨Z1499,(R Z5304 u20 20),Z1499,Z1499⟩,⟨(R u113 Z2526 113),(R Z6194 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,Z6890,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z741 15),Z4886,(R (R Z7546 u88 88) u104 104),(R u15 Z741 15)⟩,⟨(R u100 Z1848 100),Z5652,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u86 Z2792 86),(R (R Z6400 u88 88) u122 122),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3684,(R Z7031 u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4034 u112 112),(R Z7144 u122 122),(R u65 Z31 65)⟩,⟨Z1141,(R Z5040 u76 76),(R (R Z7715 u104 104) u116 116),Z1141⟩,⟨Z2134,(R Z5870 u112 112),Z2134,Z2134⟩,⟨Z3124,(R Z6619 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z249,Z4366,(R Z7253 u82 82),Z249⟩,⟨Z1370,(R (R Z5187 u78 78) u112 112),Z1370,Z1370⟩,⟨Z2344,(R Z6103 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3261 127),(R Z6753 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4771 u20 20),(R Z7443 u122 122),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1549 u78 78) u90 90),Z5448,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u49 Z2544 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,(R (R Z6914 u82 82) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z758,(R (R Z4906 u76 76) u78 78),(R Z7577 u122 122),Z758⟩,⟨(R Z1922 u102 102),(R Z5698 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),Z6442,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3733,(R Z7051 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4078 u76 76),(R Z7172 u122 122),(R u65 Z65 65)⟩,⟨Z1202,(R Z5056 u76 76),Z7757,Z1202⟩,⟨(R u44 Z2152 44),Z5990,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3177,(R (R Z6652 u104 104) u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z341 79),Z4550,(R Z7288 u82 82),(R u79 Z341 79)⟩,⟨Z1404,(R (R Z5243 u20 20) u112 112),Z1404,Z1404⟩,⟨Z2364,Z6138,Z2364,Z2364⟩,⟨(R u127 Z3294 127),Z6812,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z586,(R Z4809 u112 112),(R (R Z7494 u88 88) u104 104),Z586⟩,⟨Z1645,Z5491,Z1645,Z1645⟩,⟨(R u49 Z2610 49),(R Z6268 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3574,Z6967,Z3574,Z3574⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4931 u20 20) u76 76),(R Z7616 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1939 38),Z5741,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6490 u122 122),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3774,Z7078,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4142 u78 78),(R (R Z7203 u82 82) u88 88),(R u65 Z129 65)⟩,⟨Z1287,(R Z5099 u78 78),(R (R Z7800 u104 104) u116 116),Z1287⟩,⟨Z2229,(R Z6028 u122 122),Z2229,Z2229⟩,⟨Z3218,(R Z6698 u122 122),Z3218,Z3218⟩⟩,⟨⟨Z390,(R Z4710 u112 112),(R Z7331 u122 122),Z390⟩,⟨Z1452,(R Z5266 u20 20),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6164,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,(R Z6841 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z692,Z4848,(R (R Z7519 u88 88) u116 116),Z692⟩,⟨(R Z1736 u36 36),Z5591,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6368 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,Z6993,Z3620,Z3620⟩⟩,⟨⟨Z964,(R Z4965 u76 76),Z7644,Z964⟩,⟨(R Z2028 u104 104),(R Z5832 u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u26 Z2978 26),Z6547,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3842,(R Z7100 u104 104),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,Z7126,(R u1 Z18 1)⟩,⟨(R u86 Z1110 86),(R Z5009 u76 76),Z7676,(R u86 Z1110 86)⟩,⟨Z2110,(R Z5857 u112 112),Z2110,Z2110⟩,⟨Z3071,(R Z6590 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z213 1),(R Z4250 u20 20),(R Z7230 u82 82),(R u1 Z213 1)⟩,⟨(R u26 Z1308 26),(R Z5172 u78 78),(R Z7849 u116 116),(R u26 Z1308 26)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6076 u104 104),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3249 127),(R Z6734 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z455,(R (R Z4751 u20 20) u78 78),(R Z7395 u116 116),Z455⟩,⟨Z1504,(R (R Z5309 u20 20) u112 112),Z1504,Z1504⟩,⟨(R u113 Z2530 113),(R Z6199 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,(R Z6894 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z745 79),Z4891,(R (R (R Z7551 u88 88) u104 104) u122 122),(R u79 Z745 79)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z5660,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨Z2806,Z6410,Z2806,Z2806⟩,⟨Z3690,(R (R Z7035 u116 116) u122 122),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4042,Z7150,(R u1 Z36 1)⟩,⟨Z1167,(R Z5044 u76 76),(R Z7729 u122 122),Z1167⟩,⟨(R u44 Z2139 44),(R Z5951 u122 122),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3128 63),Z6624,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4462,(R Z7263 u82 82),(R u86 Z276 86)⟩,⟨Z1381,(R Z5191 u78 78),Z1381,Z1381⟩,⟨(R u38 Z2350 38),Z6110,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3265 63),(R (R Z6761 u82 82) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4777 u20 20),Z7451,(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5453,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6228 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3536,Z6936,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4915 u76 76) u78 78),(R Z7590 u104 104),(R u15 Z762 15)⟩,⟨(R u38 Z1927 38),(R Z5704 u112 112),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2859,Z6452,Z2859,Z2859⟩,⟨Z3756,Z7058,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,(R Z4100 u76 76),(R Z7178 u82 82),Z88⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R Z5062 u20 20) u78 78),(R Z7765 u122 122),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2156,(R Z6004 u104 104),Z2156,Z2156⟩,⟨Z3194,(R Z6663 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z349,Z4638,(R (R Z7292 u82 82) u122 122),Z349⟩,⟨Z1413,(R Z5247 u20 20),Z1413,Z1413⟩,⟨Z2380,(R Z6143 u104 104),Z2380,Z2380⟩,⟨(R Z3316 u112 112),Z6818,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z621 15),Z4827,(R (R Z7500 u88 88) u122 122),(R u15 Z621 15)⟩,⟨Z1655,Z5496,Z1655,Z1655⟩,⟨(R u113 Z2635 113),Z6288,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,Z6972,Z3589,Z3589⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z4935 u20 20) u76 76),(R Z7629 u122 122),(R (R Z887 u20 20) u22 22)⟩,⟨(R u38 Z1943 38),(R Z5748 u112 112),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6507 u104 104),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨Z3797,(R Z7083 u88 88),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4170 u78 78),(R (R Z7207 u82 82) u88 88),(R Z163 u36 36)⟩,⟨(R u26 Z1292 26),(R Z5124 u78 78),Z7813,(R u26 Z1292 26)⟩,⟨(R Z2238 u108 108),(R Z6034 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3225 u122 122),(R Z6703 u116 116),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4726,Z7354,(R (R Z404 u88 88) u104 104)⟩,⟨Z1468,(R Z5289 u20 20),Z1468,Z1468⟩,⟨(R u44 Z2466 44),(R Z6170 u82 82),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3395,(R (R Z6866 u104 104) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z696,(R Z4855 u112 112),(R (R Z7524 u88 88) u104 104),Z696⟩,⟨(R Z1763 u102 102),Z5606,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2733 113),(R (R Z6373 u88 88) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3639,Z6999,Z3639,Z3639⟩⟩,⟨⟨Z1004,(R (R Z4987 u76 76) u112 112),(R Z7649 u116 116),Z1004⟩,⟨(R u38 Z2034 38),Z5836,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2986,(R Z6558 u116 116),Z2986,Z2986⟩,⟨Z3854,Z7107,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3982 u20 20),Z7131,(R u65 Z22 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5032 u76 76) u112 112),(R Z7685 u116 116),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2116,Z5861,Z2116,Z2116⟩,⟨(R u44 Z3091 44),(R Z6598 u122 122),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z227 65),Z4346,(R Z7236 u82 82),(R u65 Z227 65)⟩,⟨Z1355,(R Z5176 u78 78),Z1355,Z1355⟩,⟨Z2318,Z6088,Z2318,Z2318⟩,⟨(R u127 Z3253 127),Z6738,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4757 u78 78),(R (R Z7404 u88 88) u104 104),(R u26 Z475 26)⟩,⟨(R u26 Z1512 26),Z5432,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2534 113),(R Z6204 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,(R Z6900 u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z749 79),Z4897,(R (R Z7563 u88 88) u122 122),(R u79 Z749 79)⟩,⟨Z1886,Z5684,Z1886,Z1886⟩,⟨(R u63 Z2815 63),Z6416,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3699,(R Z7040 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4054 u20 20) u76 76),(R Z7156 u104 104),(R u1 Z40 1)⟩,⟨(R Z1176 u88 88),(R Z5048 u76 76),Z7744,(R Z1176 u88 88)⟩,⟨Z2144,Z5960,Z2144,Z2144⟩,⟨(R u127 Z3153 127),(R Z6638 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4503,(R Z7270 u82 82),(R u15 Z308 15)⟩,⟨Z1392,(R Z5211 u20 20),Z1392,Z1392⟩,⟨(R u38 Z2356 38),Z6118,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3269 63),(R Z6794 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4781 u20 20),(R Z7467 u122 122),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5461,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),Z6236,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3547,(R Z6949 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4919 u76 76) u78 78),Z7603,(R u15 Z766 15)⟩,⟨(R u38 Z1931 38),Z5729,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2875,Z6464,Z2875,Z2875⟩,⟨Z3761,Z7066,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4111 u76 76),(R Z7189 u82 82),(R u1 Z104 1)⟩,⟨Z1273,(R (R (R Z5069 u20 20) u78 78) u112 112),(R Z7769 u104 104),Z1273⟩,⟨Z2180,Z6015,Z2180,Z2180⟩,⟨Z3199,(R Z6671 u122 122),Z3199,Z3199⟩⟩,⟨⟨Z365,(R Z4660 u112 112),(R (R Z7313 u88 88) u104 104),Z365⟩,⟨Z1438,(R Z5256 u20 20),Z1438,Z1438⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),Z6148,(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,⟨Z3320,(R Z6828 u122 122),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z657 79),Z4835,(R Z7504 u88 88),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5501,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2669 u20 20),Z6298,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3596,Z6976,Z3596,Z3596⟩⟩,⟨⟨(R Z941 u20 20),(R Z4955 u76 76),Z7633,(R Z941 u20 20)⟩,⟨Z1978,Z5752,Z1978,Z1978⟩,⟨(R u49 Z2929 49),(R Z6531 u122 122),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3813,(R Z7087 u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4182 u78 78),(R (R Z7213 u82 82) u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨(R u26 Z1296 26),(R Z5135 u78 78),(R Z7819 u104 104),(R u26 Z1296 26)⟩,⟨(R u44 Z2245 44),(R Z6046 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3229 u122 122),(R (R Z6708 u116 116) u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4736 u76 76),(R Z7361 u122 122),(R u1 Z414 1)⟩,⟨Z1478,(R Z5295 u20 20),Z1478,Z1478⟩,⟨(R u49 Z2511 49),(R (R Z6179 u82 82) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,(R Z6880 u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z728 15),Z4876,(R (R Z7530 u88 88) u122 122),(R u15 Z728 15)⟩,⟨(R Z1788 u36 36),(R Z5634 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6386 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3647,Z7012,Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4994 u76 76),(R Z7653 u104 104),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z2044 38),Z5840,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3031 63),Z6564,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3866,Z7112,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,Z7118,(R u1 Z5 1)⟩,⟨(R u86 Z1051 86),(R Z4999 u76 76),Z7665,(R u86 Z1051 86)⟩,⟨Z2083,(R Z5848 u112 112),Z2083,Z2083⟩,⟨(R u127 Z3051 127),Z6572,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4210 u20 20),(R (R Z7220 u82 82) u104 104),(R u100 Z180 100)⟩,⟨(R u26 Z1301 26),(R (R Z5144 u78 78) u112 112),(R Z7828 u104 104),(R u26 Z1301 26)⟩,⟨(R u44 Z2254 44),Z6063,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3237 63),Z6718,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4744 u76 76),Z7375,(R u65 Z440 65)⟩,⟨Z1495,(R Z5301 u20 20),Z1495,Z1495⟩,⟨(R u49 Z2522 49),(R Z6188 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3452,(R Z6887 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z735 15),Z4882,(R (R Z7539 u88 88) u104 104),(R u15 Z735 15)⟩,⟨(R u100 Z1799 100),(R Z5648 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2775 u22 22),(R Z6395 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3680,(R (R Z7019 u104 104) u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4022,Z7137,(R u65 Z28 65)⟩,⟨Z1130,(R Z5037 u76 76),(R Z7696 u122 122),Z1130⟩,⟨Z2128,Z5866,Z2128,Z2128⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6606,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4356 u112 112),(R (R Z7247 u82 82) u122 122),(R u65 Z239 65)⟩,⟨Z1364,(R (R Z5183 u78 78) u112 112),Z1364,Z1364⟩,⟨Z2339,(R Z6099 u122 122),Z2339,Z2339⟩,⟨(R u127 Z3258 127),(R Z6747 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4766 u78 78),Z7423,(R (R Z507 u76 76) u78 78)⟩,⟨Z1530,Z5442,Z1530,Z1530⟩,⟨Z2541,(R Z6218 u82 82),Z2541,Z2541⟩,⟨Z3500,(R Z6909 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z754 79),Z4902,(R Z7571 u104 104),(R u79 Z754 79)⟩,⟨(R Z1918 u102 102),(R Z5694 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),Z6426,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3726,(R (R Z7046 u82 82) u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4074 u76 76),(R Z7169 u122 122),(R u1 Z45 1)⟩,⟨Z1190,(R (R Z5053 u76 76) u112 112),(R (R Z7751 u104 104) u116 116),Z1190⟩,⟨(R u44 Z2149 44),Z5970,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3165 127),(R Z6647 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4538 u112 112),(R (R (R Z7277 u82 82) u104 104) u122 122),(R u79 Z334 79)⟩,⟨(R u26 Z1398 26),(R Z5220 u20 20),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2361,Z6134,Z2361,Z2361⟩,⟨(R u63 Z3274 63),(R (R Z6805 u88 88) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4802,(R Z7489 u88 88),(R u44 Z580 44)⟩,⟨Z1630,Z5486,Z1630,Z1630⟩,⟨(R u49 Z2597 49),Z6256,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3566,(R (R Z6958 u88 88) u122 122),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4926 u20 20) u76 76),(R Z7612 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1936 38),Z5737,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2884,(R Z6484 u116 116),Z2884,Z2884⟩,⟨Z3767,Z7072,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4123 u20 20) u78 78),(R Z7200 u82 82),(R u65 Z126 65)⟩,⟨(R Z1283 u90 90),(R Z5091 u78 78),(R Z7794 u116 116),(R Z1283 u90 90)⟩,⟨Z2189,Z6022,Z2189,Z2189⟩,⟨Z3212,Z6693,Z3212,Z3212⟩⟩,⟨⟨Z377,Z4686,Z7321,Z377⟩,⟨(R Z1445 u76 76),(R Z5263 u20 20),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6159 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3351,Z6835,Z3351,Z3351⟩⟩,⟨⟨Z676,(R Z4845 u112 112),(R (R Z7511 u88 88) u122 122),Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5506,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z6350 u88 88),Z2700,Z2700⟩,⟨Z3617,(R Z6985 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z952,(R (R Z4962 u76 76) u112 112),(R Z7640 u116 116),Z952⟩,⟨(R Z2024 u104 104),Z5825,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),Z6540,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3830,(R (R Z7094 u88 88) u122 122),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,Z7122,(R u1 Z9 1)⟩,⟨(R u86 Z1058 86),(R Z5006 u76 76),(R (R Z7670 u104 104) u116 116),(R u86 Z1058 86)⟩,⟨Z2107,Z5852,Z2107,Z2107⟩,⟨(R u127 Z3062 127),Z6580,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z194,(R (R Z4238 u20 20) u112 112),(R (R Z7226 u82 82) u122 122),Z194⟩,⟨(R u26 Z1305 26),(R (R Z5168 u78 78) u112 112),(R (R Z7832 u104 104) u122 122),(R u26 Z1305 26)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6071,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3244 63),Z6727,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4748 u76 76),(R Z7381 u104 104),(R u65 Z449 65)⟩,⟨Z1500,(R Z5305 u20 20),Z1500,Z1500⟩,⟨(R u113 Z2527 113),(R Z6195 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,Z6891,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z742 79),Z4887,(R (R Z7548 u88 88) u104 104),(R u79 Z742 79)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z5656,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u86 Z2794 86),Z6402,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3686,Z7032,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4036 u112 112),(R Z7145 u104 104),(R u65 Z32 65)⟩,⟨Z1153,(R Z5041 u76 76),(R Z7716 u104 104),Z1153⟩,⟨Z2135,(R Z5871 u112 112),Z2135,Z2135⟩,⟨(R u63 Z3125 63),(R Z6620 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u38 Z256 38),Z4426,(R (R Z7254 u82 82) u116 116),(R u38 Z256 38)⟩,⟨Z1371,(R (R Z5188 u78 78) u112 112),Z1371,Z1371⟩,⟨Z2345,(R Z6104 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3262 127),(R Z6755 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4772 u20 20),Z7445,(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1553,(R Z5450 u112 112),Z1553,Z1553⟩,⟨(R u49 Z2545 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3519,(R Z6915 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4910 u76 76) u78 78),(R Z7581 u104 104),(R u15 Z759 15)⟩,⟨Z1923,Z5700,Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R Z6446 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3735,(R (R Z7052 u82 82) u122 122),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4096 u76 76),(R (R Z7174 u82 82) u88 88),(R u65 Z66 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5058 u20 20) u78 78),(R Z7758 u122 122),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2153,Z5992,Z2153,Z2153⟩,⟨Z3182,Z6659,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z343 79),Z4630,(R (R Z7289 u82 82) u122 122),(R u79 Z343 79)⟩,⟨(R u26 Z1406 26),(R Z5244 u20 20),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u38 Z2366 38),Z6139,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3295 127),(R Z6815 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z618,Z4810,(R Z7497 u88 88),Z618⟩,⟨Z1648,Z5492,Z1648,Z1648⟩,⟨(R u113 Z2632 113),Z6272,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,(R Z6968 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4932 u20 20) u76 76),(R (R Z7617 u104 104) u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1940 38),Z5742,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6492 u122 122),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3793,Z7080,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4146 u78 78),(R (R Z7204 u82 82) u88 88),(R u65 Z130 65)⟩,⟨(R u26 Z1289 26),(R Z5100 u78 78),(R Z7801 u104 104),(R u26 Z1289 26)⟩,⟨Z2230,Z6030,Z2230,Z2230⟩,⟨Z3219,(R Z6699 u122 122),Z3219,Z3219⟩⟩,⟨⟨(R Z400 u88 88),(R Z4714 u112 112),Z7332,(R Z400 u88 88)⟩,⟨Z1464,(R Z5267 u20 20),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6166 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,(R Z6855 u122 122),Z3359,Z3359⟩⟩,⟨⟨Z693,Z4851,(R Z7520 u88 88),Z693⟩,⟨(R u100 Z1752 100),(R Z5594 u112 112),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2727 113),(R Z6370 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3632,(R Z6994 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z966,(R Z4979 u76 76),(R Z7645 u104 104),Z966⟩,⟨Z2029,(R Z5833 u112 112),Z2029,Z2029⟩,⟨(R u26 Z2981 26),Z6548,(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨Z3843,(R Z7104 u116 116),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3931,(R Z7127 u122 122),(R u65 Z19 65)⟩,⟨(R u86 Z1111 86),(R Z5010 u76 76),(R Z7677 u122 122),(R u86 Z1111 86)⟩,⟨Z2112,(R Z5858 u112 112),Z2112,Z2112⟩,⟨(R u44 Z3085 44),(R Z6591 u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z221 65),Z4318,(R (R Z7231 u82 82) u104 104),(R u65 Z221 65)⟩,⟨(R u26 Z1310 26),(R Z5173 u78 78),(R (R Z7850 u116 116) u122 122),(R u26 Z1310 26)⟩,⟨Z2295,Z6079,Z2295,Z2295⟩,⟨(R u127 Z3250 127),Z6735,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z459,(R Z4753 u78 78),(R Z7397 u122 122),Z459⟩,⟨(R u26 Z1506 26),(R Z5310 u20 20),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2531 113),(R Z6200 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,Z6895,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z746 79),Z4892,(R Z7555 u88 88),(R u79 Z746 79)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z5661,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2808 63),Z6412,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3691,(R Z7036 u122 122),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4043,(R Z7151 u122 122),(R u1 Z37 1)⟩,⟨Z1168,(R Z5045 u76 76),(R Z7730 u116 116),Z1168⟩,⟨(R u44 Z2140 44),Z5954,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3140 63),(R Z6627 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z285 86),Z4470,(R (R Z7265 u82 82) u104 104),(R u86 Z285 86)⟩,⟨Z1388,(R Z5192 u78 78),Z1388,Z1388⟩,⟨Z2351,Z6112,Z2351,Z2351⟩,⟨(R u63 Z3266 63),(R Z6762 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4778 u20 20),Z7453,(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5457,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z6230 u82 82) u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3542,(R Z6946 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4916 u76 76) u78 78),(R Z7594 u116 116),(R u15 Z763 15)⟩,⟨(R u38 Z1928 38),Z5705,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2860,Z6454,Z2860,Z2860⟩,⟨Z3758,Z7060,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4106 u76 76) u112 112),(R (R Z7181 u82 82) u104 104),(R u1 Z90 1)⟩,⟨Z1235,(R (R Z5066 u20 20) u78 78),(R Z7766 u116 116),Z1235⟩,⟨Z2167,Z6006,Z2167,Z2167⟩,⟨Z3195,(R Z6664 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z353,Z4646,(R Z7308 u88 88),Z353⟩,⟨Z1425,(R Z5251 u20 20),Z1425,Z1425⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6144 u104 104),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3317,(R Z6822 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z622 15),Z4830,(R Z7501 u88 88),(R u15 Z622 15)⟩,⟨(R Z1656 u88 88),Z5497,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2636 113),(R Z6290 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3591,Z6973,Z3591,Z3591⟩⟩,⟨⟨Z917,(R (R Z4936 u20 20) u76 76),(R Z7630 u116 116),Z917⟩,⟨(R u38 Z1944 38),(R Z5749 u112 112),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2912,Z6511,Z2912,Z2912⟩,⟨Z3799,(R Z7084 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4174 u78 78) u112 112),(R (R (R Z7208 u82 82) u88 88) u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨(R u26 Z1293 26),(R Z5127 u78 78),(R Z7815 u116 116),(R u26 Z1293 26)⟩,⟨(R Z2240 u108 108),(R Z6035 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3226 u122 122),(R Z6704 u116 116),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4730,(R Z7355 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1469,(R Z5290 u20 20),Z1469,Z1469⟩,⟨Z2478,(R Z6172 u82 82),Z2478,Z2478⟩,⟨Z3397,(R Z6867 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z697,Z4856,(R Z7527 u88 88),Z697⟩,⟨Z1765,(R Z5628 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,(R Z7000 u122 122),Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4988 u76 76),Z7650,(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2038,Z5837,Z2038,Z2038⟩,⟨Z3018,(R Z6559 u116 116),Z3018,Z3018⟩,⟨Z3858,Z7108,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,Z7133,(R u65 Z23 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5033 u76 76),(R Z7687 u122 122),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2119,Z5862,Z2119,Z2119⟩,⟨Z3093,(R Z6599 u122 122),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z232 65),Z4350,(R (R Z7237 u82 82) u122 122),(R u65 Z232 65)⟩,⟨Z1356,(R Z5177 u78 78),Z1356,Z1356⟩,⟨Z2319,(R Z6091 u116 116),Z2319,Z2319⟩,⟨(R u127 Z3254 127),Z6740,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4760 u78 78),(R Z7409 u88 88),(R u26 Z476 26)⟩,⟨(R u26 Z1513 26),Z5436,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2536 113),(R (R Z6207 u82 82) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,(R (R Z6903 u82 82) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z750 79),(R Z4898 u112 112),(R (R Z7564 u88 88) u116 116),(R u79 Z750 79)⟩,⟨Z1897,(R Z5689 u112 112),Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z6418,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3703,(R Z7041 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4061 u76 76),(R (R Z7157 u104 104) u122 122),(R u1 Z41 1)⟩,⟨(R Z1177 u88 88),(R Z5049 u76 76),(R Z7745 u116 116),(R Z1177 u88 88)⟩,⟨Z2145,(R Z5962 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3154 127),(R Z6639 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4506,(R (R Z7272 u82 82) u104 104),(R u15 Z309 15)⟩,⟨Z1393,(R Z5215 u20 20),Z1393,Z1393⟩,⟨(R u38 Z2357 38),Z6120,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3270 63),(R Z6795 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4782 u20 20),(R (R Z7471 u104 104) u116 116),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5462,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),(R Z6240 u88 88),(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨Z3551,(R Z6951 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4920 u76 76) u78 78),(R Z7604 u122 122),(R u15 Z767 15)⟩,⟨(R u38 Z1932 38),Z5730,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2878,(R Z6466 u104 104),Z2878,Z2878⟩,⟨Z3762,(R Z7067 u122 122),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4114 u76 76),(R Z7191 u82 82),(R u65 Z115 65)⟩,⟨Z1274,(R (R Z5070 u20 20) u78 78),Z7774,Z1274⟩,⟨(R (R Z2183 u108 108) u122 122),Z6016,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3200,(R Z6672 u122 122),Z3200,Z3200⟩⟩,⟨⟨Z366,Z4662,(R Z7316 u88 88),Z366⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5257 u20 20),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R (R Z2399 u78 78) u102 102),Z6154,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3324,Z6829,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z658 79),Z4836,(R (R Z7505 u88 88) u104 104),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5502,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6302,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3613,Z6978,Z3613,Z3613⟩⟩,⟨⟨Z948,(R Z4958 u76 76),Z7634,Z948⟩,⟨Z2001,Z5818,Z2001,Z2001⟩,⟨(R u49 Z2932 49),(R Z6532 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3817,(R (R Z7088 u88 88) u104 104),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z173,(R Z4186 u78 78),(R (R (R Z7214 u82 82) u88 88) u122 122),Z173⟩,⟨(R u26 Z1297 26),(R Z5136 u78 78),(R (R Z7820 u104 104) u116 116),(R u26 Z1297 26)⟩,⟨(R u44 Z2246 44),Z6050,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3232 63),(R Z6710 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4738 u76 76),Z7362,(R u1 Z415 1)⟩,⟨Z1479,(R Z5296 u20 20),Z1479,Z1479⟩,⟨(R u49 Z2514 49),(R (R Z6180 u82 82) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3432,(R Z6881 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z730 15),Z4877,(R Z7531 u88 88),(R u15 Z730 15)⟩,⟨(R Z1789 u36 36),Z5635,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6387 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3649,(R Z7013 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z1023,(R Z4995 u76 76),Z7658,Z1023⟩,⟨(R u38 Z2045 38),Z5841,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3037 63),(R Z6566 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3868,Z7114,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,Z7119,(R u1 Z6 1)⟩,⟨(R u86 Z1052 86),(R Z5000 u76 76),(R Z7666 u122 122),(R u86 Z1052 86)⟩,⟨Z2096,(R Z5849 u112 112),Z2096,Z2096⟩,⟨(R u127 Z3056 127),(R Z6576 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4211 u20 20),(R Z7223 u82 82),(R u100 Z183 100)⟩,⟨(R u26 Z1302 26),(R Z5145 u78 78),(R (R Z7829 u104 104) u122 122),(R u26 Z1302 26)⟩,⟨(R u44 Z2255 44),Z6064,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3238 63),Z6719,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4745 u76 76),(R Z7377 u104 104),(R u65 Z441 65)⟩,⟨Z1496,(R Z5302 u20 20),Z1496,Z1496⟩,⟨(R u49 Z2524 49),(R Z6190 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,Z6888,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z737 15),Z4883,(R Z7542 u88 88),(R u15 Z737 15)⟩,⟨(R u100 Z1800 100),(R Z5649 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u86 Z2783 86),(R (R Z6398 u88 88) u122 122),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3682,(R Z7020 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4026,Z7141,(R u65 Z29 65)⟩,⟨Z1132,(R (R Z5038 u76 76) u112 112),Z7708,Z1132⟩,⟨Z2131,Z5868,Z2131,Z2131⟩,⟨(R (R Z3122 u108 108) u116 116),Z6608,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z244,Z4358,(R Z7249 u82 82),Z244⟩,⟨Z1366,(R Z5185 u78 78),Z1366,Z1366⟩,⟨Z2342,(R Z6100 u122 122),Z2342,Z2342⟩,⟨(R u127 Z3259 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4767 u78 78),Z7434,(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u86 Z1535 86),Z5443,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2542 49),(R Z6219 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3501,(R (R Z6910 u82 82) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z755 79),Z4903,Z7574,(R u79 Z755 79)⟩,⟨(R Z1919 u102 102),Z5695,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),Z6428,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3729,(R Z7049 u82 82),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4075 u76 76),(R Z7170 u116 116),(R u65 Z62 65)⟩,⟨Z1191,(R Z5054 u76 76),(R Z7752 u104 104),Z1191⟩,⟨(R u44 Z2150 44),Z5978,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3166 127),(R Z6648 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4542,(R Z7281 u82 82),(R u79 Z335 79)⟩,⟨Z1400,(R Z5221 u20 20),Z1400,Z1400⟩,⟨(R u38 Z2362 38),Z6135,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3291 127),Z6809,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4806,(R Z7490 u88 88),(R u44 Z581 44)⟩,⟨Z1631,Z5489,Z1631,Z1631⟩,⟨(R u49 Z2598 49),Z6260,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3569,Z6961,Z3569,Z3569⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4929 u20 20) u76 76),(R Z7614 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1937 38),(R Z5739 u112 112),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2885,Z6486,Z2885,Z2885⟩,⟨Z3769,Z7074,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4130 u78 78),(R (R Z7201 u82 82) u122 122),(R u65 Z127 65)⟩,⟨(R Z1285 u90 90),(R Z5095 u78 78),(R Z7796 u122 122),(R Z1285 u90 90)⟩,⟨(R u44 Z2191 44),(R Z6026 u122 122),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3213,Z6695,Z3213,Z3213⟩⟩,⟨⟨Z378,(R Z4694 u112 112),Z7322,Z378⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5264 u20 20) u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6160 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,Z6837,Z3352,Z3352⟩⟩,⟨⟨Z682,Z4846,(R Z7512 u88 88),Z682⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5507,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6354 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,(R Z6989 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z960,(R Z4963 u76 76),Z7641,Z960⟩,⟨(R Z2025 u104 104),Z5826,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2961 u122 122),(R Z6543 u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨Z3831,Z7096,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3883,Z7124,(R u1 Z10 1)⟩,⟨(R u86 Z1059 86),(R Z5007 u76 76),(R Z7671 u104 104),(R u86 Z1059 86)⟩,⟨Z2108,(R Z5853 u112 112),Z2108,Z2108⟩,⟨(R u127 Z3063 127),Z6587,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4242 u20 20),(R Z7227 u82 82),(R u1 Z200 1)⟩,⟨(R u26 Z1306 26),(R Z5169 u78 78),(R Z7840 u116 116),(R u26 Z1306 26)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6072,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3247 63),(R Z6730 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4749 u76 76),(R (R Z7382 u104 104) u122 122),(R u65 Z450 65)⟩,⟨(R u26 Z1501 26),(R (R Z5307 u20 20) u112 112),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2528 113),(R Z6196 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,Z6892,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z743 79),Z4888,(R (R (R Z7549 u88 88) u104 104) u116 116),(R u79 Z743 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5657,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u86 Z2797 86),Z6404,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3688,(R Z7033 u122 122),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4038,Z7148,(R u65 Z34 65)⟩,⟨Z1154,(R Z5042 u76 76),(R (R Z7717 u104 104) u122 122),Z1154⟩,⟨Z2136,Z5872,Z2136,Z2136⟩,⟨(R u63 Z3126 63),Z6622,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4454 u112 112),(R Z7255 u82 82),(R u38 Z262 38)⟩,⟨Z1375,(R (R Z5189 u78 78) u112 112),Z1375,Z1375⟩,⟨Z2347,Z6106,Z2347,Z2347⟩,⟨(R u127 Z3263 127),(R Z6756 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z512,(R Z4773 u20 20),(R Z7446 u104 104),Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5451,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6226 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3521,(R (R Z6916 u82 82) u122 122),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4913 u76 76) u78 78),Z7584,(R u15 Z760 15)⟩,⟨(R u38 Z1925 38),(R Z5702 u112 112),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2852 127),(R Z6447 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3738,(R Z7054 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4097 u76 76),(R Z7175 u82 82),(R u65 Z68 65)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R Z5060 u20 20) u78 78),(R Z7763 u116 116),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2154,Z5994,Z2154,Z2154⟩,⟨Z3183,Z6660,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z344 79),(R Z4634 u112 112),(R (R Z7290 u82 82) u116 116),(R u79 Z344 79)⟩,⟨(R u26 Z1407 26),(R Z5245 u20 20),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2367,Z6140,Z2367,Z2367⟩,⟨(R u127 Z3297 127),Z6816,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4811,(R (R Z7498 u88 88) u116 116),(R u15 Z619 15)⟩,⟨(R Z1653 u88 88),Z5493,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2633 113),Z6280,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,Z6969,Z3578,Z3578⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4933 u20 20) u76 76) u112 112),(R Z7627 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1941 38),(R Z5743 u112 112),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6495,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3794,(R Z7081 u122 122),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z141,(R Z4158 u78 78),(R (R Z7205 u82 82) u88 88),Z141⟩,⟨(R u26 Z1290 26),(R Z5101 u78 78),(R (R Z7802 u104 104) u122 122),(R u26 Z1290 26)⟩,⟨(R Z2236 u108 108),Z6031,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3223,(R Z6700 u122 122),Z3223,Z3223⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4718 u112 112),Z7341,(R (R Z402 u88 88) u104 104)⟩,⟨Z1465,(R Z5285 u20 20),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6167 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3392,(R Z6862 u122 122),Z3392,Z3392⟩⟩,⟨⟨Z694,Z4852,(R (R Z7521 u88 88) u122 122),Z694⟩,⟨(R u100 Z1753 100),Z5596,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2731 113),(R Z6371 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3633,Z6997,Z3633,Z3633⟩⟩,⟨⟨Z967,(R Z4980 u76 76),Z7646,Z967⟩,⟨(R u38 Z2032 38),(R Z5834 u112 112),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u26 Z2983 26),Z6555,(R u26 Z2983 26),(R u26 Z2983 26)⟩,⟨Z3847,Z7105,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3974 u76 76),Z7129,(R u65 Z20 65)⟩,⟨(R u86 Z1112 86),(R Z5011 u76 76),Z7683,(R u86 Z1112 86)⟩,⟨Z2113,(R Z5859 u112 112),Z2113,Z2113⟩,⟨Z3086,(R Z6592 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z225 65),Z4322,(R Z7234 u82 82),(R u65 Z225 65)⟩,⟨(R u26 Z1311 26),(R (R Z5174 u78 78) u112 112),(R Z7851 u122 122),(R u26 Z1311 26)⟩,⟨Z2300,Z6080,Z2300,Z2300⟩,⟨(R u127 Z3251 127),Z6736,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4755 u78 78),(R Z7400 u88 88),(R u26 Z465 26)⟩,⟨(R u26 Z1507 26),(R Z5311 u20 20),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2532 113),(R Z6202 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,(R Z6898 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z747 79),(R Z4894 u112 112),(R (R Z7556 u88 88) u122 122),(R u79 Z747 79)⟩,⟨Z1871,Z5662,Z1871,Z1871⟩,⟨(R u63 Z2811 63),Z6414,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3696,(R Z7038 u82 82),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4046,(R Z7154 u104 104),(R u1 Z38 1)⟩,⟨Z1171,(R Z5046 u76 76),(R (R Z7731 u116 116) u122 122),Z1171⟩,⟨Z2142,Z5958,Z2142,Z2142⟩,⟨(R u127 Z3151 127),(R Z6628 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4498 u112 112),(R Z7268 u82 82),(R (R Z295 u78 78) u102 102)⟩,⟨Z1389,(R Z5209 u20 20),Z1389,Z1389⟩,⟨Z2352,(R Z6114 u88 88),Z2352,Z2352⟩,⟨(R u63 Z3267 63),(R (R Z6763 u82 82) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4779 u20 20),(R Z7461 u104 104),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5458,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),(R (R Z6231 u82 82) u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3545,(R Z6947 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4917 u76 76) u78 78) u112 112),Z7595,(R u15 Z764 15)⟩,⟨(R u38 Z1929 38),Z5707,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2871,Z6456,Z2871,Z2871⟩,⟨Z3759,(R Z7061 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4109 u76 76),(R Z7186 u82 82),(R u1 Z91 1)⟩,⟨(R u26 Z1236 26),(R (R Z5067 u20 20) u78 78),(R (R Z7767 u116 116) u122 122),(R u26 Z1236 26)⟩,⟨Z2169,Z6007,Z2169,Z2169⟩,⟨Z3196,Z6667,Z3196,Z3196⟩⟩,⟨⟨Z356,Z4652,(R Z7309 u88 88),Z356⟩,⟨Z1427,(R (R Z5254 u20 20) u112 112),Z1427,Z1427⟩,⟨(R (R (R Z2396 u78 78) u102 102) u112 112),Z6146,(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R (R Z2396 u78 78) u102 102) u112 112)⟩,⟨Z3318,(R Z6826 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),Z4831,(R Z7502 u88 88),(R u15 Z634 15)⟩,⟨(R Z1657 u88 88),(R Z5499 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2645 u116 116),(R Z6291 u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3593,Z6974,Z3593,Z3593⟩⟩,⟨⟨(R Z938 u20 20),(R Z4953 u76 76),(R (R Z7631 u116 116) u122 122),(R Z938 u20 20)⟩,⟨(R u38 Z1950 38),Z5750,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u49 Z2920 49),Z6519,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3800,(R Z7085 u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4176 u78 78) u112 112),(R (R Z7211 u82 82) u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨(R u26 Z1294 26),(R Z5131 u78 78),(R (R Z7816 u116 116) u122 122),(R u26 Z1294 26)⟩,⟨Z2241,(R Z6036 u82 82),Z2241,Z2241⟩,⟨Z3227,(R (R Z6706 u116 116) u122 122),Z3227,Z3227⟩⟩,⟨⟨Z406,(R (R Z4733 u76 76) u78 78),(R Z7359 u116 116),Z406⟩,⟨Z1470,(R Z5292 u20 20),Z1470,Z1470⟩,⟨(R u49 Z2509 49),(R Z6174 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3399,(R (R Z6868 u104 104) u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z726 15),Z4857,(R (R Z7528 u88 88) u116 116),(R u15 Z726 15)⟩,⟨(R Z1786 u36 36),Z5629,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),(R (R Z6376 u88 88) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3642,(R Z7008 u122 122),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4989 u76 76),(R Z7651 u122 122),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2039,Z5838,Z2039,Z2039⟩,⟨(R u63 Z3024 63),(R Z6560 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3860,Z7110,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4002,(R Z7134 u116 116),(R u65 Z24 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5034 u76 76),Z7689,(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2121,(R Z5863 u112 112),Z2121,Z2121⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6600 u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4353 u112 112),(R (R Z7241 u82 82) u104 104),(R u65 Z233 65)⟩,⟨Z1361,(R (R Z5179 u78 78) u112 112),Z1361,Z1361⟩,⟨Z2326,(R Z6092 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3255 127),(R Z6741 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4761 u78 78),Z7412,(R u26 Z478 26)⟩,⟨Z1516,(R Z5439 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2537 113),(R (R Z6208 u82 82) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,(R Z6904 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z751 79),(R Z4899 u112 112),(R (R (R Z7565 u88 88) u116 116) u122 122),(R u79 Z751 79)⟩,⟨Z1911,Z5690,Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z6420,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3704,(R Z7042 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4062 u76 76),(R Z7162 u122 122),(R u1 Z42 1)⟩,⟨(R Z1179 u88 88),(R Z5050 u76 76),Z7746,(R Z1179 u88 88)⟩,⟨Z2146,(R Z5963 u82 82),Z2146,Z2146⟩,⟨(R u127 Z3162 127),(R Z6640 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4522,(R (R Z7274 u82 82) u104 104),(R u15 Z320 15)⟩,⟨Z1394,(R Z5216 u20 20),Z1394,Z1394⟩,⟨Z2358,Z6124,Z2358,Z2358⟩,⟨(R u63 Z3271 63),(R (R Z6799 u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4783 u20 20),(R Z7472 u104 104),(R u79 Z556 79)⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨Z2594,Z6242,Z2594,Z2594⟩,⟨Z3553,(R (R Z6952 u88 88) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4922 u20 20) u76 76),(R Z7605 u104 104),(R u15 Z768 15)⟩,⟨(R u38 Z1933 38),(R Z5734 u112 112),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2880,Z6472,Z2880,Z2880⟩,⟨Z3763,(R Z7068 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4118 u76 76),(R Z7192 u82 82),(R u65 Z116 65)⟩,⟨Z1277,(R (R Z5071 u20 20) u78 78),(R Z7780 u104 104),Z1277⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6018 u116 116),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3201,(R Z6690 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z369,Z4668,(R (R Z7317 u88 88) u116 116),Z369⟩,⟨(R Z1442 u90 90),(R Z5260 u20 20),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),Z6155,(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3325,Z6831,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z659 79),Z4838,(R Z7508 u88 88),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5503 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6314,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3614,(R Z6979 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z949,(R Z4959 u76 76),Z7635,Z949⟩,⟨Z2002,(R Z5819 u112 112),Z2002,Z2002⟩,⟨(R u113 Z2953 113),Z6535,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3823,(R Z7091 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4194 u20 20),(R Z7215 u82 82),(R u100 Z174 100)⟩,⟨(R u26 Z1298 26),(R Z5137 u78 78),(R Z7821 u104 104),(R u26 Z1298 26)⟩,⟨(R u44 Z2248 44),Z6051,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3233 63),(R Z6711 u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4739 u76 76),(R Z7363 u104 104),(R u1 Z426 1)⟩,⟨Z1480,(R Z5297 u20 20),Z1480,Z1480⟩,⟨(R u49 Z2515 49),(R Z6182 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,(R (R Z6882 u116 116) u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z731 15),(R Z4879 u112 112),(R (R Z7532 u88 88) u104 104),(R u15 Z731 15)⟩,⟨(R u100 Z1796 100),(R Z5639 u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2753,(R Z6388 u88 88),Z2753,Z2753⟩,⟨Z3651,Z7014,Z3651,Z3651⟩⟩,⟨⟨(R Z1044 u22 22),(R Z4996 u76 76),(R Z7660 u104 104),(R Z1044 u22 22)⟩,⟨(R u38 Z2046 38),(R Z5843 u112 112),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3045 127),(R Z6567 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3873,(R Z7115 u116 116),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33053 ok33053)
