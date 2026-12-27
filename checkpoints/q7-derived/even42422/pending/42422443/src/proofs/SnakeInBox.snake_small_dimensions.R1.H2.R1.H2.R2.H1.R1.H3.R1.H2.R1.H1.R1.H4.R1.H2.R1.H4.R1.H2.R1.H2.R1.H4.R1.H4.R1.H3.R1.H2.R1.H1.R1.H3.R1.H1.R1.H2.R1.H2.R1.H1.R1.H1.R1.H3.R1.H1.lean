import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s37468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 8560136018197622521894) (lf 57349)) (node (lf 10805813393) (lf 136349911810076) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 127556167467044) (lf 120410416439435) (lf 120410416439435)) (node (lf 128108541542568) (lf 8117234002149041668108) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 92368641532038) (lf 113262784528408) (lf 108856349327408) (lf 92368641532038)) (node (lf 8633859947400709554314) (lf 102266795671606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133604958691475) (lf 108864470450246) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147495) (lf 1044912086612508684) (lf 8121147495) (lf 8121147495))) (node (node (lf 87970662170764) (lf 16912449603) (lf 990895284463304764) (lf 87970662170764)) (node (lf 3422855189) (lf 9150593986731289870426) (lf 3422855189) (lf 3422855189)) (node (lf 121510733373595) (lf 111057922941002) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245757) (lf 81369229721620) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51129237020685) (lf 94562832187416) (lf 945866977925742660) (lf 51129237020685)) (node (lf 499741) (lf 105012756578316) (lf 499741) (lf 499741)) (node (lf 942181) (lf 765686710691774472) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 97863783039012) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3318163) (lf 93463052156970) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1134999473396187176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315480589) (lf 1004418176765280294) (lf 7315480589) (lf 7315480589)) (node (lf 8389501029) (lf 6567788564747913576460) (lf 8389501029) (lf 8389501029))) (node (node (lf 24740957921293) (lf 927836092177694764) (lf 120952453726256) (lf 24740957921293)) (node (lf 59926672416805) (lf 981901273039798344) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327672045637) (lf 1004411581171810364) (lf 64327672045637) (lf 64327672045637)) (node (lf 1693423836756623476) (lf 747678905225494548) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1220629) (lf 8043537100045640073232) (lf 108864000065606) (lf 1220629)) (node (lf 101717107957927) (lf 105012487553032) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 120959097733212) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 1098959680724140052) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682645) (lf 589848) (lf 127550597431364) (lf 121506840682645)) (node (lf 1564859) (lf 122607895740436) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 9002812823478508863496) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 1044938474622779428) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3244397) (lf 93463857627178) (lf 1006706695)) (node (lf 26940786663461) (lf 9297978762848117375020) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405532717255) (lf 105015306240048) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 7305712370893166362636) (lf 7718199347) (lf 7718199347))) (node (node (lf 774704907278172292) (lf 13087752250) (lf 101167015788594) (lf 774704907278172292)) (node (lf 11142328842871013425166) (lf 16912449608) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 134705007206549) (lf 120952655151172) (lf 134705007206549) (lf 134705007206549)) (node (lf 17249018089) (lf 81369229557780) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838675991) (lf 954842291477479440) (lf 103359462277180) (lf 5838675991)) (node (lf 136351858475176) (lf 1044909887320743944) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733455517) (lf 666607514862911496) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958079) (lf 91264834125860) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 9297915703657241051164) (lf 9002956974950468698186) (lf 270351)) (node (lf 1630279) (lf 1044940126843371540) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 846751503984590856) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 111056043720740) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3391869) (lf 103366441533488) (lf 1122313)) (node (lf 127554691580040) (lf 117659287601196) (lf 127554691580040) (lf 127554691580040)) (node (lf 5436416017) (lf 1004406082942500914) (lf 5436416017) (lf 5436416017)) (node (lf 8389566549) (lf 945832893065232396) (lf 8389566549) (lf 8389566549))) (node (node (lf 26939175854093) (lf 981901280086278228) (lf 891810590002561074) (lf 26939175854093)) (node (lf 3288670225) (lf 136353267253326) (lf 3288670225) (lf 3288670225)) (node (lf 16711950551) (lf 945864786217418822) (lf 16711950551) (lf 16711950551)) (node (lf 16846250203) (lf 101165002424340) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 9150593946049359642640) (lf 103361341423676) (lf 1269787)) (node (lf 138001260109979) (lf 1004406080392364044) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 74771354386440) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 103358119936036) (lf 3219847) (lf 3219847))) (node (node (lf 1237135) (lf 10469572636) (lf 9003056064037875679324) (lf 1237135)) (node (lf 57729259987013) (lf 14966784036) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 945830694042075144) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 101166210220070) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 1044926379994939430) (lf 1106053)) (node (lf 303139) (lf 94569274638376) (lf 303139) (lf 303139)) (node (lf 1053955576127045770) (lf 134153237332004) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 747674506507878412) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 878301993364799516) (lf 120952453627952) (lf 2885804043)) (node (lf 26941055131685) (lf 116560447045686) (lf 26941055131685) (lf 26941055131685)) (node (lf 8929206034056162730178) (lf 12819300432) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 81367081975828) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 774698303697911824) (lf 108863999754308) (lf 5570207763)) (node (lf 7852236837) (lf 138553498501216) (lf 7852236837) (lf 7852236837)) (node (lf 8191345281055680184474) (lf 127556167467088) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 81371108769812) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127537679366701088780) (lf 11543085080) (lf 1098989367538040900) (lf 85837127537679366701088780)) (node (lf 8389107741) (lf 1099000914021089292) (lf 8389107741) (lf 8389107741)) (node (lf 843811) (lf 74771354484744) (lf 843811) (lf 843811)) (node (lf 3375389) (lf 108863999754276) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 990885382684278826) (lf 1409359877)) (node (lf 127005338443943) (lf 9298113868637915480104) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315628113) (lf 1098983323579875366) (lf 7315628113) (lf 7315628113)) (node (lf 7449960527) (lf 765688909715030028) (lf 7449960527) (lf 7449960527))) (node (node (lf 80999653353768227677749252) (lf 11544059948) (lf 990907372917112880) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 981902372551442504) (lf 33538124849165) (lf 33538124849165)) (node (lf 12544200348022960848916) (lf 1098983325056270396) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905775554793) (lf 7748380189865518874644) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5704491029) (lf 774698305577123856) (lf 111063023321162) (lf 5704491029)) (node (lf 135802102669479) (lf 860280996443275272) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 127556167499880) (lf 53332555767837) (lf 53332555767837)) (node (lf 14093889000144529899614) (lf 8560280123490093989908) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 103914386137229) (lf 981901273039798296) (lf 909835983628353606) (lf 103914386137229)) (node (lf 175930450870304) (lf 81370236354580) (lf 175930450870304) (lf 175930450870304)) (node (lf 8929278100447367282850) (lf 909828288926007304) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 111055641018404) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3277173) (lf 891806191956049962) (lf 2617434119)) (node (lf 57727649128487) (lf 954857684640268332) (lf 57727649128487) (lf 57727649128487)) (node (lf 1071978770998051014) (lf 14965833776) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 909828289194442764) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 117660831105096) (lf 846774591044419634) (lf 5301985295)) (node (lf 131403384971407) (lf 116562057658446) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248573974) (lf 127558314950724) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445854497302812360888) (lf 81371108605972) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282159239) (lf 113259361976336) (lf 103361341325372) (lf 12282159239)) (node (lf 33539064487979) (lf 1099000913752653832) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 7305577260705321746440) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 93461709930532) (lf 8658067577) (lf 8658067577))) (node (node (lf 778267) (lf 8264916049926136627228) (lf 1044950569250865232) (lf 778267)) (node (lf 98531217785703672605851654) (lf 122605479493652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 945830694041976840) (lf 7047274567) (lf 7047274567)) (node (lf 3391803) (lf 120952453726244) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 115461069619248) (lf 40133852274697)) (node (lf 1400875) (lf 136350985551916) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 97862910869554) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 891789697402585100) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44533509398537) (lf 1008923977362178134) (lf 97863783284786) (lf 44533509398537)) (node (lf 102816619585683) (lf 119860995244116) (lf 102816619585683) (lf 102816619585683)) (node (lf 136354475983060) (lf 108864469827654) (lf 136354475983060) (lf 136354475983060)) (node (lf 2072701) (lf 945857086750343188) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 774704900767711256) (lf 990895279363031100) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 891789698409218060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 1044909887320260616) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 5369102372) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627507527822) (lf 8043708243428550230044) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259986953) (lf 6375899172) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 1098953083654373384) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342661) (lf 91266713255974) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 909818389563260966) (lf 1597573)) (node (lf 1368227) (lf 837761894499958824) (lf 1368227) (lf 1368227)) (node (lf 6241787979) (lf 860285396503117862) (lf 6241787979) (lf 6241787979)) (node (lf 16040943819) (lf 846753699786424332) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 963877533110681628) (lf 108857020432432) (lf 11476770955)) (node (lf 33538124898341) (lf 12482838586) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206034056095482002) (lf 127556168122472) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 81368424153108) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 9663873040) (lf 120958627840068) (lf 12013707411)) (node (lf 1387172460931465252) (lf 12819300447) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 1810525) (lf 14966161488) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 9002902902068126203924) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736230924) (lf 100060390408216) (lf 7248412740) (lf 85837127663781805736230924)) (node (lf 103916399599773) (lf 747678908379611156) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990885) (lf 1044909887320358920) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 127555697704996) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 828760199379959850) (lf 4630618117)) (node (lf 100617059360903) (lf 119858042454056) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241689613) (lf 860285396771553322) (lf 6241689613) (lf 6241689613)) (node (lf 16040911055) (lf 76970377740300) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720901) (lf 13087653934) (lf 120953527566384) (lf 86321394720901)) (node (lf 103915460059277) (lf 1135024762163740744) (lf 103915460059277) (lf 103915460059277)) (node (lf 16443416787) (lf 122608834625604) (lf 16443416787) (lf 16443416787)) (node (lf 136905775456441) (lf 765693305882492948) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85771907383428) (lf 8264916043329066860560) (lf 134152767570000) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 105012487815176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 134153237332076) (lf 8389369941) (lf 8389369941)) (node (lf 2105535) (lf 9003056024455457079316) (lf 2105535) (lf 2105535))) (node (node (lf 6936696433977169445004) (lf 14630469656) (lf 1098987168514834502) (lf 6936696433977169445004)) (node (lf 581699) (lf 1004413777510744084) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1044936277747367944) (lf 7047258181) (lf 7047258181)) (node (lf 3326251) (lf 127550328700964) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 1098971775352274986) (lf 11208302727)) (node (lf 57727112224777) (lf 1116987273641525292) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 120959097602096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 101164465881100) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 589891) (lf 846774593728774194) (lf 13892722831)) (node (lf 1071961176664260750) (lf 117661569302606) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650887) (lf 134153237332036) (lf 16577650887) (lf 16577650887)) (node (lf 8389615675) (lf 801722102096216084) (lf 8389615675) (lf 8389615675))) (node (node (lf 13745439023113) (lf 9298113855443775946768) (lf 8560181066288524214332) (lf 13745439023113)) (node (lf 103916399648939) (lf 105012755988492) (lf 103916399648939) (lf 103916399648939)) (node (lf 9298167940976811344028) (lf 8559955857719852957704) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1056889) (lf 891806189405683748) (lf 1056889) (lf 1056889))) (node (node (lf 1319067) (lf 100066027552796) (lf 120953527566416) (lf 1319067)) (node (lf 118211393151111) (lf 122606686879780) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 1098953083654275080) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 990907372917112868) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760605869319544422404) (lf 878287698908119056) (lf 103358656905264) (lf 79791760605869319544422404)) (node (lf 102816082665643) (lf 11677532206) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438002440724053245970) (lf 105015306715186) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461525) (lf 8117477196528920117260) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 82209907429036952849072140) (lf 1117012567442522202) (lf 1044932977333436466) (lf 82209907429036952849072140)) (node (lf 837769598262853778) (lf 136353669906516) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 1099000917913403462) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 846758098370002964) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 1008892084880637976) (lf 909835981346619460) (lf 14698127515)) (node (lf 499771) (lf 76972189941772) (lf 499771) (lf 499771)) (node (lf 12987084341976450695200) (lf 828753600028393480) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293453) (lf 134148203610148) (lf 3293453) (lf 3293453))) (node (node (lf 270365) (lf 116558702215196) (lf 270365) (lf 270365)) (node (lf 57729796874249) (lf 111063492804644) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 1044909887589253128) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342663) (lf 801731998506172454) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 9002956955159259398182) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 954855485617012776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7315480645) (lf 122606687125542) (lf 7315480645) (lf 7315480645)) (node (lf 15772246187) (lf 76971182948364) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 1116999920441557020) (lf 111056043720752) (lf 11476885643)) (node (lf 59927477723179) (lf 963883575726948424) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995624981) (lf 134153237889140) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 990873288056274964) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 85771570872336) (lf 909835988728627270) (lf 12013756563)) (node (lf 1499191) (lf 12818677855) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 115455969452114) (lf 6241869909) (lf 6241869909)) (node (lf 1056891) (lf 9002920916466635718676) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186381) (lf 116553870278680) (lf 115455969345604) (lf 103914386186381)) (node (lf 103916332482716) (lf 81370236190740) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990887) (lf 801715505026449416) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 891816085010481188) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 101166478917674) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 95669054717996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523139655) (lf 1004411579963850794) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 1044912086343614476) (lf 1990771) (lf 1990771))) (node (node (lf 6346382602072256233604) (lf 981891933365026870) (lf 134148204101680) (lf 6346382602072256233604)) (node (lf 103365704237196) (lf 15033172040) (lf 103365704237196) (lf 103365704237196)) (node (lf 134704470319253) (lf 12818448452) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303956283577) (lf 846758097833033748) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 954848892909928580) (lf 100065222246416) (lf 127555697737832) (lf 954848892909928580)) (node (lf 136901614297257) (lf 909832137216704520) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890978005) (lf 630578719186059272) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023663) (lf 101166210138148) (lf 2023663) (lf 2023663))) (node (node (lf 8117414155484147122316) (lf 16912449560) (lf 990902974870585418) (lf 8117414155484147122316)) (node (lf 1663171) (lf 945860935041040404) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 7305757404690416893960) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 990900775847247908) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3539321) (lf 97861903990832) (lf 11208417415)) (node (lf 128104447402121) (lf 8043735273822407524396) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 134155384815664) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867123) (lf 8117414146134136815628) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706439) (lf 954876383787122766) (lf 1044932977064706098) (lf 13892706439)) (node (lf 3288719401) (lf 9150566958536455831630) (lf 3288719401) (lf 3288719401)) (node (lf 118211661586583) (lf 1004413780866187334) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 8560090972305744085012) (lf 16980599003) (lf 16980599003))) (node (node (lf 1261025489527685140) (lf 9298122862643030704144) (lf 909830486070214716) (lf 1261025489527685140)) (node (lf 138001394393259) (lf 105012756086796) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 74770012209160) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 1044928579017981988) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269911) (lf 954848888547246108) (lf 134148204101712) (lf 1269911)) (node (lf 1035941177349128326) (lf 105015306240036) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911015) (lf 891787500258377736) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 1098999263142838308) (lf 3506497) (lf 3506497)))) (node (node (node (lf 756683911430455428) (lf 13087408144) (lf 990895278289027120) (lf 756683911430455428)) (node (lf 102816082649227) (lf 119858445107246) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092925651) (lf 122608164470844) (lf 133605092925651) (lf 133605092925651)) (node (lf 1117027414004498644) (lf 1044912086343876620) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88520417976457) (lf 1117015865977405536) (lf 891816092660973628) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 123159664394326) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 1004423676739420234) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 846758101054357524) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111115) (lf 954855485616750616) (lf 1044943972181000260) (lf 14698111115)) (node (lf 4094124061) (lf 1004423672578670604) (lf 4094124061) (lf 4094124061)) (node (lf 15101304993) (lf 747672312182259720) (lf 15101304993) (lf 15101304993)) (node (lf 3490065) (lf 891810587452260388) (lf 3490065) (lf 3490065))) (node (node (lf 6509830169) (lf 119857237147676) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 14965932068) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 666609715228344332) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408207) (lf 891813892429758502) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 846767996659007526) (lf 155653)) (node (lf 15100813469) (lf 138548935098396) (lf 15100813469) (lf 15100813469)) (node (lf 129206509461643) (lf 12818677796) (lf 129206509461643) (lf 129206509461643)) (node (lf 1117020816129425576) (lf 8559955859918876213260) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 92368641532036) (lf 119859854393368) (lf 111055641018416) (lf 92368641532036)) (node (lf 8633913990596238000266) (lf 954863182198407222) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605361377491) (lf 108863999959110) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 1098955282677858316) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970662170760) (lf 16913031292) (lf 1044938479991849020) (lf 87970662170760)) (node (lf 7852154917) (lf 136354072559706) (lf 7852154917) (lf 7852154917)) (node (lf 138003407855819) (lf 122609103372362) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067049149) (lf 945837291111743508) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569877) (lf 954857684640038936) (lf 990902974870536260) (lf 51131384569877)) (node (lf 1024061) (lf 76973062479884) (lf 1024061) (lf 1024061)) (node (lf 876647) (lf 801715503818473480) (lf 876647) (lf 876647)) (node (lf 3473689) (lf 1098976173398310948) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1597587) (lf 3375457) (lf 891806189405732906) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 113260972589096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241787973) (lf 1004423674323501094) (lf 6241787973) (lf 6241787973)) (node (lf 8389500973) (lf 747674511205515276) (lf 8389500973) (lf 8389500973))) (node (node (lf 1946296333) (lf 981879287706239020) (lf 127550328799280) (lf 1946296333)) (node (lf 33538393350157) (lf 1008922871206674504) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132995510293) (lf 103360469008444) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693419988264583272) (lf 747678906567671828) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1946361877) (lf 92368640737296) (lf 1098987173078532166) (lf 1946361877)) (node (lf 101717107957911) (lf 122604673597448) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 120953527591004) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 8117513229723985657876) (lf 1007711) (lf 1007711))) (node (node (lf 103914654638221) (lf 963883575726948376) (lf 1099005860212703300) (lf 103914654638221)) (node (lf 1564855) (lf 860290892853379092) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 846777894142705672) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 103361341259812) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1044928579018194986) (lf 1543577607)) (node (lf 22542605918217) (lf 7822257251347178405932) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 12819300400) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 8560090967907697573900) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907479523460) (lf 113262784528456) (lf 990893085037396018) (lf 774704907479523460)) (node (lf 11142328842320922066958) (lf 7896161339924160348238) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1098999269653364884) (lf 122610311200836) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303956185273) (lf 945837291111579668) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838921751) (lf 963849490866438160) (lf 945859281344299068) (lf 5838921751)) (node (lf 136351858475176) (lf 105012488142856) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766813) (lf 6567707497755597504520) (lf 139103053766813) (lf 139103053766813)) (node (lf 1827007) (lf 1044926379994693668) (lf 1827007) (lf 1827007))) (node (node (lf 778273) (lf 6862963500321660567580) (lf 990902975944425546) (lf 778273)) (node (lf 47834058006599) (lf 1044916484390510612) (lf 47834058006599) (lf 47834058006599)) (node (lf 16376463589) (lf 891787497708224520) (lf 16376463589) (lf 16376463589)) (node (lf 3506487) (lf 990902974870536228) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 12348588080) (lf 13745036271623)) (node (lf 1044936279962468488) (lf 119858310889516) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510223377) (lf 105015306387506) (lf 6510223377) (lf 6510223377)) (node (lf 112434676557187077582389332) (lf 990868890010025996) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 26939175854089) (lf 14228676692) (lf 9002902918560800620594) (lf 26939175854089)) (node (lf 11215841098488869093392) (lf 138552290541646) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711950549) (lf 1004418178912763974) (lf 16711950549) (lf 16711950549)) (node (lf 16846250171) (lf 891813891221798932) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 136349106503696) (lf 1098981670956695612) (lf 3959660571)) (node (lf 138001260044443) (lf 105012756250636) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843423) (lf 891787497707962376) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 4563796004) (lf 3285391) (lf 3285391))) (node (node (lf 1826967) (lf 1134992876326420508) (lf 1098999263142969436) (lf 1826967)) (node (lf 40136939708425) (lf 105015977410596) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 990866690986868744) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 91264028901414) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3293523) (lf 1098969576328691750) (lf 1138821)) (node (lf 319523) (lf 9297933724652820332584) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 134155384815652) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742795) (lf 765688905285795852) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 107212853280796) (lf 127550328700976) (lf 5033517067)) (node (lf 33538393350187) (lf 119858981978166) (lf 33538393350187) (lf 33538393350187)) (node (lf 8043744303020015894674) (lf 12348809296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 801722100888141844) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 954842291477086224) (lf 111063023042628) (lf 5570453523)) (node (lf 7852236821) (lf 138555109113976) (lf 7852236821) (lf 7852236821)) (node (lf 9224371956933029675162) (lf 127550328922192) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664395965) (lf 1098959680724041748) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280084) (lf 1116987273641295896) (lf 115454224498756) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 105013292859412) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 891787497708060680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 12348686372) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 1044928579018031146) (lf 2483101701)) (node (lf 100616656707719) (lf 8043744278822639026216) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241787917) (lf 1099000915765919782) (lf 6241787917) (lf 6241787917)) (node (lf 7449731119) (lf 801717702841729036) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720907) (lf 11543273516) (lf 115455969345584) (lf 86321394720907)) (node (lf 59927477723173) (lf 1008923970718318664) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544308438262509879316) (lf 1099000917242314812) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130805) (lf 9002758786880050085908) (lf 16712130805) (lf 16712130805))) (node (node (lf 83418980732527781374738436) (lf 7600833256674315042832) (lf 120958627840080) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 860285394489851912) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 127550597431391) (lf 8389402717) (lf 8389402717)) (node (lf 2105595) (lf 990873289130475540) (lf 2105595) (lf 2105595))) (node (node (lf 121506572181645) (lf 14227767320) (lf 990900775847329862) (lf 121506572181645)) (node (lf 1441222253529661472) (lf 122605479165972) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 1876069) (lf 101164197216264) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 5369266212) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 1044928579018293290) (lf 4765048839)) (node (lf 57727112241161) (lf 981879282807144492) (lf 57727112241161) (lf 57727112241161)) (node (lf 999912930287337614) (lf 122608834625584) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 101164465651724) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 123156241842248) (lf 846774591849726002) (lf 9731956875)) (node (lf 131403384938639) (lf 9298113889528636407886) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134471) (lf 12818677828) (lf 14430134471) (lf 14430134471)) (node (lf 8389615731) (lf 1098959680723877908) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429642887) (lf 7896161305839299887120) (lf 1098981670956597308) (lf 14429642887)) (node (lf 11585104750433446281258) (lf 860268902083624972) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 139103053717661) (lf 7453151213295266594824) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067553) (lf 101166478606372) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 94568469331996) (lf 115455969345616) (lf 188431)) (node (lf 98531217821732469624815622) (lf 1098983322371915796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 990866690986770440) (lf 7047274535) (lf 7047274535)) (node (lf 3440955) (lf 127550328799268) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 127555697705008) (lf 40134926016521)) (node (lf 32438747504683) (lf 138550008840236) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618231379) (lf 990896933328093234) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 891789699281633292) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 82208726765350394861289480) (lf 14362894422) (lf 1098976173398556722) (lf 82208726765350394861289480)) (node (lf 133603213631667) (lf 9150566961834990714964) (lf 133603213631667) (lf 133603213631667)) (node (lf 16644751572) (lf 108858899685446) (lf 16644751572) (lf 16644751572)) (node (lf 68727732084845) (lf 990893083024130068) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361555) (lf 819740897712504856) (lf 9003002003250161090620) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 1004411577950584844) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 74774038741000) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 120952453464100) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 113260167282716) (lf 1318945) (lf 1318945)) (node (lf 57729796874309) (lf 14965833764) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 9002956938666584981512) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162439) (lf 1098969576328527910) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 8560199068592405823526) (lf 1138823)) (node (lf 1400995) (lf 8043618178033072422952) (lf 1400995) (lf 1400995)) (node (lf 7315529803) (lf 1004400584578973734) (lf 7315529803) (lf 7315529803)) (node (lf 16040943787) (lf 76970377641996) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 981891931620196380) (lf 990900775847247920) (lf 13624254603)) (node (lf 24741897609229) (lf 116560715481146) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 127555697705055) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 891794094777729044) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 7822122127965194256400) (lf 127555697705028) (lf 14161191059)) (node (lf 1387172460931465236) (lf 12818571332) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 6510321755) (lf 134148203995216) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609606779068) (lf 909808493958610964) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 86322065875085) (lf 12214255640) (lf 134148203872324) (lf 86322065875085)) (node (lf 139100906021037) (lf 1004393986301149204) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876163) (lf 74774038839304) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 12348915748) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 801734196724121642) (lf 2483200005)) (node (lf 127005875364007) (lf 123156577386536) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315431437) (lf 105015709876266) (lf 7315431437) (lf 7315431437)) (node (lf 16040911023) (lf 909804095509233676) (lf 16040911023) (lf 16040911023))) (node (node (lf 95117487743109) (lf 107214598111286) (lf 1098999263142838320) (lf 95117487743109)) (node (lf 103365704237196) (lf 1008926169741606984) (lf 103365704237196) (lf 103365704237196)) (node (lf 14295916693) (lf 111063492804676) (lf 14295916693) (lf 14295916693)) (node (lf 16712130745) (lf 765693307761541140) (lf 16712130745) (lf 16712130745))) (node (node (lf 954848892909928580) (lf 94567664025616) (lf 1098993770148298834) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 74773166587912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 134148204101727) (lf 6241820701) (lf 6241820701)) (node (lf 2056439) (lf 1098959680724369428) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 15033171992) (lf 9003002008747719229510) (lf 8117288054694580748428)) (node (lf 614467) (lf 105013293219860) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 101164197445640) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 7248314404) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 101167015542832) (lf 13355786375)) (node (lf 57727649128457) (lf 1135001672419442732) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465225) (lf 127550328922160) (lf 5436465225) (lf 5436465225)) (node (lf 16309182643) (lf 1098979473544347660) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 1597512) (lf 9002857882564526833714) (lf 11745222795)) (node (lf 1071961176664227982) (lf 9150548944137946316878) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430036119) (lf 134148203995204) (lf 14430036119) (lf 14430036119)) (node (lf 8255135803) (lf 7305712375291212873748) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143619751945) (lf 8265105194513416765456) (lf 891816087560699964) (lf 18143619751945)) (node (lf 103916399648923) (lf 122604942032908) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520860) (lf 9002677715489687502856) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056865) (lf 909820588183601188) (lf 1056865) (lf 1056865))) (node (node (lf 1319063) (lf 837755297430192156) (lf 1098999263142838352) (lf 1319063)) (node (lf 127007486173319) (lf 105014769303588) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638257863) (lf 891787498379329544) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 1098993765584617508) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760605869320014209028) (lf 954870333050617872) (lf 891816085010481200) (lf 79791760605869320014209028)) (node (lf 96218878664843) (lf 113261375242286) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438020455122562727954) (lf 122607492759602) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9298276040563618513108) (lf 909804097791148044) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 82209907429036952849072136) (lf 15033172003) (lf 9003056040948131495986) (lf 82209907429036952849072136)) (node (lf 1089973376620322978) (lf 138552693194836) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 111057050402890) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 7453331363877431509012) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 10469212184) (lf 108857020432452) (lf 12550627475)) (node (lf 4094124077) (lf 945832893937762316) (lf 4094124077) (lf 4094124077)) (node (lf 106390194929471084095471648) (lf 6936723444023752441864) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375377) (lf 101167015542820) (lf 3375377) (lf 3375377))) (node (node (lf 6509830173) (lf 9298113862040845713436) (lf 6509830173) (lf 6509830173)) (node (lf 12101532530700077023300) (lf 122609103093796) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 108807751456828358694338600) (lf 9003056017858387312648) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424585) (lf 8560090982201348735014) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 801734195516145706) (lf 1204363)) (node (lf 1368103) (lf 981877083783888936) (lf 1368103) (lf 1368103)) (node (lf 5033730061) (lf 1004411579695415334) (lf 5033730061) (lf 5033730061)) (node (lf 1126030764498567338) (lf 1044912086343516172) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13624369291) (lf 1135014318951071772) (lf 990902974870536240) (lf 13624369291)) (node (lf 59926403964941) (lf 1008919572671742024) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158341) (lf 134155385372788) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 1044916484390027284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 6346436645261274316816) (lf 108863999836230) (lf 14161240211)) (node (lf 1396146124410372118) (lf 860264503768612872) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 68725718605909) (lf 122609640243282) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056887) (lf 990873288056635412) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230797) (lf 117653516124184) (lf 1098993765584617540) (lf 121506572230797)) (node (lf 138551150198956) (lf 860285395295158292) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892547) (lf 801715505831755784) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 909830483788398628) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 101166479147050) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 819749695013699628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465414) (lf 105014769844266) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255348851) (lf 76973062094860) (lf 8255348851) (lf 8255348851))) (node (node (lf 702640716170477700) (lf 1008913531129298998) (lf 846777896961278002) (lf 702640716170477700)) (node (lf 12617883788) (lf 1117015860944044104) (lf 12617883788) (lf 12617883788)) (node (lf 16443482325) (lf 6375997508) (lf 16443482325) (lf 16443482325)) (node (lf 16712114409) (lf 81368424251412) (lf 16712114409) (lf 16712114409))) (node (node (lf 116558702747780) (lf 837748700360425488) (lf 134152767570028) (lf 116558702747780)) (node (lf 12416630952) (lf 74773166686216) (lf 12416630952) (lf 12416630952)) (node (lf 139103322218715) (lf 630578719991365640) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 846767993437601828) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615890572) (lf 756690504137375772) (lf 1044946171204337738) (lf 8117414157133615890572)) (node (lf 1728707) (lf 1004418175557320724) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 846751502105542664) (lf 7852564549) (lf 7852564549)) (node (lf 3424565) (lf 1044943972181000228) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 1044932977064558640) (lf 13355901063)) (node (lf 128105521160329) (lf 8265096202707324796972) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523123217) (lf 105015709941810) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867093) (lf 846753703007846412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892968591) (lf 963883583041880142) (lf 97863783186482) (lf 13892968591)) (node (lf 3288719377) (lf 123159127523406) (lf 3288719377) (lf 3288719377)) (node (lf 9076798001593970114710) (lf 108864469598278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 801722104780570644) (lf 16980598971) (lf 16980598971))) (node (node (lf 1261021641035644936) (lf 8265123208911926280208) (lf 945859281344397372) (lf 1261021641035644936)) (node (lf 138001394393243) (lf 860285394758287372) (lf 138001394393243) (lf 138001394393243)) (node (lf 794719) (lf 801715503818375176) (lf 794719) (lf 794719)) (node (lf 141304157634784) (lf 93465736462372) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1269903) (lf 963856087936204828) (lf 9003002015344788996178) (lf 1269903)) (node (lf 1035945575395639430) (lf 122607492284452) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 9002902895471056437256) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 127550597431332) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79174032212100) (lf 107212852920344) (lf 1044938474622779440) (lf 79174032212100)) (node (lf 129205167055019) (lf 123156980039726) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211795902611) (lf 12819300420) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135041812513980628) (lf 76973062357004) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 720655664502898824) (lf 1135030262339436640) (lf 909830491170488380) (lf 720655664502898824)) (node (lf 4094058533) (lf 136353804124246) (lf 4094058533) (lf 4094058533)) (node (lf 121510733439179) (lf 1044946171204460618) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 9002857866071852417044) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698373275) (lf 981877083783626776) (lf 108858899480644) (lf 14698373275)) (node (lf 8389107771) (lf 1044940126306500620) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564941984) (lf 765686708007419912) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326229) (lf 97861903990820) (lf 3326229) (lf 3326229))) (node (node (lf 270353) (lf 9298140883638609985564) (lf 270353) (lf 270353)) (node (lf 6107553867) (lf 115461539381284) (lf 6107553867) (lf 6107553867)) (node (lf 136904835899561) (lf 7453151215494289850380) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440975) (lf 101166210482214) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 90119) (lf 3162451) (lf 91264834371622) (lf 90119)) (node (lf 15100813457) (lf 774711499716657192) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173398212802) (lf 7248535588) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136355080093864) (lf 666609717912698892) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1138699) (lf 1335320) (lf 5369266224) (lf 1138699)) (node (lf 8633913991695749628042) (lf 963870381587365942) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 122608835559494) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 747678904554389524) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662154376) (lf 702640708586242064) (lf 103366441926716) (lf 87970662154376)) (node (lf 7852154901) (lf 138553095848026) (lf 7852154901) (lf 7852154901)) (node (lf 120410684874907) (lf 115455096930384) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 990873288056537108) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569869) (lf 981879282806915096) (lf 1044946171204288580) (lf 51131384569869)) (node (lf 4094009373) (lf 122604942622732) (lf 4094009373) (lf 4094009373)) (node (lf 942183) (lf 101164196954120) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 103366441533476) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 93463857463338) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 8043735271623384268840) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315529797) (lf 1044957720237375526) (lf 7315529797) (lf 7315529797)) (node (lf 13429788191944845590572) (lf 765688905688498188) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3020038157) (lf 1008900885470511148) (lf 7248412720) (lf 3020038157)) (node (lf 59927477755949) (lf 14227767368) (lf 59927477755949) (lf 59927477755949)) (node (lf 64327672045589) (lf 105015977803836) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693423836756623464) (lf 7453232284685629177876) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 46731190542357) (lf 9297915697060171284496) (lf 111063023091786) (lf 46731190542357)) (node (lf 135802102669491) (lf 747672311309844488) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321749) (lf 122610311331932) (lf 6510321749) (lf 6510321749)) (node (lf 974959) (lf 8560235087493820203028) (lf 974959) (lf 974959))) (node (node (lf 121506840682637) (lf 981897974504865816) (lf 134148204101700) (lf 121506840682637)) (node (lf 1564847) (lf 1004406080929234964) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 101164197117960) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 1098981670956531748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 93465736675370) (lf 2617319431)) (node (lf 57727112241189) (lf 102266124582956) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717199) (lf 14966784048) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 101164465553420) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 116559171977288) (lf 101167016017970) (lf 3154255887)) (node (lf 96218744414351) (lf 8043735292514105196622) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 127556167467076) (lf 1761367) (lf 1761367)) (node (lf 17249018041) (lf 990873288056373268) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282159251) (lf 9664266256) (lf 990895278289092668) (lf 12282159251)) (node (lf 16644513960) (lf 74774039224328) (lf 16644513960) (lf 16644513960)) (node (lf 139103322218709) (lf 828743704423596040) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445859000902036996286) (lf 91266713174052) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 774704902646890524) (lf 9003002010946742485066) (lf 221207)) (node (lf 98531217821735768226848834) (lf 105013293449236) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 909801896486141960) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 1044946171204288548) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13745036271621) (lf 3441021) (lf 108863999754288) (lf 13745036271621)) (node (lf 1044936279962468488) (lf 123156845821996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750363153) (lf 891817741525762098) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028083) (lf 76973062258700) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 26939175837705) (lf 1117009268907638868) (lf 990889780731052082) (lf 26939175837705)) (node (lf 1466419) (lf 117661971955796) (lf 1466419) (lf 1466419)) (node (lf 136354475983060) (lf 1004423676470984774) (lf 136354475983060) (lf 136354475983060)) (node (lf 16846119099) (lf 909828289731313684) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 138548129792016) (lf 9002956967253887303740) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 76972189843468) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 74772159692808) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 108856349163556) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 7822347314543632957468) (lf 1564815) (lf 1564815)) (node (lf 57729796874311) (lf 122608163455012) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755017) (lf 1044909887320621064) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260741) (lf 91264834207782) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 891803991053746214) (lf 1204357)) (node (lf 352291) (lf 95668786282536) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 1004396186532397094) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 76969035464716) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 927848736091652124) (lf 7248314416) (lf 9597722763)) (node (lf 26941055131661) (lf 123157516910646) (lf 26941055131661) (lf 26941055131661)) (node (lf 8929188018558074372242) (lf 115461540216914) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130775) (lf 101165002162196) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 981863889643962384) (lf 12348686404) (lf 10134659219)) (node (lf 7852040213) (lf 105012488036360) (lf 7852040213) (lf 7852040213)) (node (lf 9224371956933029609626) (lf 12818677840) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975708) (lf 891794095449096212) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280076) (lf 1135001672419213336) (lf 120952453726276) (lf 85837127663781805736280076)) (node (lf 8389107757) (lf 122605478903828) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 74772159791112) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 115461069619236) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 93465736511530) (lf 4630585349)) (node (lf 127005875314855) (lf 117659019165736) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315529741) (lf 105014769352746) (lf 7315529741) (lf 7315529741)) (node (lf 16040943823) (lf 101164465389580) (lf 16040943823) (lf 16040943823))) (node (node (lf 95117487743115) (lf 13087637548) (lf 1098993765584617520) (lf 95117487743115)) (node (lf 59926403915789) (lf 14362001480) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262509764628) (lf 108864469516356) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905775554745) (lf 765693303735009300) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 117108525670547) (lf 7822194185559232315408) (lf 127555697705040) (lf 117108525670547)) (node (lf 135801968418983) (lf 105015709597704) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 127558314983528) (lf 6510321693) (lf 6510321693)) (node (lf 2105591) (lf 9003001981259928535060) (lf 2105591) (lf 2105591))) (node (node (lf 121508719730837) (lf 14362001432) (lf 1044943972181082182) (lf 121508719730837)) (node (lf 175930450772000) (lf 1004411578487455764) (lf 175930450772000) (lf 175930450772000)) (node (lf 7315726437) (lf 945857085945036808) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 115454224400420) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 93465736773674) (lf 9597689991)) (node (lf 26940786647049) (lf 1008900880974020652) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071978770998050958) (lf 6375997488) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 990893082487259148) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 589859) (lf 8117414167024857743410) (lf 9731956871)) (node (lf 855780147877691534) (lf 8043744299713359953998) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650899) (lf 7248535620) (lf 16577650899) (lf 16577650899)) (node (lf 8389615723) (lf 828760197903564820) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429905047) (lf 8043735258429244735504) (lf 891816085681651772) (lf 14429905047)) (node (lf 11585104750433446281242) (lf 666609717040283660) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1135030266232520916) (lf 666607517010395144) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056893) (lf 846770192460890148) (lf 1056893) (lf 1056893))) (node (node (lf 778263) (lf 95667980976156) (lf 1098993765584617552) (lf 778263)) (node (lf 98531217821735768159698950) (lf 1099000914557960212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 1044909887320522760) (lf 6912794663) (lf 6912794663)) (node (lf 3506491) (lf 7248412708) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 12348915760) (lf 40134926082057)) (node (lf 90068884478223274941366282) (lf 100067235512366) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020456222141603906) (lf 990889780932476978) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028053) (lf 909804095912099852) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907356971112272592904) (lf 1117010368419266646) (lf 8560280139982768406578) (lf 82209907356971112272592904)) (node (lf 133602945163411) (lf 123159530176596) (lf 133602945163411) (lf 133602945163411)) (node (lf 16644833494) (lf 122608834936902) (lf 16644833494) (lf 16644833494)) (node (lf 68727329366109) (lf 101165002752020) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 85766739034136) (lf 1044938474891575356) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 909832137485139980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695248) (lf 1098953083654012936) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326217) (lf 127550328537124) (lf 3326217) (lf 3326217))) (node (node (lf 2214830105) (lf 8043735265026314502172) (lf 2214830105) (lf 2214830105)) (node (lf 44535120437257) (lf 108864469516324) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757368004680) (lf 8560280116893024223240) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211591) (lf 828760199111524390) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 909818391442309158) (lf 1204359)) (node (lf 1466531) (lf 102265856147496) (lf 1466531) (lf 1466531)) (node (lf 5436432397) (lf 105015709843494) (lf 5436432397) (lf 5436432397)) (node (lf 16846250187) (lf 891789696731217932) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 10940022812) (lf 1044943972181000240) (lf 11476787339)) (node (lf 59926403964965) (lf 123157785346106) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995625029) (lf 12819300460) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 81369229459476) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 7895909104260166680592) (lf 12348915780) (lf 12013723795)) (node (lf 1387172460260261908) (lf 115461539487826) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 68725987057755) (lf 1044950569250971730) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054572732) (lf 8117477200926966628372) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103914386186389) (lf 954865381221548056) (lf 990907372917112900) (lf 103914386186389)) (node (lf 139100906021021) (lf 860280997248581652) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 1098953083654111240) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 134152767569956) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 801734197529428010) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 136350717116456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315628045) (lf 860290894329774122) (lf 7315628045) (lf 7315628045)) (node (lf 16040714415) (lf 76971183046668) (lf 16040714415) (lf 16040714415))) (node (node (lf 95118293082253) (lf 927848737836482614) (lf 127550597431344) (lf 95118293082253)) (node (lf 12617883818) (lf 14630469704) (lf 12617883818) (lf 12617883818)) (node (lf 134705007206611) (lf 111057050353732) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303956283625) (lf 801722100888240148) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 116558702747794) (lf 95667175669776) (lf 120958627971164) (lf 116558702747794)) (node (lf 9076653869361651826838) (lf 891817738707189768) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 134155384815724) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 91262686642212) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615939732) (lf 1117015860944044056) (lf 1044943972449714246) (lf 8117414157133615939732)) (node (lf 680003) (lf 81370236452884) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1098979473275912200) (lf 7852630117) (lf 7852630117)) (node (lf 3178801) (lf 134148203773988) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208351879) (lf 3473785) (lf 846774590507466800) (lf 11208351879)) (node (lf 101716168335497) (lf 8265069181109560524844) (lf 101716168335497) (lf 101716168335497)) (node (lf 6510223439) (lf 12818677808) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 846753700323491852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 136350381572168) (lf 891810587452407858) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 9298122896727891165262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650839) (lf 134155384815684) (lf 16577650839) (lf 16577650839)) (node (lf 16980599027) (lf 7453286327881157722132) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330320810210796666888) (lf 117657408552976) (lf 909830484191166524) (lf 10330320810210796666888)) (node (lf 138001394393267) (lf 1004393985764278284) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135028616763703452) (lf 747672307484622856) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050873) (lf 93463857414180) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319055) (lf 102265050841116) (lf 127550597431376) (lf 1319055)) (node (lf 1035945575865442498) (lf 122606955348004) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257831) (lf 8117459179931387346952) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 1044956066809085988) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92918464454791) (lf 1008895936393117712) (lf 909830483788398640) (lf 92918464454791)) (node (lf 129204361732267) (lf 116559910174766) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222074355730) (lf 1098983324385181746) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 945832893065330700) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 82209907429036952849055752) (lf 15033720928) (lf 1098976173398786098) (lf 82209907429036952849055752)) (node (lf 1089971177395601554) (lf 8265123247394833252438) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278171) (lf 945866978798223434) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419804) (lf 846758099175309332) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 774711497837576216) (lf 945864778902454340) (lf 14698111123)) (node (lf 4094124061) (lf 990896930777956364) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450596896) (lf 747672310303211528) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440913) (lf 846774590507466788) (lf 3440913) (lf 3440913))) (node (node (lf 2214797329) (lf 117658213859356) (lf 2214797329) (lf 2214797329)) (node (lf 12101424440460528091144) (lf 12818448420) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13282196222757367775272) (lf 666609713886167052) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457353) (lf 801732000385220646) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 101166478655530) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 1008898681950765096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7315628107) (lf 1004413778718703654) (lf 7315628107) (lf 7315628107)) (node (lf 8389501035) (lf 76973061996556) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624500363) (lf 11275624488) (lf 111057922768944) (lf 13624500363)) (node (lf 33538393350181) (lf 13825065032) (lf 33538393350181) (lf 33538393350181)) (node (lf 46734814781461) (lf 105015977476156) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 81371108507668) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 756683907067609104) (lf 945864785747656774) (lf 14161436819)) (node (lf 1396180759362289686) (lf 666607518017028104) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 51133398294557) (lf 1099000918718709842) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 1044916484390387732) (lf 1056879) (lf 1056879))) (node (node (lf 88521223348365) (lf 119852807815192) (lf 120953527566404) (lf 88521223348365)) (node (lf 138551150198940) (lf 1004400583371014164) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892515) (lf 8117369107938839773192) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 103359462211620) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 1098979475557613610) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 8264961094718503436332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 122606955888682) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 1098955282677366796) (lf 7852679251) (lf 7852679251))) (node (node (lf 774698310208405636) (lf 13087719478) (lf 101167015690290) (lf 774698310208405636)) (node (lf 1433647) (lf 1135030259721961544) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 14965932100) (lf 14832803989) (lf 14832803989)) (node (lf 136905641238713) (lf 891794094777827348) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1237015) (lf 7822257235954015617040) (lf 891816085010546748) (lf 1237015)) (node (lf 136351858475176) (lf 945860934235734024) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890977949) (lf 630578721870413832) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 91264028819492) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 7822176177757792567324) (lf 111057922818122) (lf 270363)) (node (lf 5704851525) (lf 990896931314827284) (lf 5704851525) (lf 5704851525)) (node (lf 7852564517) (lf 8117414143935113560072) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 108858899480612) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 97863783039024) (lf 13356032135)) (node (lf 101166412513416) (lf 116559775957036) (lf 101166412513416) (lf 101166412513416)) (node (lf 53331750412305) (lf 122607895986226) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389599349) (lf 909804095509397516) (lf 8389599349) (lf 8389599349))) (node (node (lf 7600842263877932630150) (lf 13825761358) (lf 1098976173398458418) (lf 7600842263877932630150)) (node (lf 3288703017) (lf 9150593980134220103758) (lf 3288703017) (lf 3288703017)) (node (lf 15101255893) (lf 108858027147334) (lf 15101255893) (lf 15101255893)) (node (lf 16846315739) (lf 9002812830075578630164) (lf 16846315739) (lf 16846315739))) (node (node (lf 1261025489527685128) (lf 119856431841296) (lf 990895278289190972) (lf 1261025489527685128)) (node (lf 102816351084699) (lf 105015709630476) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 101164196855816) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 97859890708516) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 981870486714122268) (lf 9003056058540317540434) (lf 1564827)) (node (lf 8486466157489704943750) (lf 12819300388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 909801896888844296) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 1099005860212703268) (lf 3547567) (lf 3547567)))) (node (node (node (lf 756683911430455428) (lf 94568939094040) (lf 103361341259824) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 136351119769646) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605361361107) (lf 12348809284) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982748884) (lf 9002956940865608237068) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 720655664502898824) (lf 16644595832) (lf 103366441697340) (lf 720655664502898824)) (node (lf 4094058517) (lf 138552827412566) (lf 4094058517) (lf 4094058517)) (node (lf 138003542139091) (lf 1044957722653294666) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 891794094777991188) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 11274616856) (lf 1098987168514752580) (lf 1286173)) (node (lf 68723570860061) (lf 1044912086343999500) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 765686708812726280) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 990889780730806308) (lf 3375385) (lf 3375385))) (node (node (lf 6509830161) (lf 123155772080156) (lf 6509830161) (lf 6509830161)) (node (lf 7181295691) (lf 122609640030244) (lf 7181295691) (lf 7181295691)) (node (lf 136355080093924) (lf 666609716033650700) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457359) (lf 1044936279760633894) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195219) (lf 945847186716393510) (lf 77978150488493595035746308)) (node (lf 123156108116112) (lf 7822194198753371848744) (lf 123156108116112) (lf 123156108116112)) (node (lf 981897982089117834) (lf 14966161444) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355080077480) (lf 9002677717688710758412) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 2885787659) (lf 1597464) (lf 115454224400432) (lf 2885787659)) (node (lf 1417261) (lf 12214403126) (lf 1417261) (lf 1417261)) (node (lf 133605092909203) (lf 122609103994954) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 765693303332306964) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 756683904919994384) (lf 1098981675520393276) (lf 1204243)) (node (lf 4093943829) (lf 136354475212896) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956933029675210) (lf 120952655151184) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719037) (lf 1044916484390289428) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85835946946058649289785356) (lf 1008900880973791256) (lf 111057922768964) (lf 85835946946058649289785356)) (node (lf 8389107757) (lf 1098983321835044876) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 846751500763267080) (lf 843843) (lf 843843)) (node (lf 3522841) (lf 12348588068) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1089541) (lf 3440993) (lf 945849385739485226) (lf 1089541)) (node (lf 96218610196615) (lf 116559507521576) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436383245) (lf 122606687453222) (lf 5436383245) (lf 5436383245)) (node (lf 1957999) (lf 6936741460621285212172) (lf 1957999) (lf 1957999))) (node (node (lf 3020136461) (lf 11543085091) (lf 134148203872304) (lf 3020136461)) (node (lf 59926672416781) (lf 1117009263874179144) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135043605) (lf 103361341546556) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693423836756607080) (lf 747678907372978196) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 5704458261) (lf 6862963493724590800912) (lf 990902981044699210) (lf 5704458261)) (node (lf 101717107859607) (lf 1004393985495842824) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 1098999268176199772) (lf 68725987057749) (lf 68725987057749)) (node (lf 974943) (lf 9002956945263654748180) (lf 974943) (lf 974943))) (node (node (lf 121508719763613) (lf 13825064984) (lf 909835981749305414) (lf 121508719763613)) (node (lf 175925887369248) (lf 105013293121556) (lf 175925887369248) (lf 175925887369248)) (node (lf 1990819) (lf 891813890416492552) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 108856349327396) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 891806190077001770) (lf 4764803079)) (node (lf 26940786663433) (lf 927836086473392172) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532684431) (lf 12818350128) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 891813890684928012) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 117658683621448) (lf 1098979476094484530) (lf 5301739535)) (node (lf 131403384971431) (lf 8265096221399022469198) (lf 131403384971431) (lf 131403384971431)) (node (lf 12617996332616565440534) (lf 127550328922180) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712016057) (lf 1044916484390125588) (lf 16712016057) (lf 16712016057))) (node (node (lf 14429642899) (lf 8265069165716397735952) (lf 1044938474622844988) (lf 14429642899)) (node (lf 1531963) (lf 122604674187272) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 666607516205088776) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105473) (lf 1098969576328445988) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 7822194192156302082076) (lf 1044946171472969802) (lf 221199)) (node (lf 98530627489893313900199942) (lf 81371108990996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986815079) (lf 74772159954952) (lf 7986815079) (lf 7986815079)) (node (lf 3359035) (lf 111057922768932) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 12348686384) (lf 22541666230281)) (node (lf 127555698237576) (lf 9298167914032467279916) (lf 127555698237576) (lf 127555698237576)) (node (lf 12396644407632502259728) (lf 1004411580500721714) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136905641320661) (lf 1098955282677530636) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 44533509398541) (lf 981902379597906006) (lf 1044932977064804402) (lf 44533509398541)) (node (lf 3959873587) (lf 8265123246295321624660) (lf 3959873587) (lf 3959873587)) (node (lf 15034138836) (lf 1044943972181205062) (lf 15034138836) (lf 15034138836)) (node (lf 9298289549712696230074) (lf 101165002522644) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959644171) (lf 756690501989793816) (lf 8560280145480326545468) (lf 3959644171)) (node (lf 9224227824150620029098) (lf 122604942295052) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 990866690986508296) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 111055640854564) (lf 3178761) (lf 3178761))) (node (node (lf 1826959) (lf 7896134290838605381660) (lf 1826959) (lf 1826959)) (node (lf 44535120453641) (lf 12818350116) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500754985) (lf 74774039101448) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293509) (lf 1044926379994775590) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 8560181054193896308774) (lf 1335429)) (node (lf 417827) (lf 100066832859176) (lf 417827) (lf 417827)) (node (lf 5436432453) (lf 122606686961702) (lf 5436432453) (lf 5436432453)) (node (lf 7181262891) (lf 101164465291276) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403029131) (lf 954870333855924252) (lf 134148203774000) (lf 10403029131)) (node (lf 59926672416811) (lf 138550679928886) (lf 59926672416811) (lf 59926672416811)) (node (lf 8929206032956583854226) (lf 120959098355804) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130743) (lf 846758097832935444) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1008885487810838544) (lf 115461069619268) (lf 10403094675)) (node (lf 1387141673934684180) (lf 105012756471820) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 9224371956382669815962) (lf 7248535632) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975676) (lf 8560181044298291658772) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663780156267462668) (lf 11677319192) (lf 127550328799300) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 860278798225293332) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 990866690986606600) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 120958627840036) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 1098971775351783466) (lf 2483134469)) (node (lf 127004935774343) (lf 8265123222106065813544) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315628101) (lf 122606955397162) (lf 7315628101) (lf 7315628101)) (node (lf 16040943791) (lf 846753699786522636) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049483) (lf 11678277678) (lf 1044956066809086000) (lf 95118293049483)) (node (lf 59927477723149) (lf 1117010363385823304) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832804051) (lf 108858027065412) (lf 14832804051) (lf 14832804051)) (node (lf 16712130793) (lf 765693305077186580) (lf 16712130793) (lf 16712130793))) (node (node (lf 117108525670533) (lf 8043555114444149587984) (lf 12348915792) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 101164197339144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 1099005865245966440) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 1044916484659019796) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730829) (lf 1008926169741606936) (lf 108858899562566) (lf 121508719730829)) (node (lf 565315) (lf 909808494965243924) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 990893082218823688) (lf 7852597349) (lf 7852597349)) (node (lf 3195179) (lf 120952453627940) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10134560903) (lf 3375481) (lf 1044928579286925354) (lf 10134560903)) (node (lf 57727649128485) (lf 11543314476) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071978770998018190) (lf 115455096930352) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 1044936278015803404) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745239183) (lf 1335368) (lf 8560136024794692288562) (lf 11745239183)) (node (lf 1071961176664260774) (lf 8265105228598277226574) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134423) (lf 14966161476) (lf 14430134423) (lf 14430134423)) (node (lf 8389615707) (lf 6936777493816350752788) (lf 8389615707) (lf 8389615707))) (node (node (lf 963870385950048390) (lf 116557896908816) (lf 8117459208518689669180) (lf 963870385950048390)) (node (lf 11585104750433446215706) (lf 1004384090159480844) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1008927827197329564) (lf 7748299118475156291592) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658034785) (lf 93463052107812) (lf 8658034785) (lf 8658034785))) (node (node (lf 10551960966120767406094) (lf 7822239228152575868956) (lf 1044956066809086032) (lf 10551960966120767406094)) (node (lf 127008023109831) (lf 105014500835364) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 74774039003144) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 134148203872292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 134152767569968) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 102266258800686) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102157552558725185994768402) (lf 1044940128856637490) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641205973) (lf 7748542315054057996300) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 82209907429028706310520840) (lf 14631329882) (lf 9003001997752602951730) (lf 82209907429028706310520840)) (node (lf 133603213598867) (lf 9298167936022699835476) (lf 133603213598867) (lf 133603213598867)) (node (lf 16644833492) (lf 1098987173548294214) (lf 16644833492) (lf 16644833492)) (node (lf 68727329366077) (lf 1098979474081218580) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 954848888546885656) (lf 1098981670956924988) (lf 12550643867)) (node (lf 1548349) (lf 909804096918732812) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600452128) (lf 747672308155727880) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178765) (lf 7248150564) (lf 3178765) (lf 3178765))) (node (node (lf 2214830097) (lf 8265096193911231774748) (lf 2214830097) (lf 2214830097)) (node (lf 57729259970569) (lf 122608834625572) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004648) (lf 9003001974662858768392) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293511) (lf 801731997700866086) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1044926379995037734) (lf 1335431)) (node (lf 3020234789) (lf 927833887450136616) (lf 3020234789) (lf 3020234789)) (node (lf 6241738821) (lf 122607895887910) (lf 6241738821) (lf 6241738821)) (node (lf 16846250155) (lf 909804095509135372) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 13087506460) (lf 1098987168514752560) (lf 13624270987)) (node (lf 33538124898317) (lf 954876376337989704) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327672045651) (lf 14966784108) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 945837291111481364) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 8043483056850111528976) (lf 134152767569988) (lf 14161207443)) (node (lf 1387172460931350548) (lf 127556167467103) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 53332555816989) (lf 115461539594322) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609204125884) (lf 909808495837659156) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121506572230805) (lf 12482723864) (lf 1044950569250865220) (lf 121506572230805)) (node (lf 139100905906333) (lf 105013292957716) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925351) (lf 828760197098258440) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 103358656905252) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 8560090984400371990570) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 138549740404776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1695823) (lf 105014769516586) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 990868890009862156) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 95118293049477) (lf 963877534855512118) (lf 1099005860212703280) (lf 95118293049477)) (node (lf 11611226252) (lf 1117012562409111624) (lf 11611226252) (lf 11611226252)) (node (lf 121510330785941) (lf 122609103093828) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249018101) (lf 101165002260500) (lf 17249018101) (lf 17249018101))) (node (node (lf 116558232961156) (lf 819734301850910736) (lf 1098999267706437724) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 1004411577682149384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 630578717038575624) (lf 8389369885) (lf 8389369885)) (node (lf 2056383) (lf 801731996492808228) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939724) (lf 16643981336) (lf 9003056051943247773766) (lf 8117414157133615939724)) (node (lf 1630403) (lf 122605479264276) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 846751501300236296) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 108857020432420) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355835527) (lf 3506553) (lf 97861098684464) (lf 13355835527)) (node (lf 128105521160359) (lf 113261241024556) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436465169) (lf 134153237332016) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 846753701128798220) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 138549404860488) (lf 97861904138290) (lf 11745222791)) (node (lf 3288719405) (lf 8265123242996786741326) (lf 3288719405) (lf 3288719405)) (node (lf 135804116164807) (lf 909835989198389318) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 801722102901522452) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330320810210796666888) (lf 9150548910053085855760) (lf 8117477222917199183932) (lf 10330320810210796666888)) (node (lf 103916399583387) (lf 860280996711710732) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266232471708) (lf 765686706262540296) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050849) (lf 990885382684229668) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564833) (lf 9297996768450533867548) (lf 1099005860212703312) (lf 1564833)) (node (lf 963883583311200390) (lf 12818186276) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911047) (lf 8560181037701221892104) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 120953527566372) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92918464454789) (lf 10939924496) (lf 103359462211632) (lf 92918464454789)) (node (lf 102815948431499) (lf 117659421818926) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410953392339) (lf 1099000916571226162) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863572) (lf 990868890010124300) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 79724190736521) (lf 15033983072) (lf 103366441599036) (lf 79724190736521)) (node (lf 1089973376418857106) (lf 119861129461846) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357961242) (lf 990902975072010314) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 8560136008302017871892) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627467) (lf 92363808899096) (lf 990900775847247940) (lf 12550627467)) (node (lf 8389107771) (lf 990868890211549196) (lf 8389107771) (lf 8389107771)) (node (lf 17248821469) (lf 8560036922513145774088) (lf 17248821469) (lf 17248821469)) (node (lf 3457297) (lf 97861098684452) (lf 3457297) (lf 3457297))) (node (node (lf 270361) (lf 8265123215508996046876) (lf 270361) (lf 270361)) (node (lf 12101532530700077023240) (lf 6375997476) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13282196222757233557544) (lf 6567707499954620760076) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3359055) (lf 101166210383910) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597579) (lf 3490139) (lf 846770192460939306) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 11274879016) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6241738765) (lf 91265841102886) (lf 6241738765) (lf 6241738765)) (node (lf 7315742765) (lf 1098955282677268492) (lf 7315742765) (lf 7315742765))) (node (node (lf 1155085) (lf 13087604776) (lf 1098989367538040880) (lf 1155085)) (node (lf 26941055082509) (lf 963886874261880904) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327135158293) (lf 103360468910140) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 1098959680723779604) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7748434236364146507923) (lf 7822176171160722800656) (lf 1044943977549987910) (lf 7748434236364146507923)) (node (lf 1396180759362191382) (lf 1004384089891045384) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 8389369947) (lf 1044956066809110620) (lf 8389369947) (lf 8389369947)) (node (lf 1056863) (lf 81371108868116) (lf 1056863) (lf 1056863))) (node (node (lf 103914654638229) (lf 123151745351704) (lf 1098999263142838340) (lf 103914654638229)) (node (lf 138551150084252) (lf 105015709696020) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990891) (lf 8560090965708674318344) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 990895278289027108) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3178861) (lf 846770195682263082) (lf 1105927)) (node (lf 1384489) (lf 100067101294636) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 1098983323848310826) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 828760197366693900) (lf 7852679219) (lf 7852679219))) (node (node (lf 774704907479523466) (lf 12483584058) (lf 891813893235064882) (lf 774704907479523466)) (node (lf 26941189349415) (lf 16643981384) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416725) (lf 115455096930372) (lf 16443416725) (lf 16443416725)) (node (lf 16712114361) (lf 909808493555744788) (lf 16712114361) (lf 16712114361))) (node (node (lf 3691192343) (lf 102264245534736) (lf 909830483788464188) (lf 3691192343)) (node (lf 16644513974) (lf 990896930509520904) (lf 16644513974) (lf 16644513974)) (node (lf 139103053766869) (lf 666607514057605128) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958111) (lf 909818389160312868) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 92369446043676) (lf 1098989367538090058) (lf 270359)) (node (lf 97926681115941660810297348) (lf 990873288258060308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 8560136001704948105224) (lf 6778560549) (lf 6778560549)) (node (lf 3408183) (lf 1098987168514752548) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 1098976173398310960) (lf 7305658333200028598407)) (node (lf 127555698237606) (lf 9298113870836938735660) (lf 127555698237606) (lf 127555698237606)) (node (lf 6510223433) (lf 860290894866645042) (lf 6510223433) (lf 6510223433)) (node (lf 8121131093) (lf 76971183210508) (lf 8121131093) (lf 8121131093))) (node (node (lf 1187857) (lf 13826023502) (lf 8117459203021131530290) (lf 1187857)) (node (lf 3288702993) (lf 9298167932724164952142) (lf 3288702993) (lf 3288702993)) (node (lf 16711868629) (lf 122608834707526) (lf 16711868629) (lf 16711868629)) (node (lf 16846315707) (lf 846777894948012052) (lf 16846315707) (lf 16846315707))) (node (node (lf 1261025489527668744) (lf 123154966773776) (lf 1044938474622943292) (lf 1261025489527668744)) (node (lf 138001260109995) (lf 122607895674892) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 846751500763168776) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 12348424228) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 1008892084880998428) (lf 1098993765584830546) (lf 1826971)) (node (lf 44535120453701) (lf 12348809252) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 909801898767892488) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 134148204101668) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92368171745412) (lf 13086818328) (lf 1098981670956531760) (lf 92368171745412)) (node (lf 8633913991695816810658) (lf 138550143057966) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 120410819158163) (lf 14966784068) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023543) (lf 990868891083964428) (lf 2023543) (lf 2023543))) (node (node (lf 79724123619464) (lf 16912449571) (lf 945859288189517884) (lf 79724123619464)) (node (lf 7852236851) (lf 123159932829786) (lf 7852236851) (lf 7852236851)) (node (lf 138003542139083) (lf 111063493083210) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 909808493555908628) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537050976269) (lf 1134999473395925016) (lf 111056043720772) (lf 33537050976269)) (node (lf 499757) (lf 1044957718492545036) (lf 499757) (lf 499757)) (node (lf 876645) (lf 8560054936911655288840) (lf 876645) (lf 876645)) (node (lf 3408153) (lf 1044932977064558628) (lf 3408153) (lf 3408153))) (node (node (lf 794657) (lf 9298167905236374257692) (lf 794657) (lf 794657)) (node (lf 129207314800843) (lf 120959097602084) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020816129425576) (lf 7748299120674179547148) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490127) (lf 1098979475289178150) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p37468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3aa67548eaaa60b12f409a53038bba175436442cb8e8a0b2c0f4530180ba177c1ee52ff842a1b6c36a82f8a5fb035c0698024877f0ebc1df50798ab61d4c2b8417f9d8a41e40bf8e36a3f705dc8fd50078ea614a409292f125224bea246c3bb09193aa697e8ea9094e401a97ec49f09363a8a97dc1f106ea058c0c55195893e46528cbc4a7093e465a97cc17925ef032c0f447918fba1e42975c1ff25d54bd613d83669d333a647d68e9109323eba2bac55b0ae94bce413885190a62142978c55b03e614a42b845ff8baa17fa03cc051007601e28edcf2d233e12748ed50198e5a1ccc386448d8ca61232755ceab2032127480552ef979a347424e8cd4a2cb3bec8b2849d22954bb68478ecb093a42b2246c11d09194bae2ad87530ae249c41d552e9877218642d4436987420da23d8c7cf0f614b9e089848ea5cb4b6c96f52e38ace158c27452e18e5e1c4a96fc05104754b762b2856709114b6e2ee85d90e894b661388366855f0a941578e0ca5af0eec089848c9fa31b6c1b44e999fa23a5c24a8e989fa3128c24e8fd0a5ab0eec246483d907a1dae410876aa5a700ec03f52d1866a052403f52cf876e174c1ec5189a2fa462421c9192858308442ea8236818b0314160436b87420daa966c3a10db60daa965c16f036d4b2630c809d050538a63a4865d0df1389e10080b502010b4e1d282d285330a647128e27051e396a712d1e9051638a214cce251c5e0a6471d52c78b6217ca962c2cf258318cc31785a884df0834043826e9ce339c49608e63083239fa960ce712582105c73252c387de16c41df52c1883a39c67398e71085e397295fc3a10c8a19241b652bd883e106c8ce408b841a022c13747e790421f9a95dc6bf06894ae638592b7897619da3bdc7cf0ef54ad62cb85990dcd4ace2c785910dcd48662ef9218a56304a40c5444d8ac6034422652af819e0402956c38707554aae3a683a88e2f02d4057871700aa0092954d28f0eaa1d12361c3b70ad2159c1ee46b1840a4a32082c6b10d861d1207fc10503aa03fa07ec0d101f94a9e95385bd0b724692953cfb30b6a3ed2952d2a5232216ec8ec52a58b6a16dc8c952a3823a12423b4c7690fc14a861db805701b60f7294fc32124314a76012921f05da0cca94dc093080d4a662b39221004a05ac0f452978fa21ece43587b2a52b3a241218ea0a527156c2b98189252320943c5c8630f154a3e36b86d50b514a360678102a5173da47f282431b19030e3088636817f02fc00580c28473084411c52898126102290cc21124314a1e8528419213139b67369191250245fa736ce6d0836106473d4e6da37a10cc73652858c2a1024202801d0dba16a26eecdc71bce10646ee40f1838e03c2941c6d90a861c4a940c4210832397a915c56901b648aa93fc093081549f636e847d0a1549ee2a183970e2934ee6e38de7086634ea93cd279232210c473d5279885e10d472f52779cee4744219918ca4eb033c07f52738ab607fc937857324e31f64415c82d105549be0ff83aca4db00f47a98024a4d71b4c0b4834ca4d315941d086e50e89499e33687108377194c08e82f4837306e40e881baa4cb173402583caa4c7090c930d1ff24bf01bc92ec79b0ed321743b4525b835e030292cc2870181495e408886b0ef9495612891fea4a71d7c3ef5251849e0a248ff483f8b1620fc42d8830a49f0d5c0f447e38fc621064268840a49b068c07c80b8a4971a640a68332843300c410682930b7e0862924c6a90d6a1d12923c15d248b1a94921c785105a215a920c4bf026948fe0ea81d305a61ce419a523d827e1a1418f86a50f7a21ac427413b8db2142a09ac13b001a04d269bcd3705420a7c69e4d379a6e0a9c6b54083812202e2040c0830012020291dc5fd24731abc91bc6c10e8948c61dc9230a46b175412b832700b208ea919cf53026148c630c809d081148be2d486370c8a1d12916c5830be13d4e087810d03d11e8e7a987a2a45718d42265229874a0b428f6c5690c6a114238bc193033a02bc0f4810d23d91c5638a872b0e2d47b610880bb004a064c0ce91eca41b085490647ab8ad211323b2c7650f551fbe3d487eb90421fba3afc75f0fd53d4e42d8838901318343058f528f5b216c3d647638ec6202241dc5c907911d863b0883a8fdb1d843f647a590ba1e92913c5c11f690b361d282cc8f5f1e9442e87aea44b216c3d1522390521dde4228776a443051c0a58024a43f05240a28024a43b1b640b8850aa437031416d80f2a433017411d521782220bd233ec07500ee009233bc67d0b2219da90ad2131c4a0ab4816521385420a7c1448e289e9338347b7829b1e91387e7ef8f71054e387a908c2ad054238f2907c42f1bc54836088864905e9482e0e981d9036d48260b681710815481e90391290866442a903c42108364452902c3b9240a4564219913ea40b108420d9148a40707540ed81b69cb3396472d843122d13966219842f1cb14806190833ea3ff082410c51fd84221664175823ca3f71cc4395827706d547e6398872b02de0da28fbc8b105b621e28f9d1f323ee0bfc1848f72a3ef3e5417d90c6a3eb3d7c184906ea3e73e1485d8303220d251e4a391f19572118c4a2494788be11842298946a3df01548f6c05903d147ae01e8138a3d30abc15282991c49479e14c82a505563d228f2c1ff0751) (ReplayFast.packedGroup 6 0x4f763c087d507594f6e30c87aaa7b3016c26985db07b54f5e0f6812502be4c6698c8188a7ab05c429e81b6a7a7044409b53d1877a04947805287a50e42129e7c58f0b3e19e2433c28104fa18644334e579cae45829ddc2772775395e72b843322814f366f28d65048a35d29e5c81d10494f261d5818d278f1e3c3ec53c5a14a0aac7b453a1a7424294850842f21094f0e39a9350a7834d7c40893bf904615d28f2c75323c94ef611893bb85d200920b6c16b02da19f29dcc27125994ede0589298a76b01840ae53b382d605b401253b1827e05729d7c32b05e91fe640e87f8a75b05bc96653ab82d604b40da53a98aea4c440af53a78e5a1ccc38953a38eae4e8a9d2c113096604da9d1c6db0e254e863a9851124e54e7e1fd939d8c5610f29cdc6df06d219363268744a7331d843cd538b82de4e2a9cbc6d90a761c4a9cac27126a2076c966539382c60dd40c6539187121d341d5538f8eee1f5c1d6538d84e21cac397836b03b64d429c5c27126a24e2639a836aa70f0ef48bf52f5a5ea15d29c2c1ff0ea615d29c1c74d07561bec9c0c8430fa54dfe3fa8828a6fb204c26453358eae4cd29bdc1fd00d24de62ba931102b94dde16682d30c5e0a0a9bac7a10fd14dce36983fb09f14dc603b80b301fd4dbe3c587d307514db61d4936ba5f205729b4d21f06694d9e064843ea6cb1b942875363816602b401253618a1e143423b8556a6bf0f0c9aec68726b7050c2645359807a02ea9aac6df26a94d5e0668102a6ab05cc177836ca6a7033c9a8c27124514d3e3c6878102b1219e0bd850c8f231e44433534d840a0344081534b850a0ada9a4c0cf1c4d4d1e028823881e303c40c653458baa08e29a1c14102b94d060b8850ca67f127c8c5533d8bbe0f6a99dc6cf09f14ce60bd86e50a194cde092818aa66b1524999c2030af54cc6295856ca65f4ca43ec882b0ae94cb62b3847724394cae0679228a6531d4c1d553278ce21c32948d29103194c969388572a6471f6c1d453218b82180a98fc09301814c762128e30a63706349488572a6331e2c3bf52f98f0a1f6297ac82f0fb64792972c46b09ed4b6631a9228a5a3175496f47638ec61f92962c84310494b0e1258f6ca57b1f6494ec82b20f11ec63d88796a52741b483184331c594a16026804f03d14a063a592798a5e4c5a93bc49b1d75499e08e865305ed498e00480150271494604f80fe8e2f00f438b42cb874a0b2a926c3a325390b4610882d0a47f0e8c968521b874a4b12712c21125c921be0f9929290db00ac931486b854638922b8c74f0ae121a693c927690c7159497c4861874a4bd242ec4212579216e01692c2855f0aac1574853874a4b62426c1d7247d20ee1d8883a9093104c940484580724932416c3b9250920863aa9266903f16cc928426d841a09b23eec1fb243515ce2ad8572878b0ec41e243cb87620f2a111c20b0445087e105821e8443082c110421d84160872238c3b508e10f1e1d883c687930ec41e443cd87620f32236c3b508d911d61da847488df0ed423744f98aba13e221ec5610879073e3ee81ce8fb71f743ed47c58fba1f123c3c7dd0f0d1e3e416878e8fff20b43ff47cf905a207a3bcc82d0ef11e1641687848f431f3c3d0476d8f9e1db23b8c8210ee1202e410880a8ffb21143fe47f5908a1fd2407c853101d1eee42987ba9027214c40947f390a61fca421c86310c12076431881c901b218c40647c990c61f22419c86b10651d76435875c903721ac40d481190d620423fbc86b0fed1f1e43587c68f7b21ac3de4837908621223dcc84d0f71200e42e88028f6f21743db483190b620c2003c85b000d201642d88048e5321bc394483590da1ca2419c8690e51162e419858a906320c42c54797906e162a3cac8350b15073e3cb81ce8f271e540e7475d8f26073a003c75d000d13de2ae84f6898f157c26344c98abe132221dc561087510fe2b0843e88e70ed423953178ab615c22b6c55b0ad915be2ad856ea0f307fc83c413b8aca04ea970c73525c14b7e10892dea5d3084c9744fd187423f42973c3bb25cd4a7e2ef929ea4df1d4c937408b8c1e022a94dc3b925354a8e32992a2a4ff0ee493f528987724a22932c3b124c949f62b2927ca43b150c90e42cf874a0b3a16ac3a505a911462b4845084fb084c13e428184260a0213fc21304fd141e2b28506881b0ee420644078772101a202c3b90809485e10a9216889715a422544498ad21122227c569089d0cc61d18330866b0e8c19a433787460cda244c3bb09110db61d0836c86cf0e841b3436587420d9211dc211047508de1088236847b084411e428384260a0a178c21505e10bd610a82f489230eec248448b8776122a11ac21104690f6e1db83da89b7159c26d432f87460cba199c3a306650be610a82f885e7085417942f7842a0bda142c21305090f761db83dc87b30edc1ec43d5876e0f521ebc3b707ad10261dc840888170ee4205448f8776123a287c5650a1d142e2b2850a8a131594284450d8aca1432904c3b9241115ee2b1857aa6030edc98052dd87764b72964c213259106ee10a81baa4970e8c9255235842248d298ac5c10ce94c4e0ac9311904e1e06429878085a308d411d85d905a14c3e0898138a61b149c975530b806a0efa984c5990ce9205e41688168f83214c3e0530780aa07a2755c16f0361)) (q (ReplayFast.packedGroup 6 0x1e7c3f383bf085e10cc2498b3f16ae2c6a5b1c03717da53141d183a500a208f42c6859716c647fc3ce879b10821d842f885ef0c4a0f8434e86e919de33842588672841f106401b83af17da083c1d0858b0f2e1fb43d08c9d047e47fc14382950c364b24619825516513276a6283a3074a08d411b948f007e004c2cb8b35167210241f0843710752fb6a6283a3074a17142e4823d00a22cd230dc73707421d041d183a5050e2d8c2cb861b047a004c13e4b6387420e9414382a1052a09fc6164b21843253141d183a517ce2c845f68c0918060f84a4780510b9208fc11e85990be220e45b1841917e12d8e1d7820f29be2f4c3068b631061086610794c507420e8c1d28219047e094411a823717ce2fb46048c03007e004c2cb85990b8a0ebc1f7828517a6183420c8bf1081210dc41d87ed16c6162a10cd4c5043232b467494c5084a336a10cc219186b2f9c5facc03084a2fd25b1c64117f60e8c1d2842f08662ffc5a884b516af13ec049848f081600542cb823c843317241f4802b0432332ca6b83a123fe0c0417d8287174e32741cc82ad03522d8a10cc5c907d20ec410c885b079753543f0421980560fa402383a109260f2c10c8433187647fc18082fb050e0a545ca8c35295a2d5a61dc5c907d2535a10cc02b07d2011c61d8d170ebe20ec10c879f0ed601bc22b8d0c84330e848ff821906020bec1438b81178a52b46524d178b920fa41d188390be61a7419f8c94879717241d8820f07420e8c1d294db29be33fc20d8b81295e0244143828523fe18242cb859f0f3208f43af8831002a0f2c32084c525aa345aa6fc3a1074a537630c809d0509536e219841929b6024404e8b6ca9b70e841d2827d050e53668ff94d78f3653563b085f0a9a7183441854d1821218f4238525da4ba47faa67c27d1861533613f8c30a9971e643af883aa993202c3cf54c78c8220c2a62c3a3074a530e2ef805d047953062cb8013047952fe03d94bd802602ea1e2c5c9078952ee27d927ea973132ca5bc05307b552d63238672a9670e841d1811d0ca60be2a58c8410c4952be1d083a5293d52b60d48398985306bc3864bcf8c920bca5c7cb8f179d305626081ab0269304600d8136971f2e3c6088c150606529461454ab874652a6363833ea94f170433c54a58746528e35f833ea94306ac8f5549f812209f2a4ec69d067d526e1f485c9008e0f2a96bc4cb25ad526626594978ba60f6aa4ac641021611c2a49c113026d2e3e1d083a305e6501c3248b8f061a30a2a48c6bf0679523e1d183a500a208d2a46c37702861a1c173831d25561ef43e85375a6ea47faa45c59907b2521aa44c21304220b3aa43c48709b51936328864ca90b3b9c898830d1f154fae01292fd27d5520e102857aa90319a433892c0a8ff48a41698275045216a2a3ed2f30d4d4e76064939ca8f71a0c0a084c88e3b031c40a88110ffa208c21f871d28d151e60bd86e50a154b163a592c4a8ef07e40348465275151d606580cd004951ce368834ca8e30e4c966546f8d2e0cdaa36c51307f611548dc546b8ea651a60fe84650ae920d63438143063d1f263e48834a8cf42541f1908aa8cb16fc1df5463a8c651947c8824d20d5519612982511ebd518e6c28db1049e3572a30c5751c721f14417545f8962136a936c091042649b2a2ec09101815146a288a64a8b711644f5545983e6059428b9291a5224c5aa2bca3f1c7304fc342831e9c37386c15682a71ed9386e71c82a11c3538b6a2b8e2d0542383aa2bc2ad054e3d7aa2ace51053e3e4aa29cfdb216a0a7c74054518c462c22a16c16306fa1b44a16544f829a136aa26c1f902b9511634186a0a38704fca22411b9ce221748c184332385045e08d811703d127ee295852d0a2627eaa25c13d02b927ce295852d0a4a27caa24c00b288f004c03f54458e9e4de60fc9378a887002400980c0a88307dca1fc383255550f61d0816f03d150ee29e857aa87305bc1b553b180d24ec29d7d1fd275d4f6e140862d27b550de31a80db089d4ff60a193fca86b067c7a95329a80e47ca135c26b06e61b4c0b49329069e50ce3e487d2a8632c1c22f8abea75b0e549d6542f83fe4ca2a16c7c7069d50ae22a8ae0a77305bc7e852cb9fa21e3632486788c0f152410192ca8a3b059428e92b08c0b18142c6860681e307bc3bc878f01e11d760b793b881c700e405c40e182c607bc071818701c203943c9878102a9038e3c687890f021d740718154a837506c0ba82f0a853011411153ff8c6a4ffaa13c06902b9506e0dd941b05e5509630b8282a84707140aa5421824607b40c546fb8d9e1beaa0fc15d0f0a1f0a9a7d34f032150761818d94a83719442855419807601ea197c145065d505e1668279243d5056942807aa8270ba497e54118ffa20a2a07c16b025a06caa06c2e724d5502e173834ca813149c0fc92c4a80f044417852c5a62e4b1437c54058922130aa01d2fd05a550061dd83b90a114ffe06d82d2a7fb1a1c18e537b88ca4dea9fdd22b25924b629fcc01502614fde33081291e594df69be87faa7eb05d40f453f38e561cbc28693f183b61eaa9f7c7910df14fb601e80b8a7d709cc91453e7844a0b3c166873927cd4fa611282d327cf078419a53e584e24b6606d92d8a6d71d349b583aca7c73d4c09b539b87424e6a9f0c03b250a00929efc1db0205) (q (ReplayFast.packedGroup 6 0x167c24854eb8ac615942a654e98aca15a404e86190819539e385855099fb192417b4b7f96fe106467e54e590a21a92a71c5670aca533aa70c3510731537e19b833ea81b158c2b384ec96ff15942b4929b16fe10cc69647c9872e1c4a369c6d30f925032a6dd3810df1536615f8220a9af1a7427454d58ace1594a6a52dd8c8e4b72a6ac1130915533e1dd92a2a99b158c2b3869d09d92dae5b5930116a9531602983d6a9831a0c0a08751075a1f543c0881310a20574a5fc4c907d21a92a59c6e502f60daaa56c52b0d424bcc98b54ab8422097a99ec05d2679516ea2d89e0a953094c2f853c9864247f417a4d2f80960882693c5d518d5345ea3c850b02e20e72686cd0d06060c1469f4d0d9a860c346ad4d09868e0e72677c6d90a0d33a634a85a899c3165c11c4cdb8c32102a594c5ad1652335e9cc91fe99a30e5c15d4cc58d8a1d12656c54d02e2155a64ec1710a1d3266277868d09cd323634e84ee98f70d4417b4c758f7a1f441d44c6b864208ea62bc5cb285130fe2e483e90be51e963d291fe985313142734bfb86420bd25fac699289d181e1ca860697e309dc0bb83648f4f088417187b90f4d2f9e01e8139177b006c0604ba7848247fa3d2c7a50f352e6e1d081ad17a52d2e61a85b516962e6c17d830117452e6e5cd830718bd2d2e61a85b5174e2d6c1808b4a974f30d45d385b517792f1642586a0977b2ef45e24bcb909e1a925e2cbcb17f52ef65f38bf517e22ef42178bc4974f30d42da8c6306022e9a604c01b0179300635f92b897ff07c49e44bfb97360c3463a4bcb86060c045e54bf5978a0c046384bb982162ee25f8c301085e31aa5f3c3a1035e2f4e385839c977319042394b9f88322e025cac6bf0ced2e2e3a886a1075a212e3ed88588f431d441d645b58f4216d45a894b317f62f9c1d083a3074a0bc4a0382f3020e006c5c585990c72167c2c88649050a30245e98b95173e0e740d7884b17fe1bb46014b9f98122fec5f38b8b0dd2212a5cbcc290731212e24e8c030c1a2e5c1d7803f0416212c3ca86630b961a742fe8c00972f1274405847309e2106493f8bf0972b30245c5830b17c52cd691282208b6b2cd42dd85b519952cd61d083a3177216dc5e78d308f430b943d085bf0b7a2cd23d0c7a117662fd45ca8b9718ae2fd45d987a1172a2e5c1868b4a972f2e7c18683a107460c1c1788c3f178232a40d78b971a6131be00980bc98cb00e4a5f4bc1801a006c05d4b9f87420e8c5e082f3173e1b1c62dc5910b3217f2618c3a1073602d41ce4b9597ea2ecc3d08c311729315e61f8b86972b037ca598c5b18ae2e541868c3f074652a46974b95807e086c6488c8d165a127418680450c1e32641f185c119021aec2e98b9498af316c1d083a318ae0c345e78c9898af30fc62b830d1a5d316e5e094ab173d315e12d83a318831b1c1a14c3f87420e8c5e74c31807e090411f83a30676310a5dcc2e516692ece1d083a3280d2e5e2178d26972b097430147a187420e8ca038bf529660e841d18c3117721e8424d8bcf17951e8601b83a107460e9417882f30036167c1428b9517660efc3f487a1103e2e5a5d9c3eb176530c65fa8037007e172c1d083a3074a0c3417882f3003618e42cf8649050a30fc618881f18ad30c61d7803f04161e64418860d1a612fd617283a10746501c59a830d174d2e3e15691fe965317245944b3f80de20f42f84b2987ca17c2135c2d704d51ec62e485f0841f0144a0c403f971e00fc107476b835203023b4c6bb0bf9183e01683bf0ed201ba01fc3a3074a175411e8013007e0024160823f04ae0964a628bdd188631ec5968c810b7e00dc1f187b123fe1e7c3b5806f1652037c05d83a3074a0b0412b8c4304b22cb45ee8037047e531464083e30b7e1ec48ff879f0ed62ca430781ab191e10bc64a47b1850e0a245ec8c328c1f0e8c1d282c104ae2f745cf8301167e316a045c60f0f62022a5f6c6790d3a4b1a594cc8118862d740238b2897b30e841d183a504fe530413e420f841e2f642d985b117cd2f6666285bf1801083e1078b8e96c70504a228b57a48605625a1c4fb09112cc61d1833a96570e8c19f4b2981ca01ba590c59f0ce908de0048015026d083e1078b3f046e2c84600830318dd2c865fa8b3f298a0e8c1d28303006e319463883e1165608d411f8b4323fe0a84620423797ce0c0c631420f841e2c8459894c507420e8c1d28b29166a2cfc5ec8c71006e08dc2cb8b2b046a08fc5a191ff050e0a54a664b43847e1724a6b4b2b846e165c01b83a1074a004c0288285165630c41288c3b052a47fa11bc03707420e8c1d28237047a08fc0098051165630ec8ff8287052a533a59fc3a107460e9459ec2f305e2166459cc01504792ca61d083a316512cd61d083a316692cc61d083a316622cd66688bcf18c52cc6a6283a107460f84594cc65179e33ba590c3a1074634bc5e78c6e841f083c10cc21919892c6e04882848c3706bc15a42199a521094684420f84322c841078b31291e095463d420f841e2d0ca4782551929083e20c861b29be083c3068b29291e0954619420f8832186c10786390c822c6a30dc03717da531459c8cd70c36523c1f0823f29b12c6e1d183a5163608fc11a8237291e004c2cb8b3d081613ec2178b3e9637537c01b94c507460e945b18b3516522cf41f0829523fe) (ReplayFast.packedGroup 6 0x7ec0fb89048fcb1f94217841922ad1f968a2841d227d1e4e30c809d0a86102a3bdcf1b1f920c348e9476f8c5a16a23b6c57b03a2075428687350f551d0e3a992728d87026c280840a8bcf024414145c78e5e1cd438645898aca4fd22c3c205020115360f9818a89eb07c49c944f38e9e511225cc30d060a2f6a25ac3e1261511ce0d4809105624fb20f3c64917f501060f38041199d0ec632486748083079c65e81e70aca15a42f1804100f22d9c209929b196d01060f38beb00820ec40198b29054231221d8c1e72a122faa19ed4451022213a0f3d51d03cd0b463a7945883cf079c622824f17c109be5648aed08ba253a0f3c04107c216c400385e329f212d45a7803507960efa0a8c5e304de2d3ca788c2102a20b44615849b183105462f1826f169e01e45aa8bd129e230842d9820900820ec4003833d185618f460c83e103ce0efc3ef883102a2309a19ec5e304de2d3c168cbb1182d09be1378c2b067a4b8c35f8c1684df0cf4a7c804118320f840f385b1077e1f9441b826f1842158c2b3863d05a21ba4a6b866285a3306419e85630aca15a42a682d118450cf6613826f184253e40208c1907c2079c2d883bf0fbe0cf461184bb185618f42398419183911ce02083b1000e53a4606876f184d0cf660c85650ad20b4620b8c1d2536309c21a8b5484df159c2b283bb2546304c16884b104dd0b462b3856507764a8c60992dd04df0c1461541e7806e2f42095c27128e1010602085b1025501062b4856703ce4c0409583af29ee124c0208b2710b61f843b083ef000e52a460741e782560ebca7b849300822c9c42d87e10ec20fbc00394a91895054e2b385692a210546304860b18e63072095c5670ad2542a044c111027101ce190833c808353b40398ca10bc6306c0448bef00820c1c5a7404185f601046968c8480e753b462585e31836022403985970aca2fbc127812b00f22d3c5b584b929ce31cc59b8ce519b213cc5188255190904aea768c1b17de014403985990e86079c1808041190a0c8412a82f306a20b42054c1a927d90226a768bef2a060c3460d80730b32178c5a7830300823214190921680e71b0c65886c300e62dac2198cec80e71b0c2b28569253633642078cde808728cc22c8a22800f178c2e285cb0b92001c59386c300862d3c68d807300820c0c6428bb12a0501ce2e285cb0b92001c5938c850d86545a021c5cb0b92001c59385c51836346c18080412a263212003c5c90b96178ca86800700f22daca6980a8800f17242e580072a060c3468d40418ace15a4633400799c617242e5950d07de00b42e3857d0b0a161c2c485670ab215a45d88b9300e6124c25d84b1077e53fc59b87df02122014238847309e613d4a8794e90086054c0a884c91032073c0208007011209ba021c5cb0b9201cc2588b37097653fc2c2849319c62ec45c981092a1a0fbc016857d077e1f7c402847309ea11c43f4876d0ef61afc2e385630ab204ac28b80430bce26d2039d4ef19c5010e039807103de010c02087930991547635f940caa2f306ca89c25500a231aaa6ac1ab0a9d319e63393011825338e2e585c919092cde2b3856918424c046714b278ace15a459b9301164d534e2b2856908324a6ca874c858ace15a46429301182d2dae2b3856916d534d612a92de8ecf48943b34d1b8ace15a4a894bc9835204c25dbc09105012ec635f8bb08fe31db43f84bb18ac6159c25f84e4897312e4a6a4b4f979201e45a785650ad22ec42098bb698e715942b4809308192ec694d8bb0987b06ac61cc5630aca30be25e854e968f10e454e4771835a04d23b7c20d0b5a534a25ac4bf29ed107e0ac80e7a5f20ea203cc079083e039a248c4b525b9107e03c951d0ee109be61c93011819021632f8af280f3301c20f8b7f185e02145e480a900f2124468d40a98ace15a42e585c92a2d01e603c94e9187a16cc10485650ad209bc304840480f3021ca748c3d005e16cc2b285690ede1e648ff9255047e09145a38c27007601e406f80a902fa101c00d813084df0ed43d6883104de190431e834718e653f469a4d11864208d2436c04510d902160428433189130be20f94e9010a30ba61ec2ad052630f2042c41f010a2f24073c42d176d021604280e70ee310cc21a8cc281cf34942188cce810b2dfc25e95010f3a21043cf8771053e00bc2d985630aca15a4203854f0a9a1014042817d0dd2182405480e70c4a3442a8fc1110261540601785b3053e093c8ff441f883e5404a8ec4bd29ed546e2e580450496088292ac5b324a954662d991feaa2f33b49808c26a9cf06b42b185650982539aa8ac4b729a9544e2e585c92a232f449808beea57b07fc3a992bd075954065d8842117912e4e2b385690b9617245c993011759107ea808431083d543e2b385690b96172460e930119b1107e20f8cb6aa1b159c2b485cb0b92542e60c9301196154261278c48aa0f00ec12a950580a201faa81c5670ad230ac9808cf0aa0333e420d8cc2a9ff159c2b485cb0b92308c9808ce4a9fb1924a7dc11105ed34b6190920c999315942b4929a8793012c2e683c896ff33245bf8d2ca9f3124ca7bc5630ace139a979d2f30d491e4e4098792a9eb12f497154f3a6264c5aa78c4b329a91b0e02986c2a9df1afc97154ed8ace15a4a6254eb897653aa248c5670aca15a420384050036)))) (q (q (ReplayFast.packedGroup 6 0x18d4967801301ae493e02d87eba6ee493c16647af8012556a110c7af04411ea63d487eb24c95596193823aaac71afc2e1534faa4a4d3aab0c5c7073d10f6210843caabf0f8c7d8555d80ba0f62aadc08f03320302aacd2bb0b85555e1f78fb2aa9f3f6caa78d6aa90f002ca435555928e3f327dbc3e31f6d38e6023860e98eb31d471c555387c63e229bfd37f0ae954ae102858f0b1a1ac4a955551805235821abc35701324ddaaa7c3e91f7953961d494e50fa95536aa58a64aa6b1cd43979534aa9707dc97a5549a22610cc7275547822a07a2aa2c0910599020e0ea81a301060b32aa1d3130ae955061e184c8aa7f15d40939312aa7b1a14350553b82ba04f409f8335147d515e10d822528ad54e60ac9537838a061aa25d44b066554d632f865d14ba5484535553383fe4bd2a98c395018154be0d48134aa5b078407d552b820654a60688636aa4f0fa41f7917aaa4b033ca7c81030bce0d440e994deaa4741e493891e4a5eb1d4c97a483d907a01baa90c5450e19534e73d80e51bcd516600d80b8a69f53e406780fb067e074c10094e1066d385e09181ed269d0d261a494591c2d4bce9798574a8b351642e08fa1054a17047d08fb10e6a1cbc1c18a6b0e26522ca69838113961e4ca9049c7824e271aa90c4191f89545e25d84eeaa231afc27754598e6a1cbc387951128b1544e34286a49f5f544c7d7841d1f51544e20c842f1f85544615293d4aa1f014c967550d88ba295aa85d147084a457aa84c16f06d1385e7c98fa306fe0d2470b8fdb04b635ac7d98a4f2a070fb47e654f9819e0b3270bc3491fb633b6363860486930d246768e17054a3e1270bc5e30b1e3e147c394f904be522ca6982c7050202740488e16a9ff19ac9ea54f99f0a28241248f39275e534ca4554f785b628e2676c3491f252d1e16386368693163c1a48b4719da0a9414782a31e9a024414086352462535e7cd84131f3951fe06793ed8402040a676c5e30b1e33b4a3f945927aa19ac9d4826127da539ca6b54f19c2e3ea42108e129c2f10cc20c8e16a9cf10942168e12a9af3eac2198e18a9a71cd4a1c94098702272a9f6c7350e7e00e49f68091050202f406082c901f205bca1e833f06460da2676d48b28b121264248e6d084a44fa5a3c3490bc6163c3a094091f460a8c1458f5b01220a0431a82c7246209847e38ced1f9a375c5a38fbc9c2338448a454099f6650247e654a9812202f29d4c5910b1e163439a93a906420bd400a8173047a0b1c1b5548f83562f9aa45c3711489521e009807aa8e307440ed80faa877045417a53ed86d650e40bb80c09c23396c20d915886930d24a38824904a63844152828f1e764ebc7a64e118b1e163470893ed084a104c2168f3d1ac23ea4a1d8e12a7db0dc452293ed1e8138462c7858d1e76357c9a386351f2e10cc20c8e1125123e6aa3fc5e30b8551c650482a528b33e5c2128f9c8693163c7d18fcd06920a8c1458f5b01220a047d98635081e48c47e34767808a546c3b3806ea8a708040d8544f9412188c51b543ba68e18d49444a0b8706282aa04c3eb149d4fde02983d886933e8c504824904a60d247a253f5870e28da9f6c5910b1e1cd49d793a906d60c8408c82f4a7d71c3c9eac38314d50a8e9ea82a5054638729eace11054e3e8a9d7c58f0b1a4eba1a4c58f0b1a35ac028934718d60b1c9d48f811eb60d2452253bd840203ea9d8ca6b06ee29129d7c2c70472004c14053a98e6a0d9c1b482c701320a0238bc5910b1a0c84635801505f10ece108871681170ecc045539fa9124faa9c9d2c128fd4e460fc93a8a71708549de524d8b4a4932062c1fb01894dce2d694a8a5bb16dc61d471d88b61c7296bc059275d386e70d9452a5471d2ca04529783ea4ec2939c53527ed3896a478e2483bf04640ef4b8f805e2e3a25ac5b109694956064939ea43b0e449c551d382d24dca2b8c55b0ae1339614d8ce4997b096465e4c1d8292307241bc699106d46de015925498af092c62b51798d22521a8abc4b325ad1d761c9875ca1c7080ca1d4f2983e24e42430c20327a9216e3718860875f0ebc42d4c258aca48720a8c15118493c460e881db02013b4e2e485cb2019375e1f283eb1f4d374e10a82131b9b0e6c6e1c39f02de0db26d4cda908323692696cda51a3710946d54ced8b2a164c2c6803900a6030405e83dd01f203dc94c4ce5810e18341364ce389f6102a66fd37704f904e67a9813899b300ec09b4cbd8b821aec2ff4cb18b9e17443a24ca18d0a0c72642c39104e252ca639c091011a48a2633c1710a15312e2cd85930bf9312602d83d6988b00540a3948a985718442064c278bae0f62611c05703d1308622f846112bd30761158334818b0b6c1d392970189306e10080cd03d12dae25084a71e512d5660d8b5517260fa45b54b5598362d546e383e51b99306e60e8b9318362daa60ecb551b85306e5c983f122e52dae5b5918e97270fb45c94c1987c20fac7db4c17982e0f841ef91d6982f46dc1f591b09827172c1104c0f981e0c0418690ea981f3c841818ed6981b303418183011e213036769830d21c52f465e890f3061a3b625e8c30306023cc25c9c3ef07c646b25b5c3f107ce45e25aacb551bca0f846e94b5587d60f7c6eb41df83be077459bc64d05ed2c9e2b480d103d124160fb8158906f12c4a2747e983e2) (ReplayFast.packedGroup 6 0x28e431a8a57019e1d4c0ff8a6b0e7e080405580b12b5628fc22a852b0ae6209c41787c10fb620d48f28a6127624884a1e41bda69e4dda0c7c18f037a0642ad8c03323fd56b606785932b5956be2888712ab5b080405580b1067656ae3a0873f243e50f40f4937702d608c401255358cae54d20dfc3011b3d057e35388570f0a056e0af81bf02b555ae0e2818aa4cb0a74150829f1cb50b2e39a873f0e5e1ce493282caa0a356ac186830120a255ac87a55ab9e663acc18185e706a23b6aad4cbdf14120b84499527392ca253c9398918ab4f0f6406b82ccab4b564402e8635184d567626284ec9eb3163c2c692af1eb13de67bc9588aa5313bc27684af09b503160629528aaeb0a3c7a5555982e619f2aabc1af073d54a67c98f8b084a3e1a9b6c75106914d3e02c823a9c173f6caab8d6a907f0b7451a428d9c160a32062c83f2ad203127acd529020138264d683c3134d0d260fb936c818b20fcaac959d0b1a01d406283491c36355c2d5823f04aa38247ac83e5269e0f6431a8f110e8255ec5938fbf840a3de622f944a9eb3172cac485f105ae18d441c8c27244a4d3c7a8c04b18250d261a4883f2b3a03dc07c955900ee0954062858f0b1a1d047bc86372b122edcaaa8f5907ca3d44abd95749ef3164c3a0873f06ae53e40f4809124421cbc7bc925b0af53de6ab184ec9d273efc74983051ef154c61b789a103ee05743c087d5255654c45604f519ea20a3c7de40b9811e02e2acec83f2ab20d24ace80c4ab47024c05e55a185be258aacec2550b1a5672acfd5611f655056a43803901725052aced2a12ae218d4ace8e1b1aae0f949fb934eab3b0d5ca0ad4870e821cfc01c8845282938767d98e1d08363f1aacdc04f09b555861538e12a9cf25dc09189baa69f38547a2c2a71f7938267a282a71c113d3ea738fb3084e38726abcfcd054e386241fc0c5107e4d3c2c780ff176e355caaa95892a060fb41478f4ea69f0d2441f956119da095c2fd858f0e724d3aacccac1157227842979522aa073ecca818d6aaac320fc06283492ac25562ac4c2d714e155862c782612ac203fc2c687352b1218dc5db80d10206074410085c30d7e0e64900836cab1354ac31a95892b2f2a7422a8ab8ab2b05ec1b653278e6a1cbc51991e50ea607fc3ec882b0ae61444292852b144e4c9c51b4fd78c462b027d7cfaf1f8e3ecc20b8fd69eb33d647ed559385ba0b5c506559180ba08e26aacd55049235a2ac7c2dd143d559616e80438086287a932c0592ac920fe06292650691020e31a8083107d49163429245252d0a367ad828d1c393d661478f58ab1b02f4aa2c0d32a891e8e2e5951b0f4617c26abcd6b051e355a913c5c1244e0fb46b64e0b854e0a3c705558b9a1a35b2ab0cfcd2aaa0a9c1638bb71c3131d63a881f718e955567e6828f1ea94996950863517be55c4ac485c104ae5554ab092651f6e561e16f84531291555631a89472aaa3edc15395869f6f35947db8faaab1318d41308227058e309caa7d54f051e3d647aa83f11aad561e70c926501074b3c0048082ab0b548c4d955218e6a1cbca90557d8cba5112042c65d0109558610185792ac10d5e0ed8357059955ee02d84d307b5505e1a982f6a827504c0f09416a8271d0439f873903d2504c19b557185be2512a9dc9fd15da49cc584544b85ae29ea5b5c1f916d54a8616f82d712692dae342813f0e9e2daa41fc6eb107d493e97a8a3297bf0b7c16e892296d715d441387eb8f021f0442887ea8ecf00a43b3483f8c6a1d0439f83dd2542004c92747eb9942056418286a08dd718d43a0873f09a6309c00980d70fd51a7e7838b6b1e610c5e093865f062d0c4624784da818b0d240628a4f2ae255ec030836f0e7255f4534831104b2262431dc75103ee0ea43ea87812a750c46abd95712afa29a4030825f00a2262410d8751114e22ac1b785ab0b1a189c39c81f707523e4c5ef8f910faa1f442f287810f761f043d9815d28ae072c51c823d0586512c30683111f2a1a7c41986eb0c7620fc312557d8e5e1ce42fd86c90cde29741de8f86aae32824abd82d9147218d4ab8957c86230b941b78657062155f65348a09149e1814ab9c5eb1f2155c61b7957314ae293ca8789892b023e2453283c32ae155ce1b7872f0e721b24ab98988aaf7293c6ae8f8707da3e2a062c349018a55ecabe55838e921974350557b86de55ec534825500c226243a887350e5e1ce40fb83a90faa1e043dd815d02be04f409f8a3f066e0b940938123062229744e586570cba29ac2a5870caaf7096cabd557d869233b4abe558183ee116497a557daafa0d12abfc051009e0cdaabec36f2af72624ab985c2aaf30d4419b55778e9e55be0fc8574818b0d241b7956f018a178c2e085fb14d226243a887350e5e07dc1d487d50fb2214441586a72a6a19745328a6b262e144438640c5869255bc1309563018955d6aad8b26818b086c1b7858f0b1a1cd4313833f2402089431b8a39018a24cc06880ff02062edc0e8820106da0e62ab9c6570cd619bc5358a5d2882049c3ea87bb062d55c62708a60aadf0d14363834906de28244c4833b03ee0b6451c863514ae293c0368d69049235541188c271ac60f941e18a6125ea1384532556d88aa552aaa9cf872aa63572ab5c3510bcd02e60cc80b8aad3096c6765567827e4de2932c7410e7e)) (q (ReplayFast.packedGroup 6 0x1b24337866b14ba29ac093944125f2056a0afc595010606f49d4898900c2037c11f80c50b561d447528a652b660af417187b70f3647fca9a803302b6057c3be85e30f7a515c12f55b38b2a020c06293a900c206f44c48ea514ca081403b80750b26163c2c687410e7e1ce431b8a3901a23d645db9039057e3fecad6c23d240e19f490f83332b5704640f4520781a2481a752c7511d49561e1e191aeaa93490c0ae54d384aa16542c98bf5029a0cdc08e926704f219f2752cea52a6544e6aa49138a40f023c0498b272af6112a724d2071ca2391420c8e488ddf1bcc3779136a753165404181bd29a6561cad585fb067209844c493a9147e04fcad6952b14c956b63a98348ab57534c5278595018a06f453495ad2b562992ad6c5952a56020aad5c45f03fe54ccad585e304c24ea61b793a9291556ae3a78575104e214418486a6ab0f163c2c68595037a08fc04180df018a16ac01591ff0f3a1ee417182bd0c6e1cd4068952b14ca293c22f953306de07fc3a98575104a1e2c07f8103013e2edc0e8820106d6272c522852d09e9534e2ca8083037a03141338a4f2a5629942e0845f131244c4184954aa8d714b4a0fc3812a45497e88691ad883244921e6c5cd079940360bd8173091d3d4601591b707d2011c92f4e7982ba10f692186a081db10f40764e69907248946974083810618d4950863519cb53dc499421f827e507a041c0c50106087c150829f0b1a399473d8ce51a6e4fdc73583df2ae133961f68b8f81d225123b9c14d0669087e06281bd0106087c4998a4f14ae116c2c7858d0c6e0af411f85ab0ee6096c12c93f7225e392c5c78799244a51aa3b9c0831266293c22d877301ca34ea10fc0c5037a020ca698933149e295c22d858f0b1a18dc15e823f0b56561c9fb8ce51cd22e3c3cc87ad244a46b44998a4f08b63b4c3138989043e0f847a89004843f116c063900d043e10fa672c58d27ee293c2c78637057a08fc2d582c704aa39a45c787990f5a339481c4e699cd239e41f08e5eab0f0af40de823f018a16ac13082c70ee62e3c07287991afa1eb467254d39266293c52b845b29a5087e10f87fb0f024a5aa69c58d23aa534c9fb91af07c24642ab1c4bd0ee146b62c7858d0c6e4fdc15e91ad19ca412c1638d2f202d2cd659a8798a963005403d548f9d0239941f08e6aa88f0fb48224d799b020b1c6bc4df19be246841f191b4a82b1cd43978775872a1c4a071d4b10f39020e06281bd0eea020c950829d0542038c31a873f04aa5054a23894681070a24150829d254218d4ab8958701055056a0a9160810716346f39161209a0b1c130808328fb46441f191ae8f4b4434a3580370f49488e0fe8575244603b2a35cffb223634be2e68d2e81c700e42c887350e72505403d9487002a01341138c1d01c64ddc0b782f506d1511e01c807b290e013402780e326ee080ca1e477592660b6c51c8933149e027c3b9c63514ae262422d80c703f6189c03480ed0eea1dcc3bb87810fee20a421f83c314c2056ca358a6509ba505e0938a5ca75f0dbc1b45327844a0cfa76ad10d1b560f8c88d4d4b8232505a0dec1bd018a1cd476a829d0542484c14f92652b264ebc31a83571c4648c41208e7314460fec518850d2b2618d4ac78d4b0a72289c1de8e649dab06f4ad480c514120b641268a390c6a033c76a858714c93cbe0f8838925553c661a291129dab295c527898908b21d4cac08ea5860e4e426d4d5931411352e5118a332b0225f2696d0f106023cba165c6c72ac506f616582dd2b5234b416595930c6a031414482a1053a163c6a59289037a3a94a9541bd8e6a56b40de8199035e28dc2868a310a3e44d26a5c2052b26033c31a858f0e821cd439f903f0bce288c944915907f628c40bd850d0a1e0da40f48539099e1232696c2cb05ba031416595930c6a0a745118a3308aa4c9a686c12302a931066868d53060236820dfc1bf1aa10b2e0628a09049a0904ad4858f0596310416c8a390c6a295c69692891a9644bc6d48ea58072511c0604d2d8c6a295c06782050b2602ac05895ab1a5a352e2298a4e9a5b1cd439f872f225e34b47128ffa98830314504824f2b52299416c81ff0ea628e431a8a57188251f41b781bd2b69310612095b2837b033c2c9858d0e821cfc10080ab016206641ca81e92b5606f2165c0c51412093412095a90b1e1cd439f872f2b6e0b6451c863514ae0b2cad689cb073e4a24620870b0a7615145318a5d291e0fec0948f191d4a352c1818e2506423b52620c7350e5e4aec38642cbab6e0314504824f0e6a1cbc165870f0e261704338854914ba523c4e5812907023bda165d5a914120b6451c80cf2b6e08140628241013e1d0439a873f14d60b2c4e581f107124aac3ea87d90f821e3c29b84f5031a29140e2816106d207a41728323063628fa165ca0905b228e431a8a572b52033cadb8205018a090412785930b1e163405580b12b564a24adc853d0336298c16583fb1882404aadcc2050e5e15eaadbc0c51412093cad495b714ca0b640ff8753147218d452b947d06de56b4adac3a913961f6441595b50e6a1cbc28885290e1a19c452e547d8e6a1cbc38787130cae19ac2888a6928fa15c2adbc0c514120904ad48a652b670b6451c863514ae1d4c0ff8a6b0b2656cc4e583890a5e0ea43ec882b2b6b11542b955b385b2) (q (ReplayFast.packedGroup 6 0x28fc530931309b6191c27b53138c5e18cc31a87392b4a0f64a7c833700260bac14152f183f2049498992f0a00f074410089cb200e14a4522952305d64ebaaafd55f1f752f2e3418811179511e65fa83bb08f24b02b0ac5eb1411584e109821129f1271e4e38983025225a2353c50f14c51a8e353871b0d4558463858676aaab1a0c352504da09a5552998c74b2661583e1bb86d12c1b196c37c560b81ba07a2495c92b08b224a2b04c7211c51581e1ca870ea4ab025414047f9a3a61fe492a56058a1e076426d49bd824e26f2826c2a120994df60a1937cac070fec8aa537d88a64df2826d04d05123f32b00c21b04bd57fe368834aabfb0e1c95555fb90a2210cae1c65d2b854df61e1868726f9577e29883bd024e1984aef8158abf31f0418e55f78cba57c2af7c4ed2bde13baafac3832a4535de12782411aed57ce0309378abdb44b488d83e12219305e60b91a307ca45f2af4d5e92bd957c63a4852b03f252b69628721295957be23b8bf4abdb3f2c1209016abd71edc3cd55e9849e09247a04f4384a6091c1268f42aabb510433081270a620ef43ea880f09594c8e5aa955d04c13d663a4865b1eb1484e1b79322851b484c14655e78f0257961b787d50751578e028807aabc319c4a9055df895a20343bf55dd86de54ca992c75303ee14ac9929440abb704940c755d98a864d02aebc0692a55575649584551261574e5ab86a0aba31a142ae86d28dfb048c1c587490cba188c29b818f0f221bf2ae7c74f0ae912ae413880f095521be091874f10de550aae6d04b07de4102414c14d066d03b641188290fee1ddc07655cb97a230341f4958aa6ef55149bb55c98246049c4f849c78246271aae3ca3f2936470c53447678ece550aadfc06104c15436112825ea93754344994e9384a609347494bd197a23a4e74995bf1fb91fc66078fcf1d2a0c147bd406f808e526c3f8806eab173104ac555c59e620fac78555c38dee1c8435055c1a40e0302adfc305061a3dfaadec3df1f611ea63d48d2eab770b744c4558189ba2974a0bc3bd231d13de52781f714ca1d4c22c95810c764e4409e81c5027e050451f8a6117ea13dc26f941689ef11a453285751046206c413885106de293c39a872f0e7229a427795290bd61a9c23b871125e6298c53587210de213da9bed37d087d56de28c83fb230556ce16f8910aa8f05ccaa38368ab5b04fc31d4a81aa9618ec8e18373027a496c5408201287954d660c8fcaaa630804593552b8282504c92bd25702b9549629783892a45411e82383e12081534e60b9192983330647d554138282504a437c1c510dd37966f28253049e35926f2cfcb049a3792a47c7350e5e0dbc1c287110a922462a3ec37f2a65511e97c8904a8270f0c34184c8a4b7264c54689d1070a552a828c1f928c13a4e5e88e9a981b30347494fbf877a14cc0928f049d0314ec2864e2384c2089419f82669b530e04a9946fba5564e0437d4ce5a54233926bccda92b260b6451c483d87de0fa47d341bd9aca3eac1f78fca82bf0b5c4c740c588b254ca041c59501063efc0678635057a4144062815f053e0a24150829d037a08fc2d5858d107a096c12a93f729f235e492d8e231d0239ac9d4ce690f61496e03b80610b2a164c2c787410e6a1cfc07c80910bce19f40b981e9027a0454a9883689af316347df86350b2a03140de808302be0a741508289053e414441e93f704b6523c12a94f900ee16542c9858f01f202442f3867d02e6504c165833e907b18d406f823f0b56496c130821b044e0b1c6bc8c27209e511c0159049008e20f43d8525b81fe095c2c785fb0b821cd439787392a5651fc92d95992a4a1c3a92dc7392a4a4ea46e083ed22914116a3e8de69f7f41440af8595018a06f404182a10512163c2c6863724b65624822829f01a204047df8e7aa08b096c2c78bb729a6413c1f59044a4b7165404180c502be0a2415095352b1141462ca80c502be0a7c14482a1010606f4ad690510e5e165404180c502be0a24150829d037a163c2c687410c6e5624a2580d12a6a08142bd807702022edc903925b207d56b62ca8083018a057c14f8289054206f4ad69051a0a256cc12f50519ca256dc12c94f90b8201d406785950b26163c3a087350e7e03e4aa285e724da19f40b981e9022a41441b455b784ba56ce163903aab5b1654062815f2b120a7c14482a11ca2163c22f94d2aa6b163ca238bb701fd511e6c09447209953fe7a9814ea9a72edc82654578e821cfc39c833727d70d740f453a9aa4a45827acc5310df9087e2958a5e82bf16540de93a900c226240af825b043e0ce451f813f0b8619aca7f8a6b1d4b1d341a4463b8ea64de210fca4f02be29a431d845f043d039e0fb81230702039c0ad463b8b2a4ea4030898902be29a40628ea5043f299419f8595037a020c9d4898902be1d440fb825501be08fc062858f0b56163439c9535043e18dc9fb82bd29f20b8ca6987b714c21e6cad88b62843f081403b85950b2616343a0873f0e7203447ac92070cfa487cad5833682bf16540de80832752262403087350e5e1ce40fb95b314d2057cada82051eb2087c12f863b0b820dbc9f5421f93120184ad6822528ae087c51f55ad81ee01dc03a85950b26163c2c687410e7e1ce4ad68636ab6b293c22f8a64ab671cbc2ca81bd2752262403087390bf6) (ReplayFast.packedGroup 6 0x40c01c92072499055e9658a5d01da13845308a4f03ee28e43138a57039e018422983c302824d9c3fd87810fe6204c0ab83f5093a131a0e7d2cb14ba03b46bc833909c229845278a57078628e40648739183a309c0a081f70e6a189c80385cf0186073c2299366839f157c3fd88011026073c263816108d211ac3535007949e369c88f83ef221103164c4856b018a139a254c459078650442ba40c58672297445688a90e821cd439f872f0e721dcc92592db018a18b406885a90c921b2412c90070205031639787410e7e1cd439c83390ee64b6c925814d0ea6307452e8a4f03ee22b44548a57184e18dc061845917ea167c309857508d20474413848f101e12a4431867d149e295c19c82670d76031439a872f06de1c3ca5993b089530744100850d1396144409283bd095159062e78600a82350449b3492b88ca24aab1fc01707b158863f8958b07ce3032a69c1f12c41305e60b94d2ac6f07f422e8574abeb149cafa52cb93124b2c534538788a64e1a965d2cb2c6e58fc3978547266558fe965963714ba38a499a8a6aac7716642cf86369c5307dc3a8943f0a620e0ca7987d30e42210c7145637a59658ecb1b563d82460e0427b563b93961d44b1d54bf82821a0c0fb875107124aac1a487d510262144a5f563bac2e0504b1744f783da13dc1d45639829a13aab1bc9cb14ba1d44b1ac5332c65579e0fb87510e6a1cbc09f95c7120a195caf3563383ee0e04b0b83a9038a1f643c792b0ac6304940fb83890a6a4aac27bc7d50fb21e043c784f6ac5f1374530479183161e4471455c7827e1a14ae952cb931229a49658a64a4fb14fc93e52cbac3e4b2cae3548b86de1dba965c0830e6a1cbc45488ad2596152c455871306de55b41898a56a5972974292952306de522c387816f259558962418c2493870e041b889c2ac3f51ac4e555f78a5a548aae3d5c714c9575e1998331029208e2ae3ca6b2b830e0cafb48a78e96048c453556b83c2040aa7bc1e1020153cea20865d1789526e49980ed29ed11e63a481f308f14fb610287410c620344081810100ee57029dfc2052c5a00f403b80fea6bf20bc988c7db288116862d08636831349440c452f383f2049c29394f2a52f4c4498b48ab8e6a1cbc2a586690e19229e29786ea909b00f409848158a8e15ea3fec211042a0cc23dbc613176d1dbe39a872f0e1d11e61c784788dd707b498b8827104a1e043c584f7aad6056223cc52f0cba52b21fec5cf0bf90c4e318876e81db020c15e84f7047e22a445692c101da037c17187b50f6e4894375831309be29844c48a4f07fa10ee2718a6487fb07dc31a8a570ea611642ba8827102621349af8a3e862722a445692c10c7218d452b862714d20c4c5328a4f2c4e29ac3a484dd14c226241e184531156229ca098bcb102a17a42f287fd0b160ff421d4313931229a41898a6103f218d452b845508f10c4e0fc8a690e9e18d452b862f0c660af439c83129dc717f4b0d46eb89ee03b404188a9115a4b0431a8a570c661ce4375929714c24bcc1ea8989149e0f0c10280cf028207dc7718a3f0d0e589440c878702ba01840814ee394ba089419c961f06620bb40938cd91dc54bce273929794ba033c31a87392c32262451f813f09c2262452b8a650ea64bc44e5845526f21c7603093ec8dd713ac4c48a6909ee020c31786330c6a1ce42fe961b147e1c740fb86ea8e3b1d4453446eb8d0a04fcb118a5c8627293c2fe961b08b228fca3091c30d0a546c97940ed810603b44c4831314ca1bac2718a688dd70c4c53289330c6a295c26e8a61149e13ce0fa95d6862724cc0fa863514ae189ca4d831309be29840a08a4f018e0f0c38e843f09921fdc38d93be862718d4a4d893303ea29a41898a6108f30504ae7882710a21e04aa58159061613ca189c63514ae526c49980c70c4e07d453495cf10461fdc21f83c1115211e452780692b8d03b64998a5d062603b22b7c9cb071229aa21ec7490cb61a82189c63514ae031c313898903ea0c4c2708a4f14c2116c03483c3028210fc3fd8781024e055a189ca6903ea0c4c53081410d0615ba189c1f5010613dc39c8a4f00d20c4c535843d147e1a1409f856f8ea2588a21ec8a9115a4b0431786330e6a1cbc39c8225029a0cdc3a880e72b0219244e584db04061524375871086271d2432d8313147e1a1421e9296862708940a6833728820e0c17281270faa1eec18940ed931224cc53281fd0c6a526c52e8a57018e189c52780690a4a0ef42b780ed232158b63a0873f027158ae2a2857aa487490c4825629ac3613aaaf3d5e70e1d589ea409520ac4b050caa04bcb9796504ab0bc1f72c2d588e093865f2ba558861c083a8ac3f0894af9c33904b92136067862f0e72089419c94f9066a2134198813d05d6179caf980faac3b13b4b0dc2252c2a05349fb83372b022fd2b0cc22506721dcab0bc1230702107ab0ac22504c11d9e3b39512ab0308541dd86530b514ebe112884c9d27066c06047839d26562a27bc083149e56a4b098635115a262452b8a09258201b40fb84f7275e1384530814102ba1e0c3fa958109c62972ac0c3c308a60ef41fa53af931228240fb806d0c6a295c53496152a56298431986011312584c45692c109ee18d452b84532b014c4e01c807e89ef2824036863514ae1ce453284590ea64de409e813f0282))))) (q (q (q (ReplayFast.packedGroup 6 0xbb49b149d786e20e041c189d6a49f074cab552139e263c0487dc4191e3d412687d9105083243da803c2b705760e441424f598282585a771c13109853ace10982b69c1318dc6ba8e089d271d4455f41918702534c9e3819093ab04444ea4e098bb209826c0c5a12a6535d63a087350e7e1cbc65883fd1797163c31b49d593aa51d23b2d52323ca14443ea85c710a21d925abc6710b8d2bee92f912e830f07c41c094d3278e061a240c7350e72169432a8481004927562d282f48b430e041b889d48b37166c2d04a8187020e0c50147918e821cd439f872f0f21264e308840892032a3457f95d1152923fe047808d03d122b608c835305e1015e02b83d89157023c749483f8c260a0240ad54f05120a84827904907d236023cbc09903d11e4696d823c842f064c06040a7818a085c053815e8bd307449ef45718c224a2227bd45f09d9029e06282d7014d131e0ed836c814f17a410b80c5010629f405389cd09ee131c99a944a898f22c445787350e5e131c53a88ab0a960c4c3898a7306de55b2263c1f7040214942b89523104e0dcc3c08a6f275a05bc30984c689ef085c05389cd14fa17a4062872f14fe188c10081f7070e57f43ec87d31056210c7ac8a7509ee2054a2544f78e9214ac98b40a7842e29f406280a714fe13dc0f68751070a57dca2595210cae13740918b6314ed1bf6030925089ef085c53e80c509ee29d2053c21714fa031405386fc8ecb195c35146f783a653da369c52b2a4517a6062821725411796367852302ca1e4228ec65d0e9e52b2263c7410e7e0a0404880cb03d203ec09e93b4895314b498d43179d0e0a3c74e42a78c2609fa10bc0c501061cd439786270c6a085c1538887110a26dc4d389b32582158416e875112fa0c5cb1389ab0eca264c34284a912e61524a0a871309d6265c1b796250da626c2254c751070a07c41d487d510a2197c3504317934218d44d3863313720c5c26e8e0907aa188c22991ae862f268431a89a70dee26aa153c6350e6a1cbc18b82a72c26131c25496270a8a23f42f2871303ee1d4490988188953020c1538317098e584c3178635018a12a447e883f15e22afc96083bd0a3a15242e38647184a2b8458184052b6d147631a8ae1157e114c57880cf14024efc9e844a981060ff41538317098e584c31786330c6a031439c8751095214743b293350bd11d961fe862f0c6618d439c96288bd313dc4e895c92bcd13de3a884f68a3b2a941bf8ac90ea207dc1d487d51026504c572961b0d4e2a22254c2dd0952563c51392c1077a13dc4df85490b8e4aec3239111184a146451844f7870a049429984f6898f0a9cb098317042e03140418b0711ee4b0416e81f70ea228cc456876f15025792153c317042e18d406295a1098e14742f4957105be07dc3a88949054e520426e948f12aa0ea4a09861f902e1f62153c635018a0c5c10b85e905be2524ab8894f077a114c99a9191017e0a9c72f45e985be257a18bc6330c6a03145ab831715c22c2c55f85e909ba2bec1ea862308a6561a2f4cabf0c6a2b8437b8af0862f03145ab81f70c6618d43a883171d662b8c56084dd07aa2bf4a0983c32a562f2c40c83ef0fb60ea4152917a8bcb234c46f941309ba23aa18bc083018a0c5c16e83fd0ea207dcb09862f0c6618d439c8d751d66240c5718af315824b041de8453282e17a431c85e50c3e2a3cb0d8b6b15f9187e47f89010ea20af409f9191054a187c63a83490f2e1d94a8d4eb3870e07dc95587d310861f5442887510c46570a6bac1f7146e289c9fa92ab0fa6210ca278f588def188c1de845323210c5e5ab8635018a568416f875103ee25244b295fd070e1f543e988130f76214442189452826255426e894f0cb610f439086f705420c5a5b5c1410d06588a5abc217018a2c1c5848749070e07dc1d487d50fa6210ca2888510e92570a540c8130c6a2b6c583862f0c661ce455c941315f23b8c3538a8c94731a0c0a08b570d49227e3a4889e939f048c09389ce913f07b4092871d8cb6571a10bc2170c6a03144d089a708b251f210bc635018a085ca15947c842f031444f82170e3a117c31a845515391c76067873f0ad61c7210bc21701060ff42b5862f0c6618d439c961c8fd705049b642178c6a031410b856b2ac9085e0fc82168e3b2dac92d871d1501085e062958f01060ff42b583450fd6493c10b9572915b19a4277489f8ad618d4062894728f91d9e0fc95cf104e21443a7813f28c21d9c8e14801851e3d323fdce2d28a91fce15082891d651fae06286eb854a0a747c946a7827e1a143f545758a521baa28ec2df10ed131e16f887889530b7444f443b8a22130a1fac215066d073e22993d082af0e0428e40ed8e964bca062c0ed14724b2c0418989018a293c0ab843b115a22a4318862d0b52199c22f875303ee15d441787db288254cca458a6a82af10ec52b81f7149e189c3a984a909be2982064cd75049a3d02062c98901da28e496587410e5e189ca4d8d79149e031406486310c5a03440ab8a65040a040c08084e127da01d490383db21c6102c2254157947e04fc52e81f70ea6117ca9f40c9947e293c52b80c902ae2994270937d14c1055e52b8a3f027e297452781f70ea61164a9f40c59312526c0768d79115a22a496580830e821ce419c8c1d018a299410281570c6218b406885a90202) (ReplayFast.packedGroup 6 0x574692e94f70ea255b427586832a4253cc4b255c39b6a0f8c88b5223813e13dc92e9565244613dc3b295c2a363464c8d883e31bd1570e4a29565277e53dc610954b1f160c2489855b780ae136a9dac7650bc613dca7b925d2b6e24e40fb8751027e48f4a89821b10ae09743c293b4ab6f41e416d8751248a29b21e6c04b0799568601c807aaae7119483c556b83a215eaa2bc5550af54fb616d8a6c8ecb35d462585cf0bfa16543b2956b04061cbc05380af016e095c39c833f243e4fb4a2b82b5035e15eaa2bc62d16364eec06c9456aad71d946ba8c4b0b9e17f42ca8591277e096c12b80a7015e02dc39c833f09de13b490f956b27da0094547812d023a0ad40d784c2aad703649108a8187a2017a3b2c5e304b6095c9df85cf0bfa16443b2957320f213dc92e80a70e6a1cbc39c94f7067e01a454095e10e1e13ac5e08393029a0bdc9f64a8183ea2a04ad0956b09ba572409a80851aa556863419454aa7307b40919538aae713dc05387350e5e1ce492e94f72ae6137419f814d066e49cc3878bc107260bda939c135123249cc3a885112c791d962f1809f09ee1d9492e9565244741e4a7b84658e9e01a4232937b0396488a3b2c4f724ba5594ad0891907021d92ad0c9652a4a2462accc1232c2e561e0e28186ab0b0e24a2a557389ee49744aa814112321d44b0b556daad62552ab2d56512bd55ae16d8a76aacb0b6c53d525d92c60b6c53e4071a4ba01c2aacd4d3123153de48882db131d52f63429454a903003c00e80baa7bf0024a5e52f797820bda83cc2db14e140e60db84bd0361382622a845f11852bee39a87392c091e968868ffb1f1616fc3d282bf207248c457d49d187c21ec2480c3e11819166e3a0873f022a56aa27bc4f7014e24044e882011c1228042cd47c98e6a1cbc2a487c89c13240437b4a0181a2389a4e8c90113a213dc05386f716ae08142cdc077056e0aec2cd87410e7e4f7ca6f92f692d705dcaac459b8b363acc39c82b70c2609dc1a88a0112d52d5e10280d10201280612a833f243e0cda4e8c0a712023acc27b80610e7228044e8907916ae26cc4b9852d2b092d5e3a887350e5e3824a4787d50f02056cae495652a96548c288948116ae1c34334831301ce516a83cc739014e13dc4808a0113a21cd4397836f0e1e1c4c83c94b3870225ca83cc5110ea253dc288806120f2209c3c0815b097657224e8ca8113a252cc4d949d180c24db409e813f13a20adc15d839d06a254faab2c0e713f954fe1998255066d537e04c93de940313dc0308b07136e28049bfc75301cd25ae6ba86370bb2097a1fbd37f07ed240627b9481014e02b403a890112d6076477294df0e720ccc3c8825ea9bf13dc05380ad290225ac77281d90e720954a6f4ee5842a046433e496b814e13dc05680f901ee52044b582b1120202d403b87410e6a1cfc39781e92a7e3b942bd833f029a0c8c275836d0a8a0e72772c4f700ee029c056948112021d0407b873f01f207a4772953eaa8f16742d18636aa7f52ac12f921f28213b963a084f701ee1cfc07c81e9139f13b40a6833e92d70ad4a9f82130cf9240627b948101ee03e405380ad016a027c03b80610e821cd439f872f0e72178c65883fd04b609646ba89010b1e16542bd867d0a223d4ca9f836f2a8e07a419a858902c205cc93f839d2bc22bec7728e092a9e0634a2a948f0d0a1f544b58781139e056aaa7c78b0fa6523e3a883a89dcb523c77284131dd9551e910957b09d6112c29c927ea9030edca40490189ee03dc07c80a7015a02d43a0873f0c4e1ce41fe825b04b2312c9df85950cfa54fc1b7954703d20cd42c48173073a171c2889523160e1d444805547828e13b2a9fc7410e6a1cfc15a954727bd54b687582fb1f9d54ae7ce90cb0606458aa7bd63d13f9539622f9532a96725cca9289b8863704fc18d54ada82e0c84130549b88363c22a47c9b702462802991cfdf1f033a741828f80951f4eec99193de93a32a3c4e895251519522e32482f4a9030ee42cd946181a2112aa2fc3031db551563a894e4a857033402f54178e6a0ac41b493dea82b17249b95413808e49860159260a82301643c853f58a5a144c4fc53ed84ae537a9efc61305094f469008260a77f17041fe537d840202d407d532380360bda98dc5d707a94bce0e9952ca4b703340a4805e979716345e544f7814e1d0439784f7040a03fc92785e9020615ec05a8b27019a35d461392f316aa14444f08ac124b62682979c4f7040a1d0492785e9164e040c0668c271aea1cbc2bd8511014e03fc05a854516aa27845528abf13421d44b1950c785fa431a965d1071dbe0c1485d4e0983e207dc4b944f7814e1ce427684ef01fe02b427b862d01a23824927844b09b611dc2054e0989ee18b431880a701fe02b405980b509de13b439a83b7088255ec1e884cb0bd2143c70483fd0b82165401292cb0e6a1cbc15a870f050a154c9798368a5970ff42e087350a1e13bc05382b125960e4c1b6855325e7044426152cb86de1cd4397839d0e1a1444a918b07136627f43a8963c9c131cd439c826104ce08443c880250642047c92086550b860c4a27bc0a701fe02d427787391aea382413085970c26493c15a932306de4b2c27b95290b8e5662965c05d184d497e13b839c950b050409f8a84a49b3074926525b8e9a58f2176c2150b52)) (q (ReplayFast.packedGroup 6 0x58b625e962cac93081407e5647819e03ea6b7c2d914f535566aa8d6e968f17645a354c19e920a5490a52c3a0d6418c1f78d84a26717ac5784f4383ee53026bbc213056935567a18d771aa940062dd8fdc9dd33b84777849b1dd1377e6ee840f084a377a7f3c5b70b623f6a7e9c5b30b7216fc8d04fc19f9a10647e04deba172129c7644dc98b7a16fc8474d539aa6129c24e91329aa7445c24f910e9a9f37246a38d4f0936354a6e4cdc9094e12746f54dc99ba2127c6e44fad893a3f4a6c8c03d096e4c3a6b7cfad1b2235bc6ac4fad9f5a4b0c79a4fad84a2090c7f34f3ba5da127c2539086977b00345de4d6f84a209146b74d739e7636fc6af82451ae53cee7d68fa104963cea7d6c24304a2400273dcfad1d22127c7da4d8b9b164214b238d889b1739ecb2383df1b1539ee73d8d8cac8f0f9c1f69080ac8b3f846c282431ebd409685282952049590e50a8375137d58d6b1a8d8d21460fbc8425635ac6a0fac1f88d88ac6b36441f6908aac67493c2f48103164e015aa33d4671b22362c1f08d88a8cf519c1f483ef210158a646795cd88be23d2a6fcffb1f16090c6d553cd8c5a49fca304d7d9afa4f3280bd10d1b560fbc8964d7f9e0e0fb46a84d7d9afa092c1288f409afb3f2c12190169af7537c6bd8d7f07d635f2a6fd5cd07e2537ab13d6271b7e36dc1f58dbaac4f589c1f883ef2281589e8a383ed22bd5896163883ea82311040614e15842a5042709ce1307c63852af3c6532bcd55260198d46a3d316dc9534e7b87c642426abcd57054239ec14f8d56a3cf3da41568e3485230a44b12502b9eda40ac14a90b4a12b104c2129082a043408414a8f62a03f407caa4908b07be425280fd08521220f848514291a3ce40b41488f6e8537407c14d907c852f0a5c8f4902cac4b407c83e82951ec127ae22989eaac3b57b41f583e522111a8e3a886a3075957f608b848aab8307fc0fb899e9e473c8c24d8f04ab33136c2765277a4ee3b0aaa4c3e507d64202a6fc3ed20854cbe0ff8753265d0d3e390834ea8d709cc05682b692e307fc0fb81f112e14bd6277847b09d94b16138816f07220daa941c27107260ad22cdc73502e6166c1b6522385624aba23ec47d0aad39c61cb9282994336d40728e52901f203ca1f4bc5978a534a39fc7410e7e184c14294df012a07a24aacca110db07141a644a98a7e1c320fec1fd0951217632d85272589046e738811b10ba10d421891869097197435194408953028c25446a390961a8a407c84b2b051d9603d82608a9314dcb1e44f7a4ce2fd2111c04b04450b0e3b280a728d6334416184f729ee497491185488f6701a40ad460782825524a22454989ee53dc161925d2aca5704aac4315897a13ba161c0a728d61d9427b8955072e0b0cab282030c0e15240db94df05650b0e053946b12aa0e5c27b94f70eca07e4161893f25ea0dc4a91842b08463952161c0a7126a0e5c397925d0ea20a1c39a862702de50e41b4826905ca1c4c0fc85110a964c5c4a788271046197c09387810f76203c42887b30d46056c18a8159095a16cc0e583ef10da0b0a4aac4f7014e51ac92e875129ee259432e95992aca57f41b78391127e5104a7986d10fa61a0c42189550df21374298894eabfb13dca35925d29ee1d94acc956512ca19743a8886112ba51041c194f30d9e1f4c341884312aa1be426e851b129d5666afe94f6a8d713dca7b925d28d61d4416d89cd01ce0394acc53378a6a4cda93cc74924f151ae27b94f724ba1d4448c946b2c6a253aa35c4f724ba53dc3a88f5912aa51ac26e9564a7db4fb449c561b807202ea2f2c38f0bc906460918190ac131e2c3e99440ac0b099c1938260abcb050470b55cfac762f2c33c54ad8cba1d240fd943f283f212ca2247c9ac12560a3b2c76509ee029ca0f95650f9213dca7b94ad0eca559492e9223aab21d2491194f309ba1a0cab654ad89ee1d94ab294f724ba1d444b294f31c521a0ca56894eab5f0c1c790541f89ee53dc92e941f013e56663a89598aae7024415a484f909e560aaacc2db14fd54de16d8a74a83f13dc92e809f29ee1d44a0f54ad89ba2552a0fc7e92a6d4ed60fe95cea49b3b7c85d83011f092a3e294941e8ecb4ed427b94f70eca027cab947658eca52b4a5584f723ee53dc9da80a70e72556405b80af2bfa0e5cad78c1d249a487c1998a8f05694bd697a8371127d56be3b2826704be01443c854ad89ee53dc9da809f2ae6029caf284f729ee4ed43b2833f0e6a57f41cb91f70e5e52b41b895af2a4552b61cb80af016e1d0439a873f0e5e21dc49f816f2872505ca5693bb0e26069494255fdab822592af2d3b509ee53dc04f95732ab1566616d95991399556627b809f276a53dc0fc874f2a6f556448c87d90246585c1c0878f2a6d50462cd8024a60f1d0439f9411260e08f2af1c26704be574601c95e2a76b13dc92e527382222132911c2db14ea38a453f4d75978221323b2cd750eca1ce49da8c1d09ee029c3a0873f23ee4efc83c95a129ee09740348db51aba0c341818d451b2e04441d9884c9aeb173c2fe859109ee4efc6ba92230eca1ce49da8c1d24ba53dc3a891f70e721ff405387410e6a1cbcae8924b09ba5794af38bf5088e57f4939870d129e24642889632abfb02dc05782032531579e08e848eabcb53dc39a872f21c649ccaf0c53b0e19) (q (ReplayFast.packedGroup 6 0x156c200880b0d221e52405d5cd11951e561dc861d2442136c2e98441246e17f2348c03d2da518862b0855b153518762e886910b51171666984fb17d233ac65f96d7101618f41da83f9198e14fc26f84670ab617f44798b090b8a3334310861d0f2933d69c7952899d7156c5764be989fe0fe423385590aee13846638b132d152d165f484fb07fe165c5a2842507f2119c2b0855b19d62a6e56d8a9a99d7165c27085fd198d2d161fc8cd30ac2157c6958d19199a16ec24d96d7100e1fb467a8763000200b41e38b4527ee33aa67ac3df07da33aca878b4497d3165c1fc846717d234ac67a84df0bf933d623383f91a5633342cb8cd319ea15742ad8ae70a9e109c2538b8303562f1a5f4c55d0ab62bfc5f4859708ce33d627085fc97d30fe45d7c425198d0fe666983f9084a2ebc2168be916c932be2ae8c9f8abe2bda602c4cb095e13ec671859f09112fa621296cc9793014cad04baf87f21094b6f44b787ca32ba1fccccd084e16ac6668cd30b5e0fe424d8763006a2f1c2118d23097a2a921fcc3f9081e34021fcc42307f2346469196d909f6167c25b8c05178d2dbe2538b6f19ee33d46c88bae900700f45e445ab87d63332233c58f19a615842ad8d330b565b74666842d08262d9465a94bb197e5b24403880317d2119c06f8093193e5b2c05d56df88523302b6ec5ab19825b6e2148ccca4e706a493952e7884a348a602c4a7095e30122d5ccd31a6616aa602c55d154112de25b92e68ec7126c3b145ab8b56128424d8425084e103cb6d45ab8b56109c2118425081e3014b6d8763877e1d8cb6b56db8b1e5b666918b831a0252ec68c56d78aba157c31e846c980b00dc60256d5884a34aab69cb65085a3332b68c0f9164d5b3e01c927f0886024c28081e901f202ea699cd33199a10b42148b6519825b36b668c9f835606bc5d4830b193d5b365f4830d260a2ea2b65c03d061a2ea2b64c63d0aba157c23a846d020e042424994a117515b1e0d59304ad8b024c0124d3387da0f7c2ca85930b1e16342138425081e2e0c58c8ceb168a340494484430072014cabd927f012600942c480f900f5334e6998cd2ad87023404987aa878b15842af83c4ad831d8cb5fc55d0abe042423756bd82260092699c4251a655aee00a822b05e12e9e2df8ba6854f0a9ca6e87aaad7319943358312ad6f0e8c3478744a55b0b7c9564cdb813a336ab5ac05d2d6d5ac634686c898130034604401d801e007405e51efa3de08f2aafd6b1061a0c0c768483dad6a20f4aaf56b78bbe0f62b5acd691ac20f846b156b386b25092b58ce91060a3ddab51d6a3059d5abe32682f2ad5b3cac78484171e2d5aae91896a508115aa615880be8c97193c3258744ad4f1a443a2864f09b55a960699228ad47034c14156a18baa08ea321c6450c861d12b4fc25501015a7612b85fead371af4b08569983f6507e3a8941f07595a5e36d836ca55b07ec956434ba8660d2a345c68b0d1216a2b4ac3ad03961f543c0942681e707ec079538f83c2113a079d38f01e5509e0fa9426ad271d543865691803a102a26cc4d900b60f6ab47ca0d05b6248aa9bd537129d4c6e1ea931b2d1b176c3a2568b996217f2b44d67f0c0941e683c8944ab87570c8915687a67a0b4c31a931a8d3f3cc48cb869e9ffb09047fe568584220b52b41c1fb07555996b328f1cad03191c244567f84ba17542fe567d929e59ee16f8a5cacf355c4527567792c60b7c534567586fe0dc45214f319e62468ab1fc59d2c7d59ce1bf838314a559c62cc8056ac9f593c84490b3094e3b12b37c4a3210d01f603e804d00a6113ab2fd06b2cbe3d7ab36d0892152127476254db87061d34a6d944090db1f543e887c10f8e21b418e566b8a961c52020c04116fd59a62e98600accf095c6764b3f808e16b412985c907d22cfa656c5cf0ed1061665694530aad06060c081851d71599678083e11e1939b61db8e6c942328441ba89baac572bfc584852313f935be6b78a32a12742bc84983e12111587655e838913bd57b6af6961d22260f7c88f52d7822a4b5a135c1ff04d53d261468f48968f184c5a34fe78b7e3f9a6c8c1ab1b2158663ab962a9d031b6474053678d1e5862315c62b26cd31163488c44abb31b64aec47738d321dcaac8c5df2b2145e60a39178a7730e549dc559b80a6566a739c0391ce5598e55c8511257956962ec95a4a47f48fc19a80390ded598655c8ab50a2e2782b2fc2451fc139ce99a80c09cdb175c2d44e5d9cda39cc212842d08263972b2ed65d1c97392c212842d1c89392e7258433221959768979115084e3942b2cc635077259644c954c18826442a90ac00d002a01fa208c4230822420a7a4cf49298248541498e3a88d723ac477846b11c5596e30884049ce739cc20a8427230d39ce732840f1ce5596600e92c09fcb57a47f25657801e005c03f527780a6309a754ca1f05b229c274bcea924ee0fac74b8f30acab0f7c1f5915095b7117c2298adaaca7057497cd2f9074d59462eb844127ed4bb6290852d15cd27ae4f589e0a3bb127c7304f31a3ba12747984e978936129c74b82451e4949de7548e7b24ee09148cb91a29f5b3a5c7d68e9e9d2f126c2538e96a4ef3a4475182451e0d3cee79d927725d9593eb278ecb09423aeab27c4a50946423ab26c2d914e93f967b490a3048a3f92b25c2d914e5) (ReplayFast.packedGroup 6 0x57601387270aba15640e181cd0e3e156c2d5879502ba1afc35d8b111926190c1f28441190505760ae855d1605057638f81cd0386157439380270cae0574ae989b082bb156c38f81cd0386157439387950b3e124c277815d24fe2d5c233415d8242124c09280270cae1c9c2ae81c3039a1c7c35088570f0a0574a13806107e20fb442c891724fe592242cc2030af649fc9048cc718fa5a6c0d845ab8e4e15740e181cd0e3e156c3d585ab0f2b2acc270899d2c462ada2d5c795004e164465685ab11e5202e3ca8d01081e33323cac413084a32d23b1c175004917160ed84430a1d141e10080fc88ef5a442d4446788c22432223cab508c22572013c55b004e1d8c2ae8afe87f31124225873903c2136a013c477004e1d8c1fc84470776119c2ad85c51016252a223c55f0ab61eac22480d10996254c2308aaa87f31e5423b8763004e119c2ad85c510b20edc1fc87ab13ca076c47d86d90a1d0fe623b80270ec6171442c850707f2334c39a8447193a143c0e88a9a8f2b0fe43308cd28a0f141c284873527e11db60bd936488ef1d8c31043f98ec6009c2b0855f0ab625441fc876d159e2b1c56f84770a7e33ba3b6c76d07f21d8c013846711950fe63b1802707f2119c2b0855d0ab2157c2ad8af515ae2b9c91584df156626bc58089590f2a28bc3d5872f0e6a1d04161968b18a525463b18cd30aba156c3b6895115ce137c32e8b008f2b156c2ae856115ae03444ad80690f2925463b1876d19a615842ad8951158e137c32e8adc92a3119c01387630eda232e2ad89510f56112406883b713ca21d6465846110e9254623380270eda0fe42ac872f0e6a1d044a884df2d1633ec66384191a5525463b18cea9297120c189476d8b8a1d8e013855f0ec61db4271894b12ae254457249579286157c57e49518eda1d644a590e30ec6009c2b0855f12a207440ea85790a1a1cd43d589a32c62279a4a8c7630abe26b43b687590af61d8c4a590e312a2157c4fa49518eda252c669875921c6009c0929305152e2ea24a5c763195d250e3ab8aa691e733ec2078cc68edb1d8c01385610abe1db42bb8caf0a7614e44a58ac311e6250c226494b92a2334c32d894a92a315842af8ad3155e250c230844d12ad252e66985610abe2ac456a8461128611344a5476d8ec615742af8af7004e25449f9876c92a32b143b1c9510ec52a9e29d956b1d0125460138cd312a22a5e211849b084e103c5b74951804e25424f2c4490f56132c1e781db0dc2143a4a8ccb50826333242ccafb08911d8e27084dd07f21d8c42c46e18dba1b842d447638ec6138426e83f90e4e15840e1894d0a7614f45788951159656144f24951804e1374270876307f22534578853d0a7615dc39381c308c2250c22689512b0a244a4a1c3f908ce156439a87412d162ebc695476387f21374270885907f2119c2b084611592250c3b19483129d216642c8aa68ec71cbc4a785fd01a21d8a42cc7270ac2070c38f8a9713321a943ca885900c21f6c1d680e9269a2502013c027161b108cb6d4027804e2aa69738cc09287347c2118cc6922b124c2ae855f09d61d642bd948304062454554894313b61004051853316ee4d645df49158abe11841de89150a663302562c55f0ac22b424a6c4dd0aba187457589a915421e540308069269a253254fcce707be331a4acc06d0f291406068844e804f009c2ae855f0b8a140457b45c58abe156c57c4501804e15842af8ad1004e140427d85390b8a334c27f85770a7614f42bc855f12b211145728a9b953610942168cbf16ca127c5d4803d2c592a6e666849b1a3125662ac855f089e079406887450d5e23cc4a584611562196c557494b92b2196c4ab48f3953e11844a545c587f2334c2af8d1519ce331c24d83df153d1406013855f0ab6171457c850109fe13ec01383f919a615642bc857711e6110c2208ac52af652dc0f48b13153600b45864ac58ab2174c2ed8b170e8923ce2ac83d52636174c58b45c5995e009e5a280270b8a49fcb6947638ba6113a2e2c027168a1d8c2e288478136102a3cac7270386073438f92468ec7009c2ae855b0af22bfa2e2c027168a10142e284cb0ec607943a0844e8ec717142678b450ab207a404b8ce28b8b009c5a28cd30aba15642e284bd24fe1014423849b084e2a8458783df16d2198e269844303d117166698027168a171230ec5610aba156c56b84dd1589171693f840b012e211c21385bb0ab22d34587803503d21d8c26983df16d1009e5a283f919a6156427d84ff0a0217142dd87950802187426e85790aee138429e8663162e345447983f91a2a2c5c1dc84670ab21a44013922103d2110c22284db2d4e33a2013ccd30b760fe4013803b0ec62c561f68b40953716ec58a8b0d07da1d8a331c4670ab2109458c968a8c3b0ee45a285c50f2a198c26f861c91e72f0c01a8763084e0f7c1f68b7d19ce2d0426996ce8c3b0fe4233855b10165b542fe83fd0c3a174c67a466399a6171427d86630936109468c4847884e2dca331c5c5084a13ec68c85c519a6109c2128b830cc6155c0d781ab194e0c2c5e34663adae2014423863d0b761ba464686628f2b2d142e29289084a109c5c145c589fe0fe42338559198e2c4c2e2857709c25a2a348c00f004204ca2e2c62119a6119c1fc84fb0b8a32fc24f8ba91626331c27f8b450ab2)))) (q (q (ReplayFast.packedGroup 6 0x4dd41df4acf9f160a848974acd946a0b844b14acb929e0b845134ac7a7fe48c2562c28104fa0f7630b836884db176c34683dc800b0a3c15f860d18260014136481d884a104c8c247bf903a1efa561ce9b05fa3dfa55bcab71e7a09247d84ab7849e09048044ab39566093c120901295673f141248f3e9543167c5504ab185b20b8449a4aaf81a2032c2044aab9c1e109c7c5497592ea3ce41248f9092eb093c7fe4929aae60aea201c4030f55246e0a0925728f521ae06782d2855f5ae433592a8852f0dbc14c886b052d0aa61b782a9053a0a8a154c2af1ede0aa471d4909925225d448d806d121125d6035806912e924a6502892900ce2602414c69910512aa682f83011d95254e4a98fb4954f1b8c1b64aa184ea486a54fc433085a435a54dc40b152e338254cc61509fe102a54bccdb25b2101a545c03b2a0929b6028825900fd28be1818309061a3b3a4fcc9f906020c1c86949f99df60bec76e49f5844a0b4a1bec16306fa063227bc4f724950a9e13e80d5054d27a62c7859f0cf5279e0058039269527961288f50904b0b9c85d46038b321644301480da46239722b9c14d0d32492c19b8225068905d60ba847f0a1111361028093089a1d043189206838308040da40f580765af2077c0ef038203d2256d317095a203441244f98a260fec2b993cb09f10d36390834c93b7092c35241fd88c607f24d8c3051ee126be2d883ef0c1d26b62c685990cf518861bd86208f2f09f404a87969353090c6c244fd89fa12224d2cd531dd1268eaf38bf492bb07dc9ee442b885610a4732495ba28e45041f2913c92b317e42fd85a892af53fc0f449558b3a16542fe4859884a21624a9d55f21ba0c0478549518b7e16cc889494d8b6240024a5c42708663f3248bca690c462c2a48ac5970b1e17f2487c2132d0924361d181452b5623ee347833291e71d440a092432aa9232e9d981b090eb23cc2da8c63188e232c43a83a107460e9453782e714d923ce665842d1971232e66583a50742537465984131971227e00d800b026121d601f82bf186d21664348427084639fa405c6bb26411ef67a98cd8830707dc0fd890e830306046fa81831c5d1d8e692876319f210646614763998633243b1476b8ace15a42d5476396f210cc6924727807a1daa38fc74d25561f54afd87d2810f021c110457f82ea047a110c71f0afe15f4110826c8e3f47fc38f87990b061eb413647238b6609448db9399187d1c7e59a91fe8cdf25f409189be8c430b9c34286d1109e1ef43e389548c3b564406d96b4896f05c4101853d0369119e33786670b5107361d286330e89070e10080b5036d05760f99290804f157c38f81cd038615742b08727004e195c0ae862108ce2b3430e84e1134a2b6425b885913d112de2b0846702ba1574310855f159a138426e84b7004d16ae2e983d4896f4cd433b44678b5618840ae80270ac2157c23384e10d762a6425b94c51015119e310853b0a72119a0bcc1790ec5198e01c96c48c43057431045c589ba19da2adc6f92702523a0aec5ab004e12ec0ae4559a7020eaa223c0a317fd05760ae80270d6e15dc277415d8ab6111c0ae80270b5612ec5764447804e16ac25d844702ba157c57244478b56009c25d815d0ab215742708aeb154226a401386570e4e070c0e6871f088e25322acc4e10b561714013444787e239e20e4c17b0dca0da20aec55f0392156c0ae8af88393057422390e30392057401384930ab213ac35586bb096e202ca5b858d0b3218c433d86d90a761d140eb857a8393009c32b87230392070c38f855f13b6266c092866312ae2ac429d89148cc70e2433144d78ba652da223c55d193e05760ae84d701a21574223480b913e2c5466344d782ba0754249802709ae13842bd85c58a7619da26bc8cb02ba202c26b844907fe0ee434a81e50ab2009c32180d1004e156c43a85a90b8223ca26bc73309ae1712405c1e503c215643a288fb0886202a47dc4db0a061122465c15d088a202a44fc3eb07e22cca2d5cb0d155105762d5815d004e202c46586ab0d7623ec2ac8b0d113e1d1427f8aa891f7156c22088f3896e2ae2465c4930b5613ba44fcb13084a2c622d5c4e10926009c2d586768cc714d49f793368b57198c013815d09c2438c32b87270386073438f853b128615ec0e8813b0996113c2d589e11342216609295d28cc7057427088590cc614ec2bd81d10276132c22785ab157d198e270866290b313844a186638926119e33b802682bb202c1dc815d0926009c2ae8467091e132c010844f0626170425b8ab488cf15742338ab488ef1704339446788ce16ac22783cf08ed16ae0138441277e12de54f83eb096d11de2d5849302ba119c0138559089e11dc1d18663294e331c68a83ed1195198e22784d10ab20e8c3a2861507a216ac1f583f1197e2ccc44f88470cc511de22783d10b56119c23b83eb07e232fc5998859113f15e41028cc100f6126401d8ba890b3113c268855907d62c4c3a2861509a60574013855d0af61bfc373943d13622c0c4fc8a8b113e2c1223bc44f09a20574013855910b22c4c66384770e89216622784d10b56124c0ae8467004e15641f688590e8a11dc68a88cb9682127424a8bc31a3e00ec2bc86631ea6065c09944778c2a0ee42e0847690b32c5c3cac5c10bf916ae24984ef08cf15742ad84e115fd) (q (ReplayFast.packedGroup 6 0x4c443d84c30cae1a0c3a88bc491cb131421d854509d9236e3a88f5903ee050434184c508760edc46d86571cf201842768c4b266a2d5444548db898a10ec276802300220eec99a85451dc510ee21d8902913340747af829520d914561c191e48877221c21d85a50b2619d41c194410faa1e044738515113110ee2d285930cea1d3421d451591b6239447888f90a2a548a473c3830cba1d241dd94f3087607dc3908b630ab6236c28884c30242147c473443b804600441dd817d2c7a04c421d48e589260eec47284c309ba0484476814112092da606789f4966b1d2c95692712c6d236e2a08b3491770edc1dd86830d0a22ea45ac3b7077622d45fa88da96c70edc1dd86830d0a2da2473c3b707762d8cae388b991ce2fd445c47cbabf21f2a5dfc74d01e52396472854711312ebe1c4960928412ea63b685528df31b3c3a686f886631a3c1984b838abe157423a4087805e021a5bec5bf23fd2dee2dd860e844717341114a2f8d9225d6399870e913725d4b2f48899136188444449f98a762d92474ca2f13f122ee45d8bf511d12de67ec830121dd2dde03d8b5496e7188445d4b6f883246e25b4c88917ea22425b2c3b9077633ba1bec0a306f92d3629e8b3488a318d41db83b901b611425a2c1d903a606d259ac17128012cce1dc8e5c9643036c8f64b19a86649aa580ccfd24ce046409d4a9b8c9e12224dbd21927fd2176a788e1c86c70ddc42e4185a67a4ffca6240438086061430285d32a1e59a44b894b727fe036c31a859125a205341b19351242a0bdcb33833286c756a402181852cd218142e994b72a1e4ffc968897101b64b6431a94490b1e0a0ca7684e1074a05341b189b7040256ec54d8af914c92a6e03082dd0ea6039c4e549b7840201844be8a3326fe26fa1b1cb2716020d8c082833286971b441a541858086014c58c818501010abe6108a1e830b4cf490c8043055e4a7c0c285728d3f3be47d1830d22dd061615786bf253e014c03f803b030a1fc45e8895307d6287a1afc35f061227e21afc35f1d3e0bfc745435f85fa0c2c7c142afab4a1874b5a933d2432053402183a50d3e2c9c3d582012496014c1db94ed25b22c549898b57242a51242ef82af06be4fec47dc39d05750d7e1d282eb06be4ba43a28b450eb50abe9258211055e13bc47d82eb136e4ba247dc2f724fa2a6a34fc05326263c421fbd3ff184e0b4a0c2cb210c3a0204029931302020edca76804316421874b5a85df2b4a486458a933d029a0204029931300fe00ec26583f709be23ec5ab921504220e94100818524960abc67e89a5166a2bb2157c755055e5ac20c2c04316425ad4ad2861d01020edca7685df24322c5499e814d00a64c4c03f803b09960fdc26f88fb04022d5c10883a50d7e061416592a8830b0e740c2869e91f74b641d2827b166607a45808363198a23ea599cb5704022d3447d86bf0d8a1d1493486db0aa21a7ea9d8b331d32093c34f4b4d84220bac1af85a90e8a2d1635b85c2966b2694599caf3162354944f843f796424cf4b5a808100a64c4c5ab9219162a010c96c95a50bbe08441d294ed076e13bc1fb827b0ae60bac1af85a90e8a1d6c4dbc6710b850fde590933d2432010c2b98b2124320c84b5a808100a64c4c5ab806107822c444db8abf160e07e43a98b33166a0fda599cabf049e3e1c1f58f8a96232c8490c83212d6a0204029931316ae2ccc5888b35049e2aae5558f86966b393c213911296672ae42f5913896231d4403083c103fe2c444d08a9106e2552a590c04300a62c669ff8c2705a6033c040404380860202247c64b091d2c5e1c88eaa962b176c34c94b6962734a42198b7a962317ac1fb49ed8a2614b429289ec8087010c0299313068a5972587d3610aa5283e219841b19fd279e414833a92e3176c34694b684db5124204404380a64b4c0218d7904da280436386bb0ba659a4a5b94b90b1e138426f8d6f00fe4c4c4f382bb07262c3c4d2964c84db010c068805325a653b498994490202075c13686bf0d8a1acc4b884df07b6165c2eb87ab0e8a102c54c8503098525c6136804300a64c4c5ab84e70d661b14068810103ae35e403f9657242a5644a76833b105225c43168d79141e0bac4f34a0f859639b24b8c7450c9a2c42136c0431af22804029931316ae25c4ac88975141e132c26f826c941f25f4ac8805300c20f041ed8a2d0bb648fc56f8a0e84db5644029897500860344989810103ae35e45008b571ade595c96994ed076e139c64c83cf04da2c3c15786c884db3aa435b8755161e57a474b964c8087014cac894ed00c2543c13694c507b2309c270859926262c4c362923f1ade010c7f28b1512f92c4e90a84e100c235bc0218fe512fa2c4c91f8b15ab5a283a589c97d1af218ec09f8a0f2d6e2c4619d882905ee0d7c1aa82b292a7557c4a94b0f937e549451b40439ade3aa422c8a7305b2010a582cb051af12c3609f944c961723fcb054ad38b7e2b4a582d5a9014e21aa581c2e112c92c0619593ea95fb5724094897295b32b644be4afba76608040f481010156487a57cc2dd14652bde21284131f512b769ff899315b92bd62c78b2095d7288c22e8a329233246416d89cc95cf101c72e4adf8d0e050492b935a95bb48c41674ad985c22442201c0d508052b5e7e98fe71f6616b47d84ad58cca19ac2d44ad3806e) (ReplayFast.packedGroup 6 0x229e0138d04912f009c6894893804e3372448c011057a007497e44818b4e1202437c1f910dd223e9e68500832307dc0c8488da82e1eda445c21513a922263a694f2910f0e3c453406f87d201ba106cdd71831022e106808a910714cc976488183da49e22ecc5d9260d055e0f8815690ff084c43dd0251ed121e600e82db10ed21ce06887aa8ecb005c108800f0ec9098e03d826290e30b6400e48658812397242fc757272d20ce16b801c8fd31fa400e821305ae0a42411c42322911fa66bb88a8898f0854108833186720cc21b9c02719450076457801d06e6584c3f4845d10ed0dce00e84c7068e084ca99836f056a0dca263c8af042a08441099489059a1cd426388be8fd31fa446e401d803a23d2400d69707311fe60b181fc8fef20a4275437391520dcc45f47e981b618d448747e58b2a08442ce86010c371b1c12e401d8b2a22bcb0982110426522416681d50b4e596400e94811cb9007639782130af6397430d801c8f9f3b247b7830120b91d9e4008fa28deb1e2c3e983a6869b45ac7cf830321990c761a6831c887705ec21d46cd802203441d1814d0d3254fc5938ee5011e0402365c75305c203ca1e1c3c30fee204421f87252a811a1656394f88ce70ba41b6462b8c6a264a313c5d504b24b7a2f9c4cb267913d61b4836509cb185c5db44598d561adc3a244478356024c9ac44118b9616cc12285f283030604208909b081e42220c0d0992142105c842417f830205fa21dc21504261b941b643bb95625a3a1dcc14d0d3254a21dbc7e9074d008e0118db707d2451a011c3e307c236fa00fc493185100661f491088023221c00c8011003e01ec469887900d213d200fc447117a221c469801f004600441db83b903ee518446f83bb09c2138c475813711c60f0c0938adf1dfa0fb478643bb876e0ee4a308887003e07dc22388bd027e234c1dd88f70ea6139422c843b00c21a3492784da8b17254c4808bd089eb007c1db8b550d8e36942c58da6888f234c00f8447076e0ce4008801900fe1b1c5aa446b85625aca223c46b088e237c46983b707762fd447583b90786442488c8419224113961db83b909ca18ea235c019002221e403d8887076e0eec5fa88eb028211ac47b875326f6234a235c887076e0eec5fa801f0046004427188d311c613d4034846b1b4a369c5a6849d07be04cc77345a59b4e0f846d8459387c60fbc88f458b87be36aa27ac3b70776447488783e31b591396a3084588877237c45e88f7278223aa1fdc9a91fc10fe6347833486c71d2c98b41cf8cbe5a620c5c6cd0d96162a00fc87b031610ec1dc83bb11821db4477801f11ee073c23583b707720eec1fc88df08aa0fec8bf83bd11a5073e1dd83b9039e46048c584132331073e47e887b0cbe10ec2d285930cf20ee41dd91c1081e473200fc01f07760ee40c588c10eda21ec47e843b0b4a164c0e7846b266a19cc481865b23be4734212919a839f073c1b188de839f0eec1dc818b11821db4477887b07f60ee49c388d2803f21ec21d801f11be225c01180110266221c0e788d2803f0eec1dc818b11821db421d801f088f0ee41db9460803f225c00f801107720eec05d887901460d8c2358e611cde103c73a4363876e0ee41dd83f8831710ec471818b088e18ac47e836316e5062e47e818b09ea18ac2238889169a16942c9843b0ce61394298865b0e921b441db83b907761a0c3428767116e05a437a918907f222d2272c5310e92583c43288510879111e3fc87e5076e0eec5fa862b0a6223f432d87490da213d42d285930876062c33984e5169a22442af87cf1066189c1db83b908922234223918889cb0edc1dd8bf5087613923fcc7e50c5623f427a8b63169a0d8c45d46f587721fe499d881b10be46fc21286f48ff3106420791d88fcb18ac29888fd0cb616942c9843b031619cc1dc87e5238a467c20c91e28fcb0eec31588fd0cb616942c9843b031619cc2aa8b33035e06ac1bd91648f9f1d2442f960e86c71b440ff83628c57062c48144f586ea23f431585110f9e481427a47cf831605f4684462b86ea05f4315818b1a1118ae1dc84518fca45648a4841722d1062e0c589f90c55111e1de888a8317208c31587570876007c00883b707724cd4223857b2906075405d844b0316223c44688710a320fec22b91b8831710ec290818b10e6236405184571ced062e290818a888f21ec288862b266a208c22384510316225a223c8b10c564cd444b85111046111c47e418b86ea07c447e875102d20ea43ec878f0f9e062c8e981251101111e1ba875102d20edc1dc844728c2237c3fc845311a5111e43c91f7088d21ee21d88e2904718ac47e843b0772238499a88930a66397404f837509eb07c4aa784f48ecf0edc1dd86830d0a22e2315c4ef087710ec47e456d8eae1514a41443b876e0eec4768bf5119223dc43d843b0772312c1fc88f91c12037c3a788e50c5655dc2b68513110518ae1db88270f0218ac5aa8061110e2c3445e462b90461fdc41388510e9e21fc45988c3027e1a148289513238623c44ed80290ece01bc31548f9803200441db807b16aa234a478c1f92a8523b627688c990f610ec26e88c91896586400c8011076e08145bb445988b2237a473c54b0985239629f8b6490f721ecace48db840202d4b23487b90f64cd421d487b91b6239401180110776))) (q (ReplayFast.packedGroup 6 0x1c7a944b9800e1d120f4c00703d112463a4960c879707c41ba936f25f5082e0f883810dea055a0f1c007032648ca0a9c00718460f620a8c64918f501e62cc85910c01010618c83ca800f01e45b387632ac612e40208b9d02a2054c6058b8d281a1a743638b7f170a2fe4003849f07ca2fac25a87e10ec217b20a9c04102a60c345ed8b4e82a701045ed84b916fe054c1278c5882a712e42b18b7f02a22f3424892ef096a1f843b083e1000e53349634151892212e42b3856902a62d24980876b29da05445bf8b4f163e090c0038b85061a158c97781e282a712e45ce83b518162f545f78153171a1daca76849f16fe2c8c5c2820b0fbe0ebc5f5420b800e082c418860b180d2d2625c8bad061a33c258fc4b916920c3458f4563897233541868baa8973328c03cc07916ce1d8c25d807929de010203cc563181632ac18384b918ee2f34088804116ce1d8c25e94a129ea2e2436380788ac701045b387630ac6159c5a98be5061a2e945af8be5061a2e945b3876300f25b1c5b04b5396ce1d8c184830b171a2e8403c8c3d16a52e86184830b171a01045b387630ac6159c5afc6c7097a13a239dc2571a4d12465b3876308d21244a8a8b9c87971a741a041e387de0f2c1d7404198fe325c0f18be1097231740208c9b061a2e840888b670ec612f4a50456580360a0a0f1c43316bd010625c8c5d16ce1d8c0f1873b0aca15a43248c610082086c19a920d05ea006c5fe870b1762163c2068c7f192e10646434bb18c922d9c3b184bb0cf512e625c82fd05f60bfc6058be116ce1d8c5d886bd09764b8a5d8cb670ec6158c2b28b4f00f21304a6a8b5289732ec418284b918f2547465544b9976212e41828c9b19472d9c3b1870b29d512e65d8812105ca2d9c25c8762987353dc093953697630b945b38763176230e45d084b9980212e25ddc00927f12ec65d88bbb17c92ec65d28bb118f131865b38c610ec5327e35d878c98732d9c3b181ad1871318625d8c9e97fb2f845d0830718f12eee5dd8cab05f631da5f9c5d50c012eee181830918c12e762b285670972533c5ce8bba97b7158c2b386c709d92f5631e863f17b62ff2305c60b0c1a2fcca748bd497b7538c5ed4c9f8d764b8a3b2c1f70ec91a1e34382e710da0ea25cecd1d061a2ff225cc4b9179a2e341818b9c897312e463b8301181531be0048c6e970b16bc2d98c0a96cf2d9c5c28d03082e333a5c2c42f083a32da5b3c5650ad24a6c5c28ccf086a2d9a5c2c42f08622e1264ec52b0e85324e0fb8c75297a04fc10d85e32b7e4db2646c53b2905322e5998bc299073e04186945e8a5f07e4091852f2846508263ec74d0a6e028c0c848f184be0202238c0392b42009407c88fe8213042424e84708763170435e83b084c7007410a821111e2098c15f8f391ffe0c0c7f64879886a423243bc30d1d991d960a0841e84c7085410990311e960c0c81e401790ee098c00b876484c721e400b8263068a23c2631d059214e0c0c7b4401790f2098c00b800f00f6318a634c13f11d9318e6348c63110a1fa410a80210426003c63e8f711eba0c147448131035206b47068f6b086a3dba63ec06918fa40bc5548131026e06a42498e3d05262b4c8474c7d80d20c0c186901b1d6a04c409b81a9092638ac1498ad320ad31a610a837c98c708446aa86c718c523c610a8595a0de3d7c181905284c7098c44e82630b2a167430088f084c7098c3b2c5950b3a17f43b24263802e084400786bf0d76098a631c2112c890df66ac941d1b0507be0f7853706f9314e3419582989b3b2c75a83031d11312e2e0867a9847016c61140f1814603c2623cab1036530fe04e8619050130de7d283051ee930a606c8024983f02c4a2946fb8e9a188c1c386fa983302dc05789029827564491596b480bf16742ea85d300be00925ffc6d90e1d085e047821697ef4a243b64be98e721cbc3644bc5824e0504a2383a68bef0e5c0dc45f58baa08442e086b52492190c30b85a88afb17dc2be85f495f7175cb46401180222bea56ac01115a92f0e00894029543004455040f5802203d24acc01112b1119e00884668cc7004433146e180221b820bcc01102f1232e00888ca976b00449db4ba780224eca345c0110d152df6008936896ef0044b5c4b73802238525b8c011277525ae008896a82db00440b642ed80220bb2189c01106252d96008939e96c70044a3a4b4d80224e4a59dc01124d92cce00892c0961b00449c54ab180224f824fcc01126c5276e008921a876700441d949d580224aa24d8c011253126a6008928e929b0044917490f8022487a481c011244119f6008867c804b004401245a9802216a218ec7d50fa21f043e3831c91ef23dc70f4901a4622a5cb2d96a491fb0044924861708cd23e614f82a11cc923de14f82a11d0523d64d88f5c91e308446aa823f2cad23be09d839c91db07dcb29487190e22272475c39327290d7e1b7835e91cb09044d444a98db212a2471c037174d23862e08cac91bf1d447ac488d8122223246ccdd30fd119ce0b9867291a700dc5be44fd8c9e13f20ffc5bf1299060e0ff818288d7024423544038c5a100a013c027176923260138c4c9187009c65d48c1804e2cea45fc0271a1522f60138d069177009c60f48b9804e31a245bc027191522d60138bf69167009c5b848b1804e343a457c02719e5) (q (ReplayFast.packedGroup 6 0xa7611d8ba7121e07a2082c2a30ece0244143861b007202f40828a6d27fe186c37582a30ece024414e8287019e4ddc16980830c6649dc67086012b1e0a946678fa0854b0a741438a6d020a033c16980830c660a8c3b3809126ee186c67093ff0e6a2ff493b86eb054a0b747de84391f8d29b6151861b0072331c53686eb053a339c1528fa119d30fac7cb4ce79fb60fac7d94cc78c36331c14e958f04aa3e12663c29d054a563c12a8f928c371bac30d829d050e59e467382a5198e357a673c29d1ad60fb47d946eb853a3e741528fcc8c37041437582a3050e033c2f4947f05a6339c04180a7109a33a467c861b2c8133e66aa82610cdd2e3e3a981908dd70a743758cf92ae11bae082829d28fe1bac5c78cf9aa060a946af8cc71f3933de26f933c971f0a74ac78257171e3e12375c767020a0b1408181eb28fe1ac414e8cf51c160a943758fa099eb086cac78ab9171e26844f082250ea62a1c1d48c75027e1f5455f92f10f822a9441a84df155933ce0ed81d5036933c6399872b0d9106f60de8cf11ac20fc47d84cf187d60fb46b44cef870e0e144f14ccd834a066c0f44bfd8c3210345fe85050c324b245fe958106d11d9e14e8ccd0ecd33ae05e947f018100a60148b3e961b033c1d280b102de4ee45918b0d1816240c4954ce9853a3a741528e8e99cf1fa49bb82d30e6a020c1b482ef16650b7616e8a2297fb024430c92c917ee1032151c29d05452e3e1c289e08f47014cb5a83f6853b0414143829d05120a8414f8e5b207e02443d18b8f019e2ff41698cdf0106029cb20861b19c31cd43f4803901f201d44b58b7306d12ff60828b8f0f460a8414e8289207e0a7c72d828722922ff42ea82c7019e02448b085e90206080467093fb0f5609ec060927f007a1b9434f83690b8219249744ce1881e48c48ac4b8f85420a74144903f053e396c1439571229233146e083ed22c11e8e150829d020a0af4143916d049e2e3c9ff90030f46033c16980a70d3a339c912883919c21042673d51b1a5e370493b91528f470a74150829f1cb61e8c8b6916107ca0fc48a98bc91b811e8e150829d020a0af45c79003053a0a848b685b3049e0a2481f829f1cb60a1c3d18cc51b8133868a483eb22c12e3e5c782a1053a0a2481f8105053e396c143914917fa0b1404891610bd2040c100840f084603045de915922d200f49648a990d3e0da43248bfb22092ff616283a500a203e458f8ef917fa44125c7c2a1053a45b414f8e5b22c22e3c1f895d11b812e3e14e82a122c20a2481f829f1cb60a1ca548039171e370249ccc75127133768a883ef1b713356883830d1dbd0a3e1d282c70baa0a3a64dcc9b22c5334e8a68dbb07c64502147c5fd05171a2c3a24105820a0a1c147828b054a3d6c61f8fc71f66103c7e6428f820a0a1c7d1828f1e9a30fca6b4ccf87ca3e62666c28b054a3d6a665c255268d329626983d68dd73e741f88d5e820b1bac143829d05120a8414f8ccb207e329472d87b7176e165c2c78617020a17f2665d26505420a7414392a1199630fc3db8bb722c245b443985972b120fc41f28dc127ee454a665c2a105120a7481f4cc98642530a663c3ed1f2d331601c94a89987103c7cd4cc18ed608f2554c8ff01791bae3758aa8997f04440124aa99f0a0a8488248f5955223d265dc755197326a43864c878dc2321a65bcf71242242e222dc45b2ba932d66ab91e7214932b648184da94ab05e42854a4783ae0794080492b822a053a379c3f9195a0cd222ec6f30de2476222dc45b08ba291a22dc92b08b62952554c30d155132ce7b59029052a42c2658cf891ff209048324cab8ff632aa657c4df09b632b639687330e7a2d8222ec45d149932ae716906c995351e4a6e4ca78502165c3004ca39f16419c1208ffa90f7413443d4c9b861a3bd264bc64d05e9321e30a840c98ff0c1c1848eca98f712e438683a1073931e67738301218131de0bb817300492d3e5a79442882b38c484284152105318680f92772c69317e9438c5da12a4274207908c98b3051408f43679b860d9a623c33927cd30de4748c371d1d01f6280807c8aeb049c3a983810ae930f613c8177271248a2611c35124cd306e44882d49817016402a81e8980f04743298bfa821318f40844bfd9f460c04868832102420954a48869e97f316ec9854bef832607a25f5c4c129412f96654830318bd2f8601d856697ab2f545ed8f2709423c0a5edc495092e3c2a5eacf231e592f36ac894c30672492a5d8c09903d12eb60f88d0c97573f5c5274ba58812101c30a850a974303e407b81e303d12e7639c85db10e60f62003c007184511c600384708beb001c2fa4afb800e2bea5c6c007188d23f600388fc88b3001c22c4b89800e5aba585c0071615123e003848e8023001c0084957800e255a5c2c00727c52dfe00392388f2f001c3cb41cd800e07323dec0070f792436003890c96cf001cafe4b37800e2cda5b0c0072d1523fe00388fe8c97001c3254643800e190a5afc00723dd2d4e00396b68273001c09c4b4f800e306a5a4c00719611936003864c9677001ca1a4b23800e50f258fc0071675045e00381169563001c55849d5800e4e6a4a6c00725091dae00392da8ec7001c71243b3800e0eca082c00702091d1600389d48c17001c92445ed800e48ea2b4c0071299159e00392328ac7) (ReplayFast.packedGroup 6 0x162423844d581f239cc3ab961911fe520c27584d50ec5382e03f92a0908b21144a64d299c16333e143807f0dd652ac12f8289043600fc07b80f90072333c5db80911a5138364b5890303d1382e37580f700ea00e4082828718620cfc1cf88330021382603f8f789c0f1b94aca420d841a54d4ade8fba9af704141b782d71af50a26703903b05123e4a703c2a12ae9381647f80c09bff05cc0f4811506d937ee26f81349273004c49c45e5824617926fcc35904fd37c60eb81e501f5375eae48afd1355110e9ec844303d1370e4fd962a9b73001c1ed4d7b94f6273453c82d114f91a6e32186790b1a1a6a14fc29f1e891bae03f92a10dd603fa68ac20103652e5e39883a10e6e2e5a375c07f2b26098413392a12b1234541438339014e1bacb5a80d100fe0a1c0de96c327b60a246bd4d1580fe3452694c59705493456a6186ea9a0b1ccc1aa833698d71dac5af4c13974a046a59ccb3905e92f6616b8a74902b57240af47638e0634120c2cbd903aa49542cb8b5e80ff061440a804300fe0af400e8105050e563cad4932b29f21cbc39a8083014e18cc31780510ec62ccc6098d2915aa541c635858a902b01fc0c282872b1e56a4a7c807f1029304e1cd82eb06cd2c1602a823a95f33e547b983051d1919d62ab8553095e1db203fc185050e56a40678af90402040414381852b522be410083a5020a06640588675129a01fa33ac091050e0614ad48af901620af400e8201074a033c082819903d2240c33a93ff2b1e312437546758cea0a1c0c295a915f202c404882bd003a08041d280cf020a06640f4890f08d6302c6d3875501220a1c0c295a915f202c415e801d04020e940678105033207a4481890f0352302c495833b28c6513c7c98d151dd919d614381852b522be404880b1057a007410083a5019e04140cc81e91206243c0d48b052432302c9a7892b0b1a165c2cc8283072a19d4ae5958e95f3061457c8c1300863762609caf9030a0a1c07f95a895f337c40c282872b520414048846b0182510c01c8dd715f21a3c6e982c707320d44927833695f337c414394430122030401c803d1bae0614ad482bd003a04141b7924f0d62304c1a8827b0ae60d141998af90d2613a43388db898270a1c0c28091018200e46e18b052592304a6f8c287073e04126ecd4371019375e14381852b52033c6e1921907ed374e3aa8b529a5318cc6944dc396aa563a6dfcbbd109936e64a987f10846548a6d6c2c5066d369e3b5823a9b23128c5ea4d7797aa129c8ed4d5fa1b60c047844d5797a2254c1f587f09a6b326426184cd09d934ce1ac839a9a57192c2614d29857a0074053862f17d32b545f44d278dc616a2692ccdb0235347624e84a71cf934663258d13822e4b52686cdf91c0e126c6ff4d058e1212e2681d49b1e2d33d66fc8e05083237ea662cafb07b11a5e34b8f071aa20f8c78746978d2e0fbc1f08d488d2f351c1f48efc8d271a5c34985a88fe7331416743178fe60c5a0c2c1851a051ab63aa82bd003a1ab40e68ad4830b33d40c28d0504be089cad04d0b8c2a12e2682c287030a33d401c82552b19340e70d8185050e59e467fc8f907d6355a67ac185050e33d4686967899eb09841128267030a0e9408282872cf220541638cfe830b344c0c287fa91f323e4acf418599ea061468c8075019e0af400e83a5020a0a1c12a833906ae21ac39c8735010618cc3178b331a0608040f48d05003609e40a7839b05e22b5426786549a0b0af400e828704aa21ac0418b330e6a1ce4067807500ee0e9433e8b73022e342a681c2bd003a0a1c12a886b01062ccc31786330e6a4ffc68c8105073e0e6456a82790b8e340c2bc8d049a2733d40c28d1900ea033c15e801d074a041414380f9012211ac58f8d130cfa06640d78bb5022e07a408a8d1d04be0b1c22c84c309ce348e3ac857a9a3b0af400e825510d61ce40418d0b1665346615e801d020a0a1ca7c932b0452089469a873501062ccc5f486490cca373268ac3012189344e048807724b134161d280cf057a007433e811700ea01dc082828704aa21ac1cf8739010618cc3178b3316e62b5432a418599ea0a1c053886b0452089469a87fb050e029c435822519ea08a469a821b265601d406782bd003a0e9407c80911a0a344c5da81852bd9344e14380a72656024467a8d0980ee0302682c10506de26846838abe99eb098467a8815058e099c06783a5020a0a1c7118d05277a0e7c68483989a0b0b1c6824815a5b25ad440a4d0fa5ea047a686ce1b1a6e0fbc47c95611c151bae41e82a10dd533d667a82609a171afc32a4cf5819e040c358947f03d633d2684c6db19f51ae635686b9097134162358d049a0f31d454342df850e59dc16f95b29a0b0e9467d4d0380ea01dc15e801d04f20d4433e8481188a139a680c86b0e6a1ce403a8077019e0af400e83a52a8a03e433e8b73022e195249cc01b029d0b7e082836f05be24e267fc46b067e33ee35986c50971334e6698cfb1b720f7c6db4cfb87ce0fb489e4cf99b4643dc1f190f899cf075c0f2810299bb040c0f29632999f07644b58796998f0fac87b4bfd85ae27324adc95b2caa457c1f0914c94db1fa44b5836a8ecf411c82546eb9be2549c6e783e11bb1186e97a95988047008c66e913c85bb024427a827c854b086c01f81e9121e2d7a151c7550e1d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c84a6d455b8e92156a73fc4ed25ea2fd25bec7fd16f91f8e3f186249cfb44bc886842f225539e6836842520c509de13b836c998f331c8814da39f0a41841268da29cef10648934e2da20a43f421290f688f717442e984ef09da240c26d847b00bd348689a9111084a44aa5c0c11903d12dd65ba842f08622e025bacd2108662dd25accc5508662d62658ce2d007d328e6518e2b07be32c2737c45f1b5138ae7159062871326ec1c48a2086b70e84029835a9cdb41ac1f59062956f08347f2824f04822adc1ef900e95673f94559840f156d2bbe299853715dd05ce0b989f8957b0bc462282f293bf2af44ef961d1e5e14dc0c7d3c7031d02664b580989b7b1b8432a49fb9cda36f20bac51113f605d44f9409981320a126bbd1db1aee46545ea4e6da2ce3e7c391914e9cd7045c2474e65849a3f52730cde3231a0fbc8e74e4fa59e543c9ab4e3387ce44226b8c9c5149923d610d803f00a217a460548e5824223d238fc1f707061c7a41ec3fb1ebe35741238f388d2f20f434b830700450fee1fd88e5049a35c2716cc4304822f72715cf8704823fda712c35505e5026e04d84069c3f02ac05880249b8b104c6e24e15843e296a259c4ed09de12cc5fa49c99c2a087c4e44e1d86aa2cda70ad523139129262c58a489c27052c5da4e0d880e39224e2c3811389382e32194a69c13294c1c489c49bf3440c7c282511b4536c6253849f228534de212842d1ca92006400839e9a570f9c7d34d27a8f21234703476b807e1daa526d53314993406414959117e933fe2cb927e9393299c4c38a5b2c6227225e2c1f71789087e292821e887310e483a4cc582f21422423c3a3121e00940f48119066d1b9e0bc884689ff13fc37340ed827e03b21adccc506b62f7a675c3a103d1339e3f48ad50e1d329e01e8138994b405c65283f107da444a652cda507d636c2616c323029d0ee61dc84ec8687243c1a14bfda35e46441f091d497cf401420c90108ff701fc3fd47af8c2e12e2155d0611ebe0aac8364153a59e1ebc0a94bdf800e32940f4429b97fe155a14cd07b1b0e0fbc8384297852e01fc14d82988ff71fec8464bd79ec241ec1288d86852b01fc6168c55052a2f5a567c345195523e675c830d20fd22666ac83ed1ec520ce03f82a91ec238bc156907c8ff701fc810469385d20e6a2f9c07f11310b7e20a8427081e38ca14fc0351d11041607c85f28173464c99f8f008153353c1f68d4f07ce45f477e849f22e9020e0f0923505a501fe03f808317bd029e06d9687286d01fe03f80a70d8e1fec4198287020a01fc0538083074a02e456740a7850e02a441980a700fe0b7c12b82d301ae4ffc967825b01060a7cb3c42df8ff602a64198287014e01fc16f8257059e041448a85e706a2020cb3c82d301ae4ffc96781e1074a02e463980a9002e0cfcb1085c10d251fce1a882f30b3e179a349c27b06a21a4c19b42df850e029c419808305be1fcc12e42df8106086c11282de9067020c950428d8c8634aa144c699067d057e16b825c810720cc0af88f900fe2f9c1438083074a0a24146810528925acc5bf4be782be564a5ecc099050523e614480fe90670a2441987fa88fb11f42a942898512057c1a282890d8e01fa419c15f06890a2614480cf074a057c143807f020a181404182d311f24caa041c0832c810a26144815f050e01fc0488bb70b1e329a2f9c0f70ac619f22ddc5bb0b7e47a47ef45ed8b821c045b0447186da1b7c69343178b1e17b214fc29f1a6d0b5e2ea8b5e842f00f410b415f82be11c2150c82d01862dfa0afc83300fe0a1c150825902be21ac0418b3311c234020afc07f050e04140af95890be61b0416b887b08be512c271948317b206bc5fe8be7062d0b5ea5782d68be70a8403f825b050e24545db8288854301fc082828705420e942f986c7159f097414488f988d60244b128b7e8be70a8435882a1050e029c639947f19d600f403f8287014e21ac12b8229074a041447c85fd09da13bc2e0839f159e2b6ca1b84d10be61d8c26142d788d61edc5bf42a199fe081403f828719ce17a49278b4f164e4b3cac482a108a60b5a694c915176d341e0d48be699ff512c082836f29ca5622667cbb710f52e5e163825c81eb03d45a5811692571b7c3718958862f049418b48f9850e029c082836f157e2684ac4886b044a086c68342a1a08a0a847db48458dbe0db2238c47101fd0a7e47c83e3053e23e41f18e13054239aa238c07f04b61fea03fc47100fe564a05cc0390172521c42295a0902b2eeca0c4349950a0d22375d4c52bd911c6238807f199d135698186c90d1e08f2238c47109a90b5e16b8a7288e301fc2388e0b2b121bac07b80f9020a0a1c19c88150eb21384a4186bf035e4c141cc8d57042a24aa40ac07f08e2382c19c86eb050e562435f8833102a2e5ca4f8e0920992e5e07b80f91255205623886bf1c161bac07b80f900ea00e4082828709be33fc5cb8b85102a2ed41cc4815850e041470586eb00ea03e407b8cff007201fc70683950122205418b4cff873e30c45dac0ab176924ae03a83a112d607a44ab892b1aad11c603f8471199f562467f8e1a9657185c6fc447188e213566678e0a88e32cac41986eb1c1601d46948287020a029c26a847109d935ee4d9812313f911c63758e0b01ee03e401c809f00fe0cfc008814d1af6) (ReplayFast.packedGroup 6 0x3e8689d8f93061a0c0c77692172189312e89883031f151aa635a86a90e8a190c62546458c8a1bfc6254cd599aa3e127bbc11505ed0aae03f82aa9e9f47d483044458c221024282844503d13c0e18984489cf712ec2ab4e63875a1d445834e43884e4522715c3012191380e25e948293c70e0c1c089e28ca7194c1ed4cfd8a562b02658ce030602390a55bcab7108d326e86583011de921a618495ae90b3326c7ce442b90d22164215919d085a398a4f7cfad1cf5220e44189ee82f305e404d4ca3a3260c0c86b4c3786460d4c0f44ab7803633f40f4497792ee2ace18482fb21b925de7da82ff1eed0d7e1af8c3692973bdc7d0489b9e9e252a329d2b515f509b666d922a80fb09b498980530072194c3a0807d074a25dc754889b19623e4464449778ca6310c44dcb310ca709b4989804f010200e45d0865290e3117c51946539c5609b404080f901ee3c0c27084e30ca601e436386bb1a2609b401c95052626138c029887119462694513465384da020407c9313129a3c0c71587590af6066c28884e302c2014c01c9505013e0184329889b2bda25dc4dd93d71431194e715808104da3c0c35f80f9262625343ac857b00a603dc01c95050ca62acc1068ab7182e400c7c89010a007112c280862d0d85194e715808104da3c0c35986bf01f24c4c4a684e300a6407c1369313067655fc3298f3b15493c0e715826d01024c4c02980392a0a3c0c80986c70d76400c8079484a0073aa450f86852005404e781826d2626014c55995ed04da4c4c0298e2b1e062acc10686bf182e403c808c30d2cc9403e56d845f286e35ba559c08104da00e4a828ea90d0a2acc50f4f039c5609b498980530072541478186c70d7627fa781d01f1e06226c50f4f03a03e1afc7dd8a1f1e06108c7a9d2bd157138ae807808104da18149898053007254141a295ed1d521a1473e8e2b1ea5403e1a28e78a01b05e428746918fd206a434850098e022d22801ce7d1c5540060d1819903d10cbe1d18115065d3f862c693089b230bdcb1d8b369aef3f847444b818b6a045216cc97d05b2263a22ac45514ad045608a8b8097ab35dc5ea84a51b213ff60b88ffc9fff3e642334ffd8a823452681c80d056d33d615f8e84884333d4681842108663bfa7d4c2b71f520aea7fbc07f049e2b4a67ec33702ee33f2202c61108093d9675d84951d8538ee75e8f65212d33aea4586490233046408a8ceb05e538de308840a9c630c1c7fb48799c6e38c443c90889c6f38dc21784311c7538de85884331c6d3fee91882de9ff33d241a888329fef0c0482a4f839ec22b4c838494b9f56252c70c4f3dab9226aa438c9a515491b263aa86c884db3a6c438804304da3974b2e834506761acc36286bf05960e8c308808110d23e0c55782b7101a02746ec844f19c62a6474f8f3c84db09b4b2e4fe78c9219ea4ecc999024627622a8c46715aa15427afcf5f1d6e0c04829426d9cba0d1419d86b30d8a0e8c308808104da3f9c74d8043286e3aa422f8d6e9a1758ec32146118c22342a416c99310593fd6062932b1af13f9e2c38fe7155d3fb6091815a9fcf184430a8cfa9fcb13ec2454f65861a3d927f0c30b1ee12c5e1008b169fa70bfc1848f7a9f8f056c0fc9296882310442d98cd6989b31347b64fc5a98a52dc31888729f773e7c7b44fb39ba60cea6d3cb531b4d3ea6138839c91f323e47b04fa78cd61d1239fc44b089250dc0ea81e10e7d3e9674b82f69f3f3b0418690a69f33185c30986b89c433a5c67e4c4d9d8e0c3485b48e591ca313254fce21153e3fd27c8c45314453e0e0628d791bb24caa7c0cadd1e953de60e48cda905b20b425c49b7936e50da7bac9931eb72a6425c4f59854e3d227a9d5ed143d18fe13a863e9ea3027415c46018b2e163c3004f4dac9a289a7a5ccdb039253727a2c7391e7f1cd479ec65506253ce6a2d89fc9e5f418c75b849d20d13c0e781908a95d72bac4914f278626113a791cb3305a53c5e4df82d913993c3e82c90a7060a3b02781cfe3048a3d8a77dc30d211d18fe11985a8811718fc0454ef79dee0c1c17d8ed89def433c1808ef6996f3ddc74882fd1f2d32ce7638f6d0602416a47bc8f7196d1c7603f8cb28df7147c37d42938e921c72043c293010d232e3f488ca9dd301fc81549c386fe270a772c37f0add1fce15887f2830b0b140c24e258ea254f243fc07f10fd2f0ea448bc29543163c550429180fe0a425a6cb711699276e5b889da85c701fc1714c3d8ca238920f9c1f32501034e0698c3c991b1d5c6464e35806e5192471c07f11c52dc6b0980168ed7086c3b544f988aa13e220fc1f7083d1e9e03f87a68fcb1f944aa4afd89262bf2577c21516e127fe75b8f5f061a41ba062c07f0189106e577853113fd10564f98aef13dd0b7e16f84152132106c71a4ee3860e0c2477740dd81ba07a2156cf63211a0ab47184e7d9cfa10948d64e7da252103c8974d219cfa348276ecebb1ec60c0482b4ecfa11e3d8c1868eba8bcb07b42f24ecb86120bfc7be4439a0e610e483b4eab885e42823fec3330ffa243a74fc2b71d2e0a126c8c4991b22466a74dce9b1c764c7471a4e9b9d36421421990a49d3710b4213908c9cf339e48334e999b5609347c54e7d9cfa108c21491149d2f0adc1a882ba9d1f39fc4fc46538ca640349334e8b8586317a741c65d1112)) (q (ReplayFast.packedGroup 6 0xc2a56dcadb2b2d41ce9ef90729c131aec7044f2396e23c8a70ec72b1c3942e61bf93b088ff150423f44c18982584258bc0b5162d06160ed818495432dc455050af8c2642ba65fc215197d11ee2ce847a82a7174c0a940f5804203d214ec21105391a6e396869a851f08441474b0d81562c32297c38f0a5d00461d180108bdb1c1c2f642a584220a92670c0f719c12e8601e8ba083c707440f1468786e21a1a85bc3a30acd387639a8e1c99cf1d5467344438e7a110a859c30b2a3e47ca5d3c30b242e47ca0dbcba7036d41fe097812d00490e3603f838d20fd232e10188ca85ab4e844c3426d84da0b527f5c0c5059e3392750cea11fd542be1649254a153299423189329dc72ccc914449ba31e3f2c24d8ad28767086c01f83b299ab4e84583430b99aa3b8c7ca830b1d193eb6a3185ff10793e168988fad1f1531266248f84a14f251ca4250a1a0c241bc1858eb69ae70454178424b849635ca79ac1e50e821eaa796c7ab089618c41ed4d59861a35625bccb791e592ea65d4839c98d70ce413082c70f2122b661e88ad18d513268fd8024867b1a0c0a0833d09913a86750830d1e69426e61091f096072c0c51b4ec5a1523b1424f90b2a1334d541ce4d87aa3e361a84bc22716c9361e098839d021e2a9a21cc4391b0d1fde3fb833e97e32bbc1b4873317e13ed60cf819512993ec600694b09433566c27541ff943207fc7da85af1f61252622984611291422e19283550971420e584846312c9035606a844e9edb3bc4186914a9947422c5698f6c8c7b328c7d544758c7a11d2840c3a105e141ee1399046a0eb3c1c18090d88f7b1ef40d85073802e2f04331506b862a2d2a834c261068941963ab9482a01303642764fd39efe530a6f9cfd320120fac1f68df2a0bf55644b2502fa05e06e27bfd2d91efd035eb4380d701b60f5a82cc4e1067d41567808f1d07de35327bfcf7f2d6a1634ad34f719e020c348c942439ee23fac1218d94a0a71374a02501d833a4072828c2470482359239fd4dd0e7d413683b90a706123da2563cac729b9326e64d830705f63b5a3c1cd5506421e0a825cb5f04c11e0e3c188e4a08f224416642ff85fe3bd48b18305219540fe129824f1acd330e91882b28d431d3c3504ab39e622acc661503d840a591a7adc5771eb540ee50f82e112892c8696c8cdb164140c6b3684992cdd40be09b810f036d40ae01680351a7d40a61098229058e0a2a812c2610672530a0d0c1a124c52cf605780b7004927b61908b3c91070bf47188f5c8a3327b428c88829b0f3d8483d8d8720e646dc02394caa0430ca419f40dd98160c9c06e4f7fa5b25ad44ed967105990bfe17f8ed7061643aa17fc2fd05fe3c825f8cbf11ccd3dae0ed81d503613cde10d803e9bcb098419c8b5e86a707641a983369ab737947b490a304a2363268ec891245127de7b590af04a2363a125cd5b13ee0bfc68e8f3704963dfa804cdd107e2468a74ac2fd1d2930a68af8dbb1f3a1c8c8a646378c6e12e206ac0d518513f7602a844e93a70dc44e94fd3a3ae464c1f78de895672b4c7988ad31565356e6b989f71ab52f9642c8309060e57125f1cbe517c53436686952a9f9f13841a241a18342065c0f44f47860e0c247854c118016304231bc76b0c6d24f623089229227244c1ba893c8937463c8e4849b23ad3cc67cb90c90606452a765d407242e1944a1c436183d20d847bb4e67921e0cda70cc4cb09113686179835e95371b6454d4a1983fe16f42d991a293ef0bec1848da104a243ca30fc61f28f5220e4f688829283266450c80671281146628c853313ed35b60b8850890d31b6c5c4434d90d20d326adcd6d1fba092c7a34d1d9ada0bfc6ad47ef8fde088a018c0311c3134367e9952c90d33b2c7ec82fb21dd046608c82f490b321644348fcf06163a5259ac61525112aa60ce8aa8961706940cd8b0a8dc33cc48cb8f2509363c1a287c6e10a1d285e6868d1d23ba399a502c425082644fa48eca21143a24745028b35142d382625f94a6901740244054d639fc6088c8404d6193521c3a695c00703d202540124bb1812a2ec2677c00d28b116962d28d2b1ac116961ef83ed1ac5164e6778e08803300642c985a4a02f109c8e5849d1e3d3e061f6958a9cb30b0c73c4e51a512312a726c0c51d3535261ef8d489bb7537415c4a0b86fe282a378c3cf09cd1bbe377913b0de244d24c5c61124fd03660a580d8930b45048aa841922c125a61ef8dda851b137c146940485a3261c4c5896905a22612540c09d1f01036606c8a808f5f52bc3d785e68033444c00c8da4812f025c2054e459c8a3934218843322693936728842f1c99395636d8398886b396472a9149086a4512809c4bd0aad3b3617f830b1d9939de80b9013085e39da2f0c7330bc140760968193000e009280bd115226a105c894447f88fe319a334c6690ce216a2809d111083a442a722d115222210d47224d459b6a0c346a244898c961222808d0bd1f0e0c0c88b500f85620da26dcce070aa51f8e2db87e3077d1896374862481c7038c8ff4c4b9cfa4454a60910c8c8b1304322860a866b5ad419a4c4995a643da5a4cc4b2181176e10985da91fb174c6dc45db91fa1aa21eacb490b510cd63b983d51892176c19a42d58c6a036c16a42c1abae0b025bdc04716f536ae8968dab04a23e2a7d6c30921f9) (q (ReplayFast.packedGroup 6 0x20a4561436d856202d419f839d1a0a0db4339821513f112462298a5688ab1d543b78869054510e653290d92579107eac3841e830b3c748eb830d1f9500a607f8029030a4cd405a820101be09842f4924f28fe2c9c21c845506721d5481284910bb24eb41488b8914a1115622a8eb904c110e699a839513da40fc4724185805202d4100826128fe040c36f89911fbe530c0c2859705222abc5aa8fd92ce610e24c8c6df04c20c841af46df805251fc13080df035e1b7c8128b55167e301c5ea84c315491b7e0148261040217a49278b271816037c19f9201045a0f6459f449189ca0a8a014c02913220ce436f849128862ef413087551752330497f835e975309841148fb893231b7c4c84b399eda3e5a4c8c26124020d7a36fc6df132200a424883990db633ec06286b304c2301c3aa83391ace18d43178bf7080a317a4c8c6df005212441cc86db0bd25a5c04882612c4a33ea3dfc09127b51b7e13085e9092200a419f8321044a0ca41cc88010db60244b128c3f097221cc3ab903f18bd1246248826100521b7c3aa82b505463ee436b82290db62c6a36fc2610422493c2f4833f240208ac11689f91a1e1d5c7dc449184c2086c1088029015a4dc4158839309220c8460392012d7627b461e932b0c6a18acb498c27157a40342888b550f7d1246158826109220ce406f8fd3167d12461308211249e17a401480ad067e08ac19489f91a1e09841129065191a1d5c3b18e371d1500a6014849117a2510c5de899106721b1417a82f114ce1b7c2f48c6b06d526469e88bd0805309845e892010922037c3628991199221645aa89e30d3e1094014499f8b1a164459c4991856a0984113832118d609c45c44491873e2f441308321187a301c92785e906de027c90086c50d6633ec3b58491175233243c884db002a2fecb1d888f11de14445aa899113c2548c70b899e97530e7405682b125b218bc3158bf71752370c56d877a97a32f441af49fb93f62d544f14bd197a20e7c1ce85e905620984108822d0b8611c25e8c39f050e17a415880ad04c20cfc1ce86c50d660d1c703836d1c6e4304a618bd1040a138ca2b4bd181be36e46e18bd0a1b314b44e54491840a1ac47ef443d89221c8421e4fdb8bae50427dec07f149d35ae190811898eb272c2998a5c967f239403f8a51ab1623944a9802d167d28ee5288a3b18ea26024d7cfdb1f7a35ac02389aea1330ac484c50c18e6a11ac9954e8f84220cfc1158e8e9acf0e64a21839f0db633025e8cbd11ace022a606d5eb05c52cfeac58bd1181a279459f932295ff43049fa8afea1a7548c6bd50cf80fe272a689cf77066d133e2678d129c57031462f4a859c563aea4cdc07f13112646542899b02862642866c07f14b942063088aaea0a31dbc2f0504baa9a262214dc29b0a9d3fee35d8ffa88ab01fc22a8858a07f01fc22a87f09ff7180ca534fdf8bd2412a7ecc07f0d2e293a7d1c3511ae5032682880c89e4f163c79343dda4aa0f743cb4f9b9f36104c7d14fd5975641f27e1c6db1f831d5c38743db95f60f6a4e9c38113a53ee63f485c31ac138ce62d94a6991f3f047d54519ad02047a014d1471de2452489e9071005236da285c54f0855077639b81dd0a1614646474cd58db60a8a64dccd519352a8ea998aa2969316945a495c31c660c0c1ef90be9efb2f2c5b04f7b944e44cc55249a39346492a0afc15f04cd3d5e4a987f1084a320e64190f51fbe0c0479945bb8b764a9a78dc21100ba0092411c429104539563868e550e29385635d8604843f087c70a4e39a65e296a590c0d716410fd61fa88468f7f2a1c5568ab5153a2a4441a87bf23a516de83b8dbb0b6e094c8af45b7a28236ec8b0914d0b6e38e2786c3e31e1938ae76383ef1a8127161bf89c49b3f38ac7cb4d999e36367c1f58d989e370fc41f690d89def52dc7e2859d0cc538ce7198da49c2337a46b283031b3534a67aa8f41057e3da263cc26127fe34a2561d33d0b56098250ecc791f15252e77b8ac3129521264248e1081fb03f456d45178a2e2872477d47911dd37b681f8dec9acf16cc2d785ad1fbd022e78d8d671d2a17244f28f7d1eae3f640458fc29e373f548f0830321d93a5686f8fb9060646ca438c871143d33569d08cd50bd62ae264dd3a11465115622a8a64956f326c7bd8e951f39294e8ae8f1b060e3f22525ca4b0a3e294a4ddc3a3156d145e50d851713752bfe2908afe92ef34341a6842312ed03ae0e580ea9c87108c8464d379a6e390a69ec4251a79396e03f8ffb1e91178638785e11ac137166e28dce9c87390c72d4f15885e106478a4f61891a4b540a2953e9d6b0bec75a49f5818a27d46724f31844a4ffa6accd411ab236524bbc9771e613ae690088e49b430e6c6d04e319812432a64bceb91c623d82533d081192d087e10f853114cd2aa605f803d155142f66e18509974a14226f7d08f20ae0c0c7b14db99b720e726ced117060642f26b3cd671bde0c0c6ce4e65a57e0e726f6ce651bd9432e01e8136a19344047c782fb21853b063b5823c99873da483b83071d8127ce9448cc2883710544f9841a9b7b04b41d9447d8aa611f46de50c5a1ca457417d8fc8a1834fd44fe44c985d21322391d1ab1bc63f2439191ce9f6f0c2ca7d91f2855b01fc1564b4f969e31ba0f1c1dd03c5001612480048b4b16947db50bba652) (ReplayFast.packedGroup 6 0x4ffc068829509ae39e416188730dce5974690809f13f2051c83596d0852b396422741c983fe01f412c825b03924ffc4358adb018a419a0e4c91512aa07fc03e825900ea01dc18b807f08722b6c06881c91e920a4414a80f92ab607a427681470cc631720e4cc3f0392397221ccccf19690c5e03e825b00ee07fc4aa965d01f203dcada80751912312c04984ed13624c7a0ffc07d03fe2d5c2c380cb062e17e42fd87590d5e291c1b3c82d1cb90c5e0ff84390b0d07fe0ff807d0126096c62541ff81ee027c03e8259062e53e4102807506ce19f410a85a70fd2255426384e30eb21384357869125aa520c26b814f169606bc0f4900303fe551c3b1436780fa126c1b3825b0ce61aec36f81af03560c2a36fcd0900f919ce03e807509360d9c0108077018203dc04f82050a8e06ac2758b4b1361126e1b38e73040a01f412d825901ee0cbc18b857b0e561cc43ac8dff0ac6316c98a8da086cf081407b8317016a0ad41b3849b0af61cac3988dff0739185e8c8917f083a46322dbc42f16dd126e1b38317056a30c424d45539912109464a449b81ee08141b3831700fa0ad405a825b073a37fc54c8c4a86cf01f404f8317056a096c3ab856d191a41943b88b4b06ce245493f8c4a86cf01f412d86af1c6e312a18bc07d04b609641dc831727fe21ac3098e50862f0ee403e821306ce006c18b80b50936027c3988b4b09cb380c09a449b80fa0ee407b820504260d9c00d83170562096c12c81151502312a18bcbb7107e52bc272831687732d5c406436780ee2d8c33e80910b0d0d1e2128419234d0b7625c8325171107fe1ce85550eda48c4703407b943201ea038c02b00e105d6a618fdd0479043e02994188117416c6c182511eb900a66f5908c8047008c36380ff00461acc36280290116064c0d580b5007a0804946810f0fd20ce49278103169e2c9c5b1888b2102044c16e8cc506cd043e0458029035203fa045c023005203fc04583b9260a022c44f803d018204d442684df021e044c2718bbb050e1a7415a826118d64cf428090bd13f5022e44f803d01820a1c42681132a3e04d42718493067208fc06f82b104c23f4c5aa808b0dd21d54254888f080e2b6c631863d093638447fb89af005a20243f1408b96aa227c01e80c103fe0ac4143884d0226547c04f812101be0e746c38db913be0d1ca3c927f02ea022a286c74f14d10c5e2cb83168a13558c43c44f5818a0b7a21cc915155e3972011c02301fd09f6140827d0c2e54221eec61705010ee6982871486db151438a43299c7a10cc847422d89720ca466042178a6e147c4ee4023a49e17a4014822d0fd200f40118dbf169e080405581ab28fe32fc70f8b270e2a0b7427a8113174a0a449d88450804700a405a884d045a008c01e951f04ae0ad45408bbb026a493c19f83370e5a2e747018e7e804708b401480231b7e06ac0558201042e1fa401e924f28fe040c5a78b2716c632fc08983dd0a120d9e38a826105225ad45aa8a4b0699008e014822d007a02d4a8f8287047e098415a802304c217a419f9615111a3d2c43996b51d1d008e09a8493007a547c2f480df040a4d3470196192d6a48c4395836913ae008c55985b6845b08b4014431187c646aa116c1a91b7e2134086810f177649cc19f822d04ae0db419b9563203108b619f8261045a06a44268113013e49cc010810f1b7e0ac419f832902424c1447785c308e20e742e389a918f61d1c18889e1030e07140b2961713390c466f981bd060603666cc8d9b21ce0fbc86b402980521b1c06c80fe839303449ff87be81b30c442888029013e036412b836703920cfc2f4924f169e0ee40688c79199a0a4421c899b02a62e3c86743b9a59e0ee20e4c367062200a448a80d904ae02d405982b5067e17a428693ff163607248048aee8a1b0d9c06c8adb10b107267e881c90aa50d9e014891501b208141b3850d251a2eda286d34d052221642488a4e86cf0814014891501b21fa412b80b3056a0cfc2f48103251a03345f88b1a8623036401489150dbe1c5412b85e903822ef4188833f1dca0d9c63c928908a10d9e38a85e903823b9414889c9098613b426586728623493c2f4891518b608149a694831c9e4a24396872b0a1a0d9c82983108dbf00a406c82b5016602d448a8257249e1b7c19f87e509de13b42618829099650ac57747e58e2a275c56384508dbf17a405987e9040a1ac4a41810316361cac066836909920cfa1b3d05309d5054e03f8a6481b303fc01480d904ae054c36387e509de13b462d8915067e05344148d4b169e0d9c36f839524ce239a36fc4ed10521a64277839906a219cc26584c30a7e1d8c93f8e2a8ce70ee4af7888f25362b6c43d8d711f5e41143bd842f1ee10d9e1cd839f05d2387a0a9c205269a054c36387e5122a0cfc944925b06ce13ac4148bf5023a579c70f8943073d0d9e10284dd2c320e6caab839f2672130c05880ab1c3e533c48781171a0a033c92a836681b300a436389150fca095c15894f9015a02cc19f890f0ce613bc2768699105203641c99267098614fc3b1927f1d15036662d833f1052352c05a839d0eb60db4682908b01b23df2339c7e50d8e0cfc12b82b129f202d4102934d0ce60e743ab90652c321c0c2758b610d322f2c3b14673a69a081405680b3121e0ac412b8d050ce627e45b1925b186e)))) (q (q (ReplayFast.packedGroup 6 0x10947854ab386423d2a554c0370b6601fc127951927322742501c23f00f9264601c95a292af5684632804d009e333248ec21b007e4f7c02a805919991cc60dc89ca8e2312fca888135266a2e52377c1e106662c12125c24b017d16d639a8c671855092e25f81a9007a52a403d8aa9049613740a6909b1d963432125c1a9007a02f4049807b15520784a548c6f097a06749d5819312ae092c2bd8e770e5e0c9c60d8ce50b69092e25f81a921363e1427681a918de067403d8193155207844ab803d017a024c79683d7097e59aca4386c713220c9c19c8b55049624722dac0bd0126317a1a6c1ab0e29090635d867683af55b4099c683111101ee03d83a3067e04cc39881d709c604d40d5857a80f7090403d83a1074642ea120d52f097a0902099d6c710ea04cc628842f18a904ce0998241835201ec39b87410e621cf463d413380f604cc04f85b5069904ce398807b0e6e1c441d282410266054c58480b50a6e27f2099c3a5013e1cc403d87370e2209042da852b0a5a280c05a813284835594295905e82670e8485c8be280f71bbc03d8b31026632445ee803f165a310c12088748ddf01ec03e41339c2a01ee01f821b0dde529455986ef0d7612fca5285c1007e086c39e803d04ba04cc03d84ef266a52d2559c02104b91bbea5286ee826700f40998fb100422aca377d601007d1bb6377910722021bb48824ab381f203dc6538f370ce5299ead08a5180a219ca525cfb12b4213bc8f5804f009a080c5f74a47819e0a822d3c5e717b206c204ac0950b4d112e22490af089528668cc91a5093e3c22507cad31aba3e245bd8f9493f7008c1a249df9b6a0c0c6cb49d58046099a208c7e918ee2752122c2450821277663b92cc937b048c4de49c99a6e395a4d7c6b309d52676396832514cd264647f809106463b2a429d3c310a525d62538bf8928717043b440e980fe03a44a142418b96238c3cd87610b7e09041f785f092b3096403e49558b66094461d91b680e316cc12883e9008e01c24a1c3e724c123ee99e924b1fa523e6010808091df437487a842521d5223627d8cda9117095403e41e39776013400481e3033a2532426d26717ea2af223bc8f918fe35da1eac5c10d7612ec1ea84768aa7222c725884d1a42312c2a585430dfe49fc94d93cf0c5a11642a988749117597405780b5222a41b473e8d210a96150c0d58a9718723bb2434c4bf19b1213602f83970f4a1b2423d483fa5963b348638eee905b02d458547e39d1a3e1c24e8f8c8bef2b6c500909a80bf0e5c3f1805f0bee20363f487550bf217ec6b0480980424df22fbc39700be11eeb3581b5a66a13ba02fc6bb18b6017c0da8e090bed017e02f81b58a9638ca02fd335015e02dc2e085fd18b61f8c1cb8d2104b611ec7048b4500be06d223dc1d508f51f9633289588fc738543ba47a58e5a25d23baccd1072e1c540d580b5266a426c42c43d58e0a1bfc32183d48edb3d1c59c405f83b605ac02f474f92123612071c5b901c51c9e60482f68dbf1b6c3ba46ddad5a3c54782841d1dfd198e38686630dae1b544ac468b99ca21e2339c25f00f9198e678870c8c231fa4709920a8b4f5acc85784b88acb08fc03e94628a1f1afc3c6409ba536026c0d9450b80463cdc13044c7837651e4a0d449b9646344a064c0c92515121e0b292e48903086c01f82111f4d11f612c93fe88cf086c9ff44038282509a1ffc1f7283d03ce0fa80690ea25a54079431780ea01f2177c07d01fd0a8603e8102852b3d247fc856505e107265078b9f16d903d62de85bf222d008603e82590392008407a85fb0bf239745238685054103d60e486bb01e907fe84c839e81eb03d4010807d03fe096c56d80f901ee52146448be084c71a3465640f5804201f40ff825b15b603d47c280f71c4e2b6c0558727290907763f48d6081eb1aec0e4402183921aec14a809f039201f403a802101ea1d0479a8b4b0a02198c34884df09ad03d603e825b039217e414a802101f201d403b920704c60092010c29501f2027c0688b8100fa034403a829501f2006c04f80f5039201dc2fd802105de140426b890309be25c4439825b03ba05b4713811f0e4e47ca0eec1c90d8201f403a80d101f2006c010809f01ea07fc12d83170e6e2d2c32a895907fe30bc0ee431780fa01d407c802100ee07a430886e685df1ce45b98f3e852b034403e81c90bf617e40ff807500ee096c7888a470202080414a801b00421aec18b83130806120426f82ef197e3cb439787391c6e49f447d849a8807008418980d10202080478884e722f2121cb28850f0a150c5e03e81c9148e0a54010801b10e60c5c2cf8b7f0dba102a18bca4710e6256430a8b7e852b03440808201039201f412d82590dee0fe42fd85f903fe0a5433e840312b20c5c23e84670aae10aa23ec07d04b607242fc85fb04b21bdc1fc80d102020a5433e840312b20c5c100847d098e03440808201113e126a23ec1c900fa096c12c81ff0bf61bdc1fc80d102020a5433e85f90806256418b86c10d160804523864d08fa10aa263c2b724be24a224dc0c5073e428218bc07d0cfa100c34580d1148e0a2c56a876f1c9a1b5415b8393013a0bc422594b90ca90a5610982b71e9222a20e4c1c9050e07fc03e825904b608fc14a950f15b61e9483342958392255448a81ff00fa096403a807704b6) (q (ReplayFast.packedGroup 6 0x18492881868e63003417487fc82ff20cc0bf873096b336542508d8896a3364c6c7842f1b112d2e385839f04e22f4a589c23f00fa35524cecd891b2610946c6495d807e0674a6e8ac7058a158c1d94905930a323c72e8307120a46448bf8f01083a16dc8c64905882e16dc87d8f128b6f04445f544178b6e46f420b91d08f5b43142288faf05f6435c21790e8889750dc61f844a800b1eb4912800490eb0f8ca0948539df23bd42128ef08e83008407f43b7818a59e4995815686d739a44ce42b38c564caa13fc03f04fd05ce1389229059a089c39a82b302e60daa075c0690f0a1de40759426831f05f4091818f076d121e4df80a114110e96040963487470e4c7e143a184e20d940ed8852856709c415942498d7a4efa10cc9292c360aea0e4cf91143d021e75d84251d9101ee2dc85b32169012e4ae8904807f08645a88219074a0e8401f94dd039221d201fcc3500960e8c19f803f00f6172c43a88e30f361d8412485b10d3a17ba025c07b007e09242f1821b04be121c6198b5d17ba010c15f808700963202243c07b0bc600fc10d83a504ca37c41dd407b890e01ec43a83a1074a08646ed81c8890f086443a8b5916261d045ba4219813e2e6a03dcb5b00f608641d28b4b013e1d046728b4b013e21d41d083a5090d2dd61d28ce496b701ec5a58875013e2d6203dc07b04312d465ac8874890f0adca6e81c880f7121c5d9807b10ea2d442198b5b1a620c0c6014b5b976631c25a8cb5b16a20c0c5c34741804237c2243c07b10ea1d042438b74973701ec5a54b818c8e455a5bdc6ff0e0a1daa160c5d505812d7e01080cb00fa52ac33e4737acd61d5419c87150e1e4c1439b845506bd143e25d850e895f132c2574b2d9ef24b222e6c0470b9a091ca6c44af895e3f9400d8c04963f36c48b24449a0aa35fc82a83f108912c5658a83ed1e192c566a48d4c866f2c5419b4b0d812206bc15880c093d302ec49480be903b20742098419231d207640e91ba93bb1c2c73d454f93ba155c2a784ef19321d543b18bfe93bb12ec73d87050dfe326425c49d183c650622a6c7390a99041603d81048a5f080429741e58fd2277204ac1e50129078e03d81e2933b16c44e8490d874237fa2dbc4250b6d0d8639b8360890f2e6c243486780f62c7a1eec3dd10cd0d9e3ab836683f3149c0fc48ad8e72267213bc33900f905de0bb827691071cdc70e423584761664108858d1dc608d240dcde504cd202e1b78be4888b1ce422240dd874603723f7d26f1cc51aa62e086a88e7b08fc7d646fd807a407234dc3a52051191681282668c7f1c1c40546378866405a2edc2131a5515a61008bb48a9b1cf434d452f84222c320dbc7e9036d0266109809886c319441b0450b86de220a26ac5c10bb5121e32284c088f3084c31f43c98fde0f221b1c45715390d2636d854b072a2082196cad52d250586336969282af05845608157157e01fc5278383065a2ae423c95330bee2782196c1611582055c55f832d069214c455243499342058456094410faa21440ab8abf0cba3a4c26e944515590cb674189a082c341e403f8a4f069227844d081571d2605843ea87d90f021e3c1c080e70dfa54e20b0d07900fe293c1a489e102ae3a4ca6941579342233c0b0832d1572138c99a8aa513c214cc0928157026a0e041b1870b0a761bfc7788edf1df22e8c35c841916ee596c77943638d7e3baa0abc161065a2ae499a89e109c62a94299875513420d9c55a816502ae0d8c3c487191036121c241c4e115590d9e36c95e086c707dc1c0936f25610cb60b0907900fe293c1a489e10a5a0cb21a4c0b519a10cb683c89a10ea615ac0fb838102460644408809f0faa1f643c0878f01fe15340309422842f05b4a384161a0f2058455c8ac10e9a268403f8a4f0a564c94a2085f70faa1f644f087810f1e064437e852e82c30d2435d836320f20d240108ea90bf617e43ac820504ba058410d803f00424d343ac820501f651c40658b5f0d1e0d9a0b0d07913422b04467807f149e3aa405a80b3015a42cc158839d065a11c47038161042e2ebc4f0432d843600fc456832d05d2307401243638d8e0d261b186bf20f23aa41b18ac113420e0c19c874d0a161384030834886c741e4467807f149e3aa42708759040a099c12f807500ee086c26a803f09c61aac4f489ad047a0d8c5ab82bb056e342c31b856906b23d84959839d0a7a2cb21b1c9f901ee2432140c48309cd07e60fc836284ff2ec4140408384fe0a0c0418bb096df0cfcb0a834496db008c19d4b45812239ca59fc4d101ad27061c1838113812cc6b3f8266965b084ca3c94dd19892c8e733833e9617033c7914adfa1364e82478c7fb07d63ba2427cc93147d20660678b4c8f0f04fc3c34811a3ca2ae23e2c89f197d1e1e0fb838125f22eb2224cd5107d6351a1e9c7510ea62aea1e7c30d23450c1672e863108920f4c43995a0828718c4439922b077618c43d581d508920f3c2e985df078221cc915814310220c120a1c63108920f3c276863108920f3c2e985df078221cc915956d02860c164788264828741e435f833927da53dc0c1814326ba2b7c40c80610f8a1e1c9fe8159060a37ca408d56d10220ce427193ed29ee30e40a1935d10321e1c4824811aada497434194f709d651ecb0c8811109e417a582d3ff0bbe50da561cf211e66) (ReplayFast.packedGroup 6 0x4ffc13dcaa50042318213cc06114ba0dfc13c8a8318d2266213cc0211cda419a124c1ff14ea0074124827b04f243341b493ff15b632d471c436981fe222c6558a5c84f307fc13c90cd004639e213cc01d14ea07fc13d8279019e01d403b80f902720da49ff886b219a551456d8b731e1d0da607c80cf04f201dc09c827b0492222c1b4802118e618d40628c6115b62a8a13dc279019e161c358802104f6222c208844d0f4657b45524411840a30bc1b4c67d022a21da13dc6b1019e161c43593772a8a3384739839e84f309e410080cf04f64ddc957427b84f609e410080cf044e4abc2b4839b266a139a13dc2790402033c61b827b10d60b3431785a684f709e41248201019e08946138c3728fe222c96542798402033c0b782790452089c13d80d3186e307c012811506d247e442d84110b5251fc01085c284f709e41138201019e0e542a893bd015606bc8608e1f121a045c13d8d170816008c73b45518402154405592ae8aa308040678c3704f2222c03b8021044e19f44d8811501ae2924297c07f13fd0da6b12859a84f3080406782cd219a09e41a88c3711c90cb6011825c84f3033c166827910d61cd40b7820106d2045433e8023172d09261b7832d049214ba196d675042e0dbc069832d0a5f0dfc1c18a5e865b0804067852f27724ef408a867c842f0e041bf89ca83ff29d400e821703fd09263b7886a842f0dbc0b985a1019e080446d80b5042e1ef20ffca75019e389c53a8249044e211c00e81ff00ee222c2a880cf28d60094319839d26a209c419680f90b3518ce09a8f3d10a5154601080cf10321b2434485c316990cb613882b683ff29d41248847003a0cb407f8551019e17ec5a6859f04ae089c4fc81ff051e4b6462286b109cd07fe09a81ff0615154606785fb169a089c40c85f50aa227e40ff82b48aa351c473282ba865b211c53a89d510322e541334249908e29d400e8809065a21ac130834f0672092401f432d819e0b34138886b0c661cd455093ff0aa20cb41ce885d15b610548ae485dab7221aa2a8cb750cfa01dc03a80cf059a21ac319873515424ffc2a882052462045c80685552446339a2a8d3ff15b62dd433e886b0c664fdc03b8135019e0b341388aa109ce4d9c55e8263090a15443f8480994ea033c16680b511b608045ba886b00ea01dc5b98c3727fe18cc9fb8809050e08fc9188ad710ba1084ad883010f322a7c9128d2f1c82438421990d4908f29d40678e27003a29d42778135108e2e6c33b8847067e033c102834f044e21dc08a946b13f219f481e434f819e21ac1a782cc908f0814067832f044a21ac5ba87390c66211cb0a87950045211e03a8077108d2e6e06782051736309c19f813528d630f491482b50c5639dcb088876987b09d41a78c3d0562217c93f9048987b2d5cb558e48987712e436c8404986f2e1401d803d01f502160428af097b70084011860489333b1424c8bdb1d852be6062922919c91f0e11487c290ef2be443b8ac317630c044774877860621da252cbb12d6512667628499094a42b22c5c58b02ad2d665ac8d8e96db048c7f681ed263100fe01f8b6c810700fc041454f807e153a61ac03f2a6104e601f8138949700fc52549d5807e27524fdc03f13f5255e01f8956986700fc7da482d807e20b25d8c03f1761126e01f849a87ab00fc1ea4611807e1842011c03f0045115601f845485bb00fc16e43db807e0f6a116c03f045930c601f8fa2899f00fc2674c2f807e329a0afc03f02bd30ae01f8ffe984f00fc6b94c1d807e422a3dec03f0f791bf601f86fc834300fc0d04c1b807e3d6a605c03f1c31206e01f881a891300fc244428d807e0a324c5c03f1315302601f8e0a8c7f00fc31f4c05807e33322edc03f0bb5111601f84448ca700fc32946a9807e1aa2601c03f1eed23f601f88fc89ab00fc26a4bf9807e38da08ac03f022915a601f856897ef00fc7cc4bf1807e36425f7c03f20012fae01f8f74880b00fc2024be5807e369a5f1c03f1cd52f7e01f8bde8ec700fc3b145ed807e17b25f0c03f1c090b5e01f82d68d7300fc35c428b807e0a2a5eec03f18152d3e01f8b4e853b00fc14e4ba1807e2e825e9c03f17c1001e01f800695f700fc57d4b8d807e2e3222cc03f08b12e2601f8b88891f00fc2474b85807e2e123cbc03f0f2d2f4601f96d096cf00fc5b34b37807e2cda5b0c03f16c123fe01f88fe8c9700fc3254643807e190a5e5c03f240d2c9e01f8b268b1300fc2c4464d807e193259dc03f1675045e01f8116956300fc5584863807e218a4a6c03f12991d1601f8744936300fc4d8460b807e182a2b3c03f0acd158e01f8562897300fc25c41e9807e07a25dbc03f1a312ed6102875a8beb00fc16385f492ab197c56148359d123af476389551a81205e0f095b68f875a8c7914785906a1f0c40b878526ba0fa49a14bb39c5e10cc83845ef99ae17ba5bfc03f16fd2eb6082807c9013033c4044b7580162dd25d4c391168f09c415a434f8c6a2d1c5cb802104bd0c7e0b187d50fa21f043e3834f063d2e967f0879497470cfc5cfc03f19f52e6e1c98172903319ac33288188e6f19b439b4173819e2dc40b9432f819e2dc49f38225065e09cc435867d172d2e1e11293e704e62df25bac01b20f52d7684b8bc29347137c4d144798cca19ac23c833a96b7048cb0b80e7038a))) (q (ReplayFast.packedGroup 6 0x1252236d33507ae01fc1e281af08720e54236849591ca0c844ff446d9626171c38686d908d60b3c5188a33142a09ac506443988720f5c1e282b90b8e06bc03f88e51e92184c14a40958e662cac04a82d288730f141ca83d700fe2e2447243d785720f5c00f95a887af23941e2839524ce3cec99a801f05720f141b7839505ca499c61283d703f60e9c3e887c711ce0f1a1ebc931124e24bc58c942e878f0e54521836f05ca499c9358c2514b10f1615c801f2b5211da15cc01f072e154c1a2871505461b6c36b83c507760f1c15c879318bd0f1e58d82b4878b154c19d8397078a1c5400f8017266a0f1c05780b70336069448781e901b6251c42c43c7872e0ae43c98e5c878b0e5c03782ba877f25044ce434da0623d94b364101842a040447242a182024e84452410180fe22a200fc201003e040406580d10542150c57342a1803e10aa037c1a90699007e15080cf01620efc05a83c5078e2d8c00f949f24624ee41ca8111120a216200fc2a101620efc05a83c5078e2d8c06681e1003e4b3c0378c5f1fea03141eb85f9080f17ec1f0c6af0e890f5e100933509de186c2a593ab025a17b469a406f81562abc2038b35132624542a1860b2d25007e15080cd078a02d400f83d90bbe165c557802d1fea317a016c0f704c1007e15080f7077e4cd405a8b55076e428c84890851b1a007c1288f68803f00b42d8804701be183c00f806e85430efc05a83c5078e02ac0588201266a0a840818075020a05b44d8843908da0f8405583c504020a8408183bf016a0f1c33e8117184a101c03a80b113620f5c0109335035e12541db8180892b054c80f446d81560f1410082a102060efc05a83c70cfa04549dc810519be095450e43e184020a840818075078a02ac05883bf016a0f1c4d8816d020a4cd41f084398382152c27343e1877e57721e3d3350b461fa45b89289035e576421c88a3114a51b445043c5816a0efc100933501a20a840818061079a0f1c5f785a316e204f421c887d0c7622921dfc201266a0efc1e280d10542040cb1483c7879a06640d7807501a202ac05882010cfa26c408b8f2d02760f1a1e6c07501a202ac05882010fd204140b689b103823cb42a183c7a4fe223c2cb94b6878b4cd456d43bf8202034456d43afa26e3e3c18190c286e706d433b414b933615d40a94113849638c2044c5c10c8616a2001c003075e0dcc013c5c10ba61da2001c0031126230c0a58373116a22fc04480270226229c25884cb091a0c0445c4089829622fc1f788b50ac20dcc5c08089182a229c24a88bc8297230c45b88c106e6052c1d788a70d7e12c426584ea875f000c449414b8006224c2b0837300a622d4989871104aa009c46488bb10ba53244714113893a5b041d7410b822600f498786910326067470f8b63029607a2044c5b1005a0efc3f087610fbe20142ae855f04a23fdc627846d0b0a17c2001c0030ac2230c45380890b1e22c420c88af085e52ec45e40898006229c46183c5118202241f083c7117d02261e288c102161d7c41c8003114e230c1e388bf0b92280c963869d06e612c4a5a88b106e612c43238561083202221e3c3730962158435d8021296a005c4588419105a22bc02f8990878b0dcc00188a70962230c1e288bf0d7652d4458842f117a1bfc3828b60878b230c1e3875f10720f8c1b98003114e12c432385c917da094445a410b91860dcc1e68819112d0226457842f012622f427d84b51685000e4618003092a127424980890216201c3f688b281130f140448581078e1d7c2e4883907c62f1c9b98b988b0315841b988b90b6e22f2044c561004e00f42c081ab011222e22c0c3731a3e31b42e08c9e878b2304013856100724f4c45c400380061f7c3af88052d7e22ca001c3730aba157c1e296bf08de11b400181070b0218e41df83e107c621a458e8e09168121a6013886906e50f1640387ed078a22ce40c83cd0ac20dcc45988bf0d7632f40108b91097e292a459c3c7163a0dcc3888b2e878b201c3f683cd078e0dcc1e288b316822c942e086bb2d3a2cba459c3c5100e1fb41e68373112f22ec65e88be90bb1274b5f45618ac222ca42dc4d10971211e29e8171040606ca085c64102162e0a25ac4cd0e0a2fe21e2c3e1078a12d21b9c8970ac222cc45a830d004e0c0c18488b924e60dca416c419115e024c83980f701f201f408b867c8ac322c421988c2879b15842af83cc878b494c1e2481987c20f121e3c5610abe011c1f183c6901301fc12691fe86c31ccc1b083328f7b06940cd894d10591b2699794508c67095cb0a8ab281d3011c07445a7903a47522a8c72b1b9910567a68acb057a07fa208c65d02462b0a1b4c05301a9099653a81ff86d209940ff8411082a033c31a935125b201f49be82ef245626dc1588cdb0db2374c1a285a11b4510561b481ff04ca01f420a86b115b51056067937d0d6217a40958d8115d90da60ff807d0d62099406781ff00fa4df420a89ab13e22bcc3a68369032110460ff8a2686d3027c177427b804a121452a4265a19a09945768aa508be4e82132c1ff14ea09261028a4683ff29d40ff8249219a099213cc5692779099613c8aa504f6099411489432585099643588e104c909ee35f827b10d64efc130427b8452089c12b9511269a0f64a33427984f23cc4112827b10d509e613c888b10d6) (q (ReplayFast.packedGroup 6 0xa0e06e82398a861ce43978405010613d206ec083018a1cbc39c80dd045b150c2028c5e81bb1cd4039801f25c206640d180dd0c5e1ab41168e2281bb4b840d18199003e08e413080dd0bb108e600f92e10332068c116c94d2b410376130960511fe03720e6c1cd053e3d8a0e6c03700663aea0d2c60b1811066e64b850b1d6a3a22041c55300e6020c37f87050a96150c15c8397003e005c15d8929016e06ac0cd822d034a08e42c685970b320eec35681cd19160d0c3c686950a3108e60d2805f045a2c4c0418397057606ac05b82b5125201cc37f8705003e005c99a82830686301411c875d05920abc16e8ab68473069400f83bb057106961cb82b500e6020c37f87050a220ae432b801f266a08e40d28283058612e4ab2925d0cfe1a8494e885685072fdc67341a584720e5c494801f002e0aec05b80830336069402f822d04c2253401282b500e61bfc2a5858d0b2e166414293b905d250ec3c687bd16ee1ae211cc05f045a0984041801f266a01cc1cb82b504ea1bfc356875d1252005c15d80b7033606944a6802503561c142a585430472078416484b905ba047c26684888473005c4a689b109d108b60418397057606940cd80b7056a24a403986ff0e0a152c15c805f003e005c5bd891d045a09d416282c70d5a12d44d884b9044a1532116c239199608b440d82c28107017c1cb807306ae0aec15a888b01060d1490083151c464ee46de828281070d5c0398397056a0da43358bf701060b7a18ac88b068a0cfc319831486af0d5c1cb92e100e6007c99a875d059e4ffc169920319e62574a7e89470f590d5e1cb82b906d2017c039801f266a0eecab294f7056a098416f806124ba1d441ab86712a6e30e42928fc686af0ae400f805f072e4cd40c194f70776098403080730cae0da415a82df24ba1d44303956d057602dc00b833f121e4e9c1be83570cf2076c0ea88372756176a1bec6490cca2c8a1b4c0af1ea2046a1abc2b900be0e5c00f94f7266a060c9d380730cae005c15d8929056a098403082df067e497433c890f09361d44303819d2ada4cb466d83159f5e1b74183845085bf1d545fb86df05090ae602f839700e6007c2a98c5f05760ad405b879319b64b8436c8e710d7248c400b8345067e3cc4a6e8f4b09920ba4900836904c10a5614a90a51c8642c214ac295210a10a48444295884a3aaa141d3cf1635083e2a986bf00e5020e34d847880e71dd4041801f19ca083c14181ad00e63d3a107c20f050701cc00f808319ca27fa107c06f003e020c34541dd997e1ff2096c25f041e099a087c94720cd020e0398553003e4cd4041836f072a4fec4a3906701b701fc82540958eaa198a041c715012a48ac0418073003e4cd44a38f84812b150c3c992d91201020e0d78395072e150c9fd89011cb901ce00f93350106043c1cb8395025a4fec03987090e06251c0ee80c505ba1fc2039c12d021e0e541cb93fb01b602540418073003e4cd42e3826f0366076c1ab9229044a30c44a387f084df075499382d283bb020c7dd412d803e043c1cb8ce5072a036c04193351f7642a47ac8946821f007c06d808305763dac04a8073021e11da06dc083003e04b41cb8395035e0a0c93380db09862f54b3e40db825a0e54141926703ba06bc1cb8083003e4cd4473926709323eec1378a5d1d9e036ca4f84230e390a0e04188e503ba04b41cb8083003e4cd403f8ce501b6116c3f841dd825a025499a89cf17dd04b638a8095010601cc00f9335025a017c1af920112ae0982096c47700fe42a442c410f93ea0cfa04ac6c700e60ce43aa8083021e0e5c2e182a308aa1b5436b839703ba1dbcb35871524f60254039801f002e0aec15a80b703362c6c5a68b5d0452078408f8c0b0bc1043e3598755012a01cc00f80170596043c67280c5173e1d1436a86d70f85043e03983390106043c4728755012a2e2422a92670b8e18bc0d788e71e760a5452e410f8eaa02540398339003e043c17889ed1f620982087c08311c9025636d9606810701bc668801f00e6020c0879335012a0c5438a410f84b6095400b87550b8602540879050812b30cca0c408380de01cc00f933501060ce404a966b0546115460886db0dae0a0c14b90a91a19025603781ad0855020e23d8073012a095c0d685c7033e0e54037801f025a2454041412d859e1a2a04ac06f00e6007c0d68e230d1501ce15c807300de0b7c1e2819f035a171c0968f4906760d146e98755094a0c9c04a412d80e60f140d685c705be01f415c801f078e04b419d83451ba6220c48495a906f90f1e15c801f2b520f141b7807d0572007c99a83d7140e296c496942f0fa21f1c1e3837d00ce260a1ebc07300fa0f140d682b916b2007c48443c5857201cc0378833003e4cd4ad490a920990b7e15c801f05be56a47a742df80e601bc0d68e4480e701cc16f87550c090b7e15c83c507ae10e416f870d0dae0e5465585e70be50b7e15c83d700fe0f141ca81af1e924b2416f443999da01ce1eb807f11ca0f5c03f89ff003e0f141eb84390e5e1d541ca846d00fe01cc774933513da2c4c1578c9a80e70b3c039852e88db0f1423681a305720e541eb807f003e4cd4a4f85e70b3e239460182c501b62c4c5758fba896b0b1414e446d88720f5c3aa8ace887310e423683d7003e4cd41578cb488730f5c21c8b1300fe) (ReplayFast.packedGroup 6 0xf8e24c85d51516016411d832b028a053491a849b050e12fc8f985951006277c1268ad307c612f499e8e4708623a52252c5f50cce0074914449b849212fc2ca44998baa016411d832b028a48d409a90cb003e126412482410b29126615d87711c8906560ca819f03d1122601b902a806b00d4019955088f700143cc4479867e391494d8e76837306e48d8446dab92119609a8852865f4ebc197445b96fe2d82228c755095110e6230896487fb14ac28e43c793d6114c5688ae1134e52fc571411980fa03e407b8075023204545fa867d13f223fc1e3832b0ce50f9e055890f17dd0f5ea9b925d187225521e3d443185a2f821e2d3d31a190e5606b8b1a86fb0c1c1848ac286d30c843f98fd286bb3ecc1a24357a86e1cfa1aac92b16fd0d3699e825c86870d5427f4335849e16cc2f743159bfa3c042198f1e85bb3b9c16e8ee085bf0b8c15e815685bb109477642d196ea2b72164c66115850926ad48d7900fa266c124815300fe0b24a3f89ca85931d4c5ad4249ab5209246bc42b99a8a357213ec127025225b20dcc27d07da25a20dbc20127561fa470f81b9025e06da13dd30100ba09ea027c135040230da026d3df009e0132155c9bd12ce04a44bc42a79aa2351c7fb8d3e853f1ccc34683da835b0aec15b8391035a537408d4289885e10947e4428388323d9a13fc02b2a9109f68c9917d07ce3742137c2b7187e4ba430c8e9f0ca9091e12d965c826300eca0c8c33026101360268bee8473105c30b42379dca35c41cf8cf8845f00f4115814d249623fc65f422d897a39120eaccef23d506d644c8f68832f09341238e84819b56a45a383ba805b0854016858d0b8219ac338833f24020d140708325064601d403b80cd13760814a8840cd80ee08540688b6327ee0ba442684ea805b033436d94fd0db200b41028083003e16844298aff21a5033604180cd0eaa0d143828747005a007c0cb806100ee03e4a8f8833057605fc4e580e71335065e0668755005a08140e980e10c9219e4258894309da174c657416182460e0442940e1a40241a2066c0830a1e1c4a016c649010600b46758c0306461b6c0f4835d020629b403e402d8c9203840418215019a05840cb89f9056a1afc19f9201068a037448a802c832f058404182ba82c3076c0418161259a065c93380d10196076c2878c12832f19240ed808302c24b3417b800d003e07845f041618196078432480e104fe1e5c2cb8bf724020d140b085fd0059058619f82e9042a0d1433e80fe81c32c2c0678d6a81bb006c1748284818749fc43940838e021c1c38580dd0106520c0618b5301c1030e383870b0106520c06e87010c920854470819706262ccc0da81610d7e139c19a84f70ee6268c3b580c3267106d627684ef106e2bec9fb83352d6a41a20cbc66b0ce213ba041c19707261c2c58080831a4a0ada0cbc0830e16391400f8399010603743858707053e307206ec0dd179e0e4c1a883950e16131c90687070e020dbc04f80832906528c2f9819702c211644e380c51d6d065e2f989cb05a2048c75b8ff5109e29a206ec70b0855020e00f8083072602fa041c649003e4bda039c449037a0c1cb13401d857a0074599401f81ba020c039801f266a06d41ca81d5257656a403e946320ce065c57585f327f60a9a0eac07301ba18fc0dac0dd0106007cad4807301ba4aec03e8083003e0aac3a74197a8c62822028c25f04ce014476040e189da1a640ef400380060382075c0030e51037606e8197003e4cd456f40dd80e606d43369335032e007c0c187ef0fb2075406e8657045e027c11680eb128e2e2c0d2867f03be41da117c833195613b414481de845b01cc0da866d266a065c00f81830fde1f640ea80dd0106195c04f80eb0d462e2c2f1867f03be0a441558091096213b419f8bf51e620f4413e95a127a103ae55d896101d626d20efc7070e0212e20eac19700e606d4336801f266a060c04187ef0fb220ac854938514c9065e041801f2cf24cd403f90a900e606d433696770ea233940cb80dd0cae054ca99938506de0dc441393a710a238944998a45131228fca3b846502de4fa4090809f04de06ca0dac1b503aa065c06e808300e6007c00b87550cd6199436f81df0e021b5c4d481b90f86339411683391712066a116c0170dae1f9433589a904be099c11795a083bf01cc06e845883ab0754388807283ab01cc06e801f046e005ca0c826704ba17543548794834b01fc9e2419781ba01cc37f8459003e020c06e80730dfe1c142a581a5047212e4116819703aa3a6c57c8ce50f2609bc724419780e61c142a593cf0e16150c041801f0572076c0cb816f03be2f645f18af905050ae60d8894d283108e606e80730e0a1bfc25c854b0106007c63781a52b4208b613382610d72408206ec0dd0106031414a40dd81ba020c062872f0e7208b206ec073003e005c06e85c116ee0ff206ec0730472007c00b80dd0c6218b43348083266a0314a88929285073d240cd870b069a297211cc0dd05721644164823903520a0a164c0830c6a1edc9d6801f0e4d0a0e00f801700e6020c318862d0cd2031499a82828573007c00b8073010618c43168669266a0c4c3248239035219240628283aa223d7a11cc083018a4b840d5819a81bb007c11c80dd2bc508e604180c5047221e206ec28301ba020c14fc0c510f1))))) (q (q (q (ReplayFast.packedGroup 6 0x32c445809100fa08fc03a807700c2040456d95b5134210dc068807f03ca2eac7f4833f02360c64ae0820100220f2436688d51236231a0f2c01f0237024408089a113c207b4ada807f019601843f787d50f023fb2080c091020229346b8801f2ce5040603e807700fe0402065c07d00ee032c03f811b03ca04068528101003e3f5a0f2c11b019601fc13b809100c22b6c4d08a87027e23b403e836f2ce627141e682a88237032c03f888b0122008408d81e5003e514485a90a507d642320f2c02100fa01dc0a7c10115b603449ff814f07d60ab43df87fa829f3ba43df8e1a8237032c048811b00fe007c22f81a50d92429208dc07d00ee117c080ccb528ba21ea065c277012256d408081530196046600f8da91395040604895b500c24294080801f1396046451e8787130d0466ada8da8820356d49d09450819701840a9899b0ea655bcab3882f26222902048c07d00ee0404048811904ee053c2c380cb0235053e10284e10289024604881010232081403e8077067e053cb1c8be0829f2d5c0a781191116040404881e50a760cfc3ab84eb0d32101472e41e58eae395401687f6829f0244080813504750516060893917c102460808119040a01f403b856d09c63b941cf833f028a14e40a78be1029a02420a7c833139626245358a690bca298a0a2c1010ada0e7c77284dd012220cc1ad409180fa01d4010807701822ef40488ef7029d040608c820500fa01d403b801f028a03dc080854709c615ec19f872b11b20042080c291003e04640a28b9501ee013c102807d00ea15ec08086c503c90a4600f8119028a2e5407b804f0156081403e95570fd2043c1af41458b0e007c102807d00ea01dc0ed80cb028a151c81c815f171a084c14841458196007c08c888b00fa01d403b811b067e1fdc10a93d316c61a4c465411b96ae1d64359948317d6397208cc11b077201f401094ab028a046c08c820500ea01dc07b8e1f0ad2004408b82971a66555c68b857b19b61d647968478852f051403e80f7004252ac03a820502360244087856910ce05b408c84b7158a2cb459090490dd659ca0a2c11b00fa01dca2e811b16ae48c408c839f1dca212208dc14502362d7c2c3411b82320bd41cf801b052e0cac29c813502350a5e17a814502320e7c14b835b939608142bd8a6b13121d1c2a4432b828a2d5c70642f5828a2d5c2c380cb05ea218457342f5828a161c065807d004252ac0b68b57023201d403b82910a7a2b9a148c2050af634543958cbf1b99057e2a3940e828b046403e80212956081403a80f702be05142a38e1f0af606dc08a8550828b03dc08c8205004201f403b8ee5073e0304047844d028a2f7c4ad415f81ee046403e8021295601d4027815f0eb2079411dc39f0235079607b856909d5057e07b804f023201f401094ab040a01d403b94832aae22ac08d853d1c3e15a408a83652172194c0a7c95b028b0edc7ea411b9dca375c429411980fa0084a55820500ea01dc00f875709ca05141cc8c770236200404183671caa1514af3814f1ce603dc5f0844d06b6007c03e8021295601dc339811925ae193415e81ff018a3cba0a7c757003e051403e8077004252ac03a839918ee046c40080831caa15142728f49029d046e00f875709ca2d145ab92310236108472d89c682372d145ab92310235051600f875709ca217c0a28cdb168a057c08dc5450235057e00f8833138e10820a7c9c705b90516148807d00ea01dc0f2801f0eae13940a2856d138d05164e18852821f19f407b8114821319dc16440f5848203d47c580f505ba0c3489840f593fe043c00a96a1047e175411e862700fe0af416e8109028a357407a95b10f3a1ee423082e2828b0fb408ed117061a3e1a084c07f05ba047499e84c5028a3e547c389750fbe201408494991f19051616e8ad3061a445a08ed43706c601fc5078da51f0e442407a80e8821f17544a182dd1aa6047443b410d828a096402c923503c2074c0ec85d504220434195811505ea33ac178815f029e1644328810f258a09c496c823b0bfa137c2708135214d08ee4fc9646821f01640e981e1021a0454195814f246a051412c85d503a6078408a82f50ca216440ec815f19d6043c2fe8b7f09be031486589fe821f045417a86510b2203ec2fe8b7f09c2031431a810e821b17544a1814504b2043411f92350baa165403f83e304763e5443b91f32af6558c8089553075e1284507423ba46a051412c810d0b2a0f8c11d807f047e1754218957b202203d443a9122886348d40a28259047604342ca83e3047e17542de8303086255ec85f443180fe21d46ce43e3847632840728e3f0606383a11dc9df1ab9043691a824110ee043411d42418baa250a11dc877100647ca0a2d235028a1754120805904760cac9a281e1093621da0a2c5d504820f8c02c823b0656051491a84bf23e6200c555424187c6175402c823b0656051491a849921960904707901123e61dc421883ae8933175402c823b065648d47fd887687c70f8c2ea805904760cac0a2923503c2074c108807d0932090416e8f5f060209246cb824d094a2cf415544a580fa365c07d8e3f01ca247c0938906848304d400f8240893317541f1805904760cac91a849910ed0f8e2ea805904760cac91a8493094a21dc1f18d9c894b01649a281e1093717042ff85c10949) (ReplayFast.packedGroup 6 0x527419a4011a03e01fca30807d04aa03e403a80f7047e00e418c90b704ee0044056832709d613b4b0c83c717fa59945f395b10f3248941748223068d0c9e0a6869907e9046603e85e3022a319407c82f504aa01d407b80391f8a2e7408c814d11fe0fd208cc07d18ca178c08a80f905ea3f1401c811910e60c9c2698be0864f58fc07c85e3015a041408794a31aad046603e8c6500ea178c08a80f905ea095407b83f7007249dc2eb8119015a0c9c5b983eb03620b0c20b86bf260a303a193c0f905ea00e407c807501ee02b45b98fc509a6528c5d0895285eb01d4af6825f1f8a5ad4439922b0d9a1e4208acc6518be01f417a8327065603e403a80f71f7a103c46789f90ac604546af432b836244bc12a815729f200640b982b122c10c9e17a807d064e0954894432780fa01d407b823f213a055c15e83f7230e40541b591a885eb03dc03e803905ea0c9c62584250852425412a91831f7a055ca7c8173161a44fa193c075224a45fc0d882551552055c1fb834685eb03e403e807501ee104c0d8807f149e106446789a113c227e42b181231e010ba6802822322e50b565538e0708150b4e007803d0a120aea156c03d001a002c7d28e971d3e180c7989406853f07846d6422d85a60c9c0f440db9f4a167c74f400f807a003c065c2bb2ac610aa01dc6191cb900c655093ff10c9003e0078249018a032c01d899b006217ec2fc967902660f841504031819600c401d899b19ca178c03f812f139607c409096770ea2036c51c829e807709240658031007600f4979802d04590a7e26e82ac84f31a3c2fd8744805b095c01186bd0f2a0cfc7f0802d28dd032e124803b04ce032c3888022819700ec124826701962dbc67240cb8062138c06b4031806204d400f899b054204ccb3c40318062092401d803d28e2006401181350402007c4d686770d7a206a018c03b007a03fc01d824904ce09742ea80c5007a003c0058ce5006217ec17a8b7f25b2321c72e4031849200ec133825d19ca0894065821b0bc659dc3a8923d133500be0188037005e397a018c0311f5508de72a839e843f17543ca85f502ad05ce1b7817313a507fe3618bf9012e24e40f44153ac9e13f479d414b87061b4a099c14b00fe04cc53295b526be55da099c07f029604cc53084dd1c522972099c1330297052c03f8a688297052c271955d2199052e0a9807f070656d4a994139a6be51a2080ce2302ad036e00c80d780fe42a403f80db07020e0c4e5801f0541032e03f8a3e80ef03145cf401980ee032c03f8019003e0314435821b04922da44e28a3a80ef0064065807700fe007c10f8d7080ef032c00c801f0492031443580cf057a01fc10284e301ae26040ff80770272052a065c019018a092406581010122035e435822926562dc411b80d7004508de99582052c8e31cc5b882f504cd040606586b10032032c062932b02020d9c66d886b11162d147244101818a0924048886b04521e5471140cb80320924062886b04524cac5b880910196095c0118e2301af2fdc56a40cb80320924062886b04522dc40658407049203145b4932b10d608a400c809101961e5462d807f09da035cada8ed481af007c06284d1174e53848088fa10ec610bc1d740cb81223292027c755267a0a7c24096b08033024400c80c5049221ac11380cf16e21ac403f84ed04f204044e5401980fe262402784e3009e0924062886b04524cac5b880cb003230ac011401980322dc406280cb0492591c99582e904cd0066065804f04920314435822700fe080410f801909be525c11b40198402013c065821f00fe137c16a80d700310bd61aa942516fd0ba636083550d5e1eba16ac5931499087e03f95b481970314435804f05aa04fc995807f19ee112c56d80610c762992027c0cf009e032a07dc56310ce19f407d40cb857a07fc12480c510d64cac03f80cb029651fc4e5812505d2087c9a685932462214c36e8b4b13a90ba6124825705b9087e03f821f139604942ab8bab1e55052e445812705b9032e04882bd03fe032c12480c510d6089c0678b71029609e4273414b80fe052c4e540cb84920ba40658b9500450ba612480c510d608a499582e909aa138406b95ec85d30af40ff83bd0eb20814062932b019e01fc2708bb701ae02e4225849085ab01fc062824916d228fa156c07f14c10aa63a685590df10a8603f8a6a852f13742aa429182c6502a120c3011a8108ee24a8ea082ff0aec0bf41ed84ce1aec2e0968883cb132ca4c801525aa164432786032c822dfa064c0c90482356a0d8c1a520ce3da47cf82951802330a0d2ce9b2d8e0a52052c0a3014a272a0b6c27d13b1053e4e3813505b90406532952514d50246080807f00220244010814f003e05b41bf8e6d13c257dc55c416d820201fc0089066829f040403f8011012200848368fd728a239b4a3e411997960302080c0912b6a040408c80610ea6039ca9989cb0706046e00f8a6a82334e1441787db023214544c6410181222992008c091020256d408d801114c9046e4cd82d48023032c080850d012256d4150807d067e01d403b806126f24e4409e81210246272c00f8201002205b407b8b6303620e6c1748d0e8203032c19f810111160244010807d00ee053c065809100fe01f403b811b15b632d40d2887f01ee0f9c83b411b840201f436684ec8203)) (q (ReplayFast.packedGroup 6 0x14c451341b782e228a4510869d077a181478c4171946e044c2718a350a22147c0db897d146213740b881e9143e08243ea8813145a1fac1f4947a836f138c51a81b7109625ea0dbc4e3146a13744be81b7145907a61b781c3141506de34181f711e651540bac12106de12da089c1130a6e26fa089ca37022628cc2888757290626fc2998a27137e1444299852102ea58640e8813b09620d9a0baca25143624844bd806909c6137451a8a2b0fd60dbc1ba93a31425044e29689be82171aec4a18fe10ba2173c0ef406f9952336a01fc03f021613ac037819d03561b142bd406f807e042c273403f80de00fc085811309d901be25f806f033a06a40d593ab0fd2064c01f824b015e2ac437e803d09c60c9c4488295029341e492e905f0cba06e201fc4bf03521fa40d58193016a06dc0558bad169e052401f410b83521fa419587110216137c12580ab175a27ea085c71103521fa40d58193033a00f49e9835b02ea042c0558bad03d2008c0678d01007d0d6e1958e3086ab15cc19f432b807a4e941aa803d09ba06a40d5832a86ab02bc0d487e906aa137c37e84b3067d0d5605a89d1033a064c0d487e9183207a4057803d27a613bc363826306aa18744f343558672098432282c51fa50cae9e9871112ed0c9e0c9819d0ac607a459e8149067d044e089819d03561b142bd909b0d8e1a744e887110352005c01e8287015e01bc19386fd07890c9e3918b551852117456042f5877606c2174c2b503520ada15fd09b03610a96012822717850a4633682a285030de41484115822a30fa13fc3e92829088e230836282eb074c0ba4033806601f20afc20302bd08563368450809b0c5c02642138056202201bc03704fd006e00d8730841307dca4741978f06518a0bcc72f088905d60f08610828b065c94a410388722b02074c24d01d1001e0bc8175042a08242b58adb01a2051428881710402088c20080070a021cd423f8213062e040a10ac56b2c51001e0a2856b15b614440ba80d1044610040b88c350402082400382150db2309423f84d90b3a084a10ac56b15b614440a2817501a2088c104820102e2001c0db840119fa573483f821504263ff447e847f016a11ac47895b484471eac39a9340841305d40a2856b15b605e40b8801f0412140443984010446573446b85311189088e10080070a22085427342139c3e084a10acc3501a2051c2b48212841315ac288814502ea05e40b8873518ce0a04104421384022e34283420984022b6c06884cf186905e6296845f13c105d62b5909a828b117c2898ab4823305940fe41058a6e064207dcbbb05a61f12060c97d124601a450f4099816e36f40ce8b84810f2b6c280909a80930e6c00f8398802300e404990730182008407b807501f200cca55825f004a04140088cdb246204542c48147014d004647d80110c5648a2008c0110b2e167c1528f2702f1004601284090dce140462c85d8800301f401c8011012641cc06080f700ea03e4143809904aa2b740198115056a01245e980008093024c060811713f216742d1840b081252ec21d85050a0607a426c8501052a0b0c35f9693073900ce07c8215021d00060089073012601f401c80c1050e026412a8add004208fc08a8001036201ec65980491d5a40b480d9027006656c4594879915fa03ec811404980923fa42128fe2809301ec043804920ba109482b40498b96024c10495b10f32201402490ab076a19044188609081613c45dc849d21190126ad887990b9608243068425210e0ed4a6340018072004404980c120e601f4143809904aa2b7408a82b506de008406f823f00c2055c08c8049000243c476c8ff3206e16e4ad882bf181900061f58fef000240ca024c01120e601f401c809301820a1c04c825515ba055c08c8115056a0dbc01080df047e01840a2817507d600041808ea28003172c15f87a7131e0004024936d066905d60ba83011e4905d60498add02ae05d446983df084a0ef43cc91b501f7201407d417586023c1a0a2c01120e601f401c809301820a1c04c825515ba046408a8021028a413c2129042828b0044839807d0072024c06082870132095456e815707d60c0475741198072004404980c120e601f4143809904aa2b7408a8021023205141808eb0828b0044839802100fa00e404980c1050e026412a8add022a04640a283011e3905160089073004201f401c809301820a1c04c825515ba045408c823f0b66051446995b11e01051600890730072024c060807d050e026412a879906023c7c0028ea682333b5c8738ff121d240d4019847b103d04561588f4a81f752545dc84c509e233fca5b409981f2008406f8093047e52ac12f810f020a3d7c16e89512b621e743dc80992bda4cf42ef96b508820b8c92582bd02e9026616e89512b621e743dc82de8023319400880210b4e20748e3840f2341004603e85e3022a319407c82f50232004404885e3203e01fc03e825501f203dc06f85b3047e00e4056822317fa2f9c17487990f3a00143dc88410ece0b8c10982b1057a240c4ad81e9013225ac304862513ad00462f185b3022a319403e80f905ea0464008901f00fe03dc11f8039028a088c07d879905d356c45e9966484470fac1f29171082645ea07dc0ad0bc6407c03f80f905ea095403a80f717fa3b4c5f380050ece084c07d96650066) (q (ReplayFast.packedGroup 6 0x135c1a640c180fa030412d8d210042255a078c2b71fd5030612388f8817b1a3c2754081817a0204513897d01e251043ea8781024e03040ad41258cc21b441bd92a281e325f40408a27146e007c4df8125017a248c09a80f10492121c05f8df481e328dc0978393022628dc00f89bf142a020409a897d144e049416e83450aea28cc097836f017a248c078800302821384516412f946e007c4df897d01020e0423640f192fa02045138a37003e26fc09280bd124607d450a96430dea4bea040c12f017a28cc0408a37055e4c944be4081825e28cc0408249014a007c4df8385285e03c43ec4081825e28cc3a980bd124602041b78397072605644df4081825e28cc3a98169010202f449188210db21b6c00f8a312c8604644df4169825e28cc040866d0a9626fc29f8a3102ca26fc05e89230ea607f41b78cd52c8503c605e8923055e044c07841598ff22852040c97d146a04bc51980bd12460abc08993b5104e1e0450f808101821ecc6f1854b0cdd04be089812f017a03040ac412f8a8e1514097415980fa0562097c12f137d056627183451b5d04be51b80bd124631f44be40bd92fa0624513812f137e056405e84dd146a237c51641599466044c09789bf0ea658f44be412f803e056450a897d03ee28dc3688377025e28dc08981c2825f056450a889d0312289c0b48201016a503c03e947126fa06cc0978b6282d328dc1bb86d10e9a0624513897d03ee14442a38541146628c40b484f9144603440e1807d26f9070e124944f270505660c48a2702b228d405e83491466070c25e8b1710e20924505932e838705bc0f481c704920e440e141c7946621c4997415982b225f41c194410faa1f4c428884302261f220c4c97d031228cc05e8a35038e4cd47148a36838f25f40c48a33017a28d43a889bf022658f20c4c97d0aea57d44df8159803e28da05ec07d12fa07dc9a684e1145a02f450f897d0282044c51181c904de26fc09281590efa1dfc1e1878b038e0622137c97d003e577c51b420d83ee187c3d040bd89c6289a009c009002608c45be4031817a00c40eb8ce5203d02f610680bd1bb1083601895ed03ae2d54b4f8feb203d02f60eb8b55290e00e405e80318062407a06dca6f05b624fa018d5ed041a075c5aa80310d7e3ec4a43826f28320adc6ec80db0b1509be5aa80310d7e075ca438fb1041a005c00482b71cba10ac68182cb1bb2036c4468f4501a908360eb8b5513a20d6c026895b041a09bc01886bf10150d6e0eb95a116a909be5288b5483af407c0eb80312bd90866a1b82c30a01075e0eb85010c5a18c439a873928c250dc5aa8091043257b435f82cb041a0d942158ce304dd0866056809d056d075e5aa809116aa0dac1064077a31610cc73a403196aa083403b943700620dac00c403180ee50dc5aa948703ae0314018835b056d00c65aa888b00ee50dc0eb80c500621cbc106895726660002018d4871f622b6c018803906c6411a0ebcb55290e3ec403b943716e201f444582a5059e00e41ad407796aa01f403b8ce505864974a7b833f06fe305c10c905f172a20dc0eb421996aa01f41618077041a339492e837f182e007c1cf808304310e7e00f888b0fee12ec000842a86ff2d547d8820d0cae197c32e83092a6e417c4ad83930262355c45692670ec6130a03bcb5500fa0b0c280820d00fe01dc1b5cd0306cb02d4000436392ae48c411c435b80762192195c00f27a50a162cf82eb0509085e01f935882633ec4098420980fe01da0bccdab17e6537a0a5c1951775030e06180fe823734e469e8d3a814b01dc0528a611312052c0be811b042e2f1208dca5d02f2138c08d8a6882f30d6c532414b9312046c53480a514c2050403b817914d61d340a58a6509c62974093804a82f3272c03b933514ca08240a7c0072741052e295820882370294530898900ee3d0c52740a5931202940a78a650296046a0a7c4dd014a4cd45358a5d0706053c052933514d61d3403b81f707561f4c42187d510a2138421e8a68829f029499a853114d502960a78a6909be02942b7839f08d9053e0528a6b139601dc79487d910562204b18837f14c90296052961f14c9029626e80a520b2053a052d40908da053434c813514ba1d5c4e5812300ee0e6436d820b0972298c29d817b1d0251e40bc8933017e029463a8e0082f30814431817880ef03141ad8a6500ee26241958a610d320d9410b83630eae12e436d839909ba11b2195c98903ee0dac534868311be203c195436b86b62994124807713120ce4527813314d6138c99a814e80ef0d6c532824906d60d8c99a8077075e262410b873708d90ebe19f836a80ef0d6c5328363266a0e6436d836b00ee0cfa1bfc4dd14b90d8e535836313110dae4c48365147e293c0a7835b14ca272cb17835b14ca07c42718a69297e29ac2b687511266339492284f30f0a119c52b43659312007c53583638266293a1adc20921b2007c2958a6a8657046c4e54209aa464f54a91801f042d06de4c28a0522b2103c8a441138226007c0b8c171036e14c4581897f124a288404083bd041106de0db8a26864f1184079420980d236220dbca37036e28dc0b884e3146a248c26e94ad145905c651b8171036f14ac519417182e206dc1048a370a623dea0dbc511022608040db8d231469082608982010a22348a0dbc171036e) (ReplayFast.packedGroup 6 0x7c82f849319ca0b4c9e98203007e06a429890c88407124c67282d30406007c82f8661205e0e4406d86d1046f14c4a6d420d8db60e4c15141fd8a4e198425581f883e30b4ca4941b3824e0b220a5c9ff24e6165209dc62b1fb503d65bb874480df0b4c2b34035806a3a42013c02700de1aec3028021005b493c016406f8d76250c2e7859d122a16641ea8d20804f042c07a89430b9e167435d89150b320f54013806f0baa24540608605085602fc15a825d027616742cc85c103fa3c0c1ab8f4b27460ec209dd2890472088c4a48944821b417c29b891880df03d44a185cf0b3a1aec48a859907aa17542e0909b047210ac05f80c327fe0ad40378a8109621e3207ac9430d76007c7f040c3928e4a2411c4095a41e379a043c5d500be17f201dc03b056d017eb33805580be163c02a809500aa0adc163805f1c8a1d8c59f8dd880ab021c02a89fe810f01e40ab4055821a017c04385910baa53ec0619019066608f402a814a8187558c02f409585624b64728405f810e025412b805f00f2274c7164095810e01e402f80950ede163c1ae86d913a603ba04ac58f010e0aec15a8b1b012a1e9406189b713e6312a061c10d0665025638a80870b221c5c15a926729f627fc62589a519b614fc20a4087a5060e4c03c85d50db6163c673876f074618140ab80f5010d01e603c8257012a030c11296b50c6a3dfc13a828f0b223dfc5d382b108562cfc3b140c3812a0174b5a933d00f2095c12c85d50422017ca61924b01ea0e4c93380c304f217ec6fd84df0c5a04ec24a89a52a6d04ee17680fe81870e4c92592670d32316c48a8d4b29f627fc161876317aa04ec26180c32a6d03d612b933d2986492c02e96b503120aec15a891516362bbc156830a812b01e412c85a5037202541848cd2812b0e4c03c825704b206e42d2821100be025462d820c812b0254186930505b9035607a82f080f30304302875500be01e499e92192b22187402e95a517ca035427081b3029a081c67683608367430493a40d58e2a18143aa805f036501e630287550c0217541088ced0d5e0994004801500f21dbc67381f101aa1b6c5f882c080f333b403c823684cb01e4676934503e208de1c9820d837216945a4830d29f60b720f8c05f0ede334c47585a0839737746ef8dc4831f26541ba896e815302a40dc80b9094e2c52077c9c924fe06da075cb8910ed02860e58085010203bc4d5408581d60b6c0758085014a27c41c589ab08da08340f887590396253c050807f0672063c28894a3046d07c604280a500fe2bb43a980eb13e20e140e5894f03e25a0a106c085014a01fc14041f18fb220ac106408581d627c40e5894f135602145788327053631f457940859356021457280eb11be27c2042c26503e21ba407580850cee04d46eb8ac283e3099457887511356072c4a780eb13e22bcc6eb838108da0e4c549816303e10c9e07582da84cb03ac1328af305b60a6e4d580eb13e20ce409a8dd715120e040c5885307262a4a132c6e904ca1384576426595e603ac588420da8d22a92075c9ab03962a944a78069003e2bcc3a681fb04ca0e0ca2087d50fb21f443c0882b0ef21f1c20194690fba2b945768a7509c22bc435380f326da2a24b3d81c50ae60b945d494731525011e3c0881310a208349a1804701d50a060e5894f15e226ac1938aa484cb072c14d894e83972a941408af306b60dec1a68aed09c20a04579874d135607dc1bd83ad0faa1e0457281412686012c0308dd706c626ac1408af30e9a2a94572837b0282012c6eb8121069a2bb40fb8265057a029437d8ae9096e211c29e839b0156072a1bdc28115e626aca2087d9219a1d341bd8ae506fe15244f8437f90560d6c1408af309c22bb42fb933086f70a0457989ab28821f543c08383219a1d340fb87652686375c0308363816a03fa1adc9ab15e20a04579826506b64334042944111121c7c1c195f10fb21c8457687ff29b614dc214841d13e24e7405a8b5715910d6e1408af30e9a26ac0fb83ad0fa6210c3ea885115e2021433b871f07061f24217908e869b117c64e434989a226ba140caa5003e27c44d58e6f15da0a042299065191a2b242888ae916ae4d340b2809f00c22db2140c01f13e239bc5768381026a375c4298349135606c420a90cd07262a4c0c58a8906720a021a4c2db266a154c57680a508be51f216dc135055f375c16e41cb87ba349a077c94f05c203bc4f881cb15da118c64e82ae8397072c07789f1129e019c17081fb266a4dac57941cb81de27c44a7806705c2072c16d8aed266a2bcc14d8bbe81df253c05180ee85b7118c36542af803e2bca077c94f05c207ec07787770fae0e041d340ef929e019c17080ef053711845524281a66a27c44d58af10ea204d46eb94d30702237cb0b80e710a61f5457281c500c21e0434c8187154a027c3d9894f04ca27ecb2482bd2b9e077a0f8c0a3030d062e0b181f1070204fc173831d07521c6438d87cb050103ae3a6955528f60ffc34185af0f62172432c88390ec21d7c418818b107618a4075426f83be0e72123d43702ad07f611493fe83d347f44224087810e06c20e3cded13ed070e4e186db1dc9042637481088367137c270829a83131d544068a2e82d325040b4806d00d6242a0b4c91f00d225e2044c0890d6a1e520adc03102ad05664a38238825f)))) (q (q (ReplayFast.packedGroup 6 0x4ec0138b7f19ba181448a8c5b17b62cc4102810700aa04bc47d84d10191008e00d8fcd0046009c0d8802f02ae001400d8f9d015a02d414482b5191e09c43158a990d0a275c5bf8086805f008c002801b015a02d401280610b4a174c66e82b51f9a323c102828919b604ec54c854f16fe14fc2768bb510b5008e00d8f9d036202d401280611ab606f42f4815702e601da00dc025005e02b405a80b3004a018406f8287012a0ac40d88081000a16fc43a80f70046041c78d94c3267a055c1f7801b23aa10bc089401b8d3200b400d802700f20e72089c9d50c8a4ae4730410783e20982011c02500c202541588081000a037c14385bf10ea03dc0d880ad016a46bc217834703522a6401185010812163c083857702ae116c018410793ba09e44ea40238ae24d344ee8023223503de7bf932b25b246bc2b88346812b020404a87e9015a02cc012806101be0a1c0d880050b7e234c43a87990f3a453440287b901ee00b40f885d3025e0ad40db8f1b098a1864205813b020e0224278848522c611d48ad40f7ac4e0b7a04ac02500c206c404a811301ee0094030800513aa099c130951100c24d3435896b51726055a089c02500c20254002828709262b4c1f7811323aa275421784bb239d044e012809500c203de01680271f0902560d880b5138202d401280610bd201dc00283bd082a0ad42b68113016a027cb2182710db63c5c16c8d6f052221bc51a407782ae28440958388804b001404a8077007203e403e80f7062e02d4056811f022a084412a8025022e004208aca0300ee047c05680330362008406f8add022a0d947e58f411a523d547e681fd05c5047e05a8001191d01de03e8f110dee0aec03b82551d660adc2158e5d158e027444683510cfa558c08f40778362008403b8031048e340a03bc0210ce64cf426296b514022d5c501807d1cba5944a55828711360adc215809d19b6223433e84f1020e01dc249854e80ef234c3cc880508de01dc8e540c98aae0d0c26f81d2812b06b40648095035a080c6dd8c0103da0202101c0951bbe03fc0d6836f056a22346f08c151a9a127425d80a0835b03fc6f48d65035a0c346a692731c2106b66f483091b7506a606f8fc910ea46aa0d0c00725d5056e31a8b688217528c01140e38c6a4d4a06ec0dd1f49016e2d6922d01c5010e00f8134805f09340d8402b85a632fa002c20300560af408580050ba606b40d8823f005e371c886802704ae3eac8c992a5200a4ffc10980450f324894402821d0632010c26283d91efe015c00a805b04e21b1c2658c5b23160be486b94950926127c24b8f0103424632021c02b000a443412b810b27fe16aa017c47d2a1d00ae7d580050bc6042c1e0802f0362443401392a5040608fc12d82571b8e40141098799244a1b1c0ab925d07e61d443fa88552a261a943409428800b00ac002918f221a06c472e81ad008608fc72f82bd1f5654043ce87b905c603946e3825505a100ae085802f179206b40ad82b122823eac0028271231e06c4021823f232216b415e807f1b8e00ac109879d0f361ee43b082e3035217c4034899706ea0ddc4b9801f137106a611f85830706038a0adc10b1efe0012021c10b0362010c04082531b8d0016886800522823eac0ad83071e01056e0d6800512520aec0178216800b3eac08581ad000a10ac72e82b71fb6537474b835921ae0c0431e8f01221a1ae426040059f5646440ad810b221a001466490d70c7a0c043888f00800b06b415890411f56463c2d6823f036201fc8028261000a1e64ad8800103523c020fec0050f69042e0d8810b03fa463c040824f1f5507f688686c702160d120adc02f05e9042e12c81b102b603041318259035a07f404f8e5d056e00ec15d809d1d3e042c31e41fd847e46447d585b9036201fc6e3802b23fe1e64912826322e606b472f8281056241042e681fd20090a067d582632282009c184919284f32dfc48a426384b2056c0d8425984b23eac15e910d047e45cc0d891910b72098c6e382130f321e6c91287611a5e09fc8028257231d098e8b995691116463c01893a920090966886807d1b8e46448b981b11f5616e4109879b0ec209fc676918e805f00bc88641d38eb612e2017c25904c603e401781b100fe3eac101823f0042463ca8c879d0f72074c06f81ad056e222c72e803b013a401417182df0b960af401883351d3e1a74132c337067d098e12c820103a206b41019371047e3eac06f81b100fe371c07f80ad221a008c8c880270b72463c130821313ca1e748b987b91e360b8c15e94c319921c447808c590962375a12cd10d04b2493c2f48b271b8e080c7d580df036201fc0118027231e09844f296b522e509667d581ad06ca3eac0d68f110dee2c9c1b5420383623eac03e8dc7049a02020fec257221907c60108027065906b610481b0824b0c74a2040ed892604d400f905f03ee03b4ab681412bbe055a076c125092604d400f905f19ca0b4c0f88c1127a6005c13184e1179a559441480ed27d904960fb8493026a007c82f925d0e92339416993d3024e0a4c5b593ed2ada492c01f81ac8213042482f801f04b1042624981270cc22b0c08485311e56080cab2818303fa1d4c09284ad08d2036c21986ab0d6e51e436e898b1c01080e101825992323efc0ab4203803e417c093820302ae0ef42988f048407) (q (ReplayFast.packedGroup 6 0x2b6c9ff888b2cb9008600880190036033c9a48b710006027c05680b308be00849ff8635160a4b649159437014e038c02e8b6504d209d41588a9712061b9c5e885890d6207ac4fe8a9506ea058cb1388230112063403c8789285a2c22010c0110032006c067800315b61ac401087a3006100460088025057600442158011004a0adc7598003005e0bbc07f86f70e82075c72e803b1a0625c4b28809d19b622348038b570ec619f474f90130afd00be01780112cb900be00882ef0586009407f86f711160adc72e809d2462186474f82650a010096008809101fd004603f80a5004a006c001808108be02cc05680b5013e00bc008924f269a27f46bd8033009e0ce41fc868f05ba08ac0ee404f870226cc5838751083d00ce00d802f00224d34001845f136602d46bd962913fa00940408a8d03162a5408580330432530c12e40338bd202d40018ca505ba17ec2fc892b01f6403c2384011815a00cc010801b000602d4027889500022eb4008894b07d632da027c0f9015a00cc010801b000600bc06880b500de013c44280010022252c1c08ce8809f02d407c802f01a201bc00d812300023a742128e90802303e401780d1004a0204056867d022e00cc0108075016a0ac4027839d00221eac796872f0e6a0b0c5bb8f450d9a0b2c0284011816a02b40128081005e00cc07c82b1009e0e74068867d022e01bc03a80111116018c1618b7705963d12031c0ad00660344059844f00c6076437383370c2a2e8a031c0d1089e02d41ce80f9022e2f4422181470ec609bca5b906509861bc2027c67d01a2166c4b582d50f5500be00d800308a602d44f58a73005e0004056801b08a623745d689a702c2048c15882dd1d0e222c67a402f8006006c22989a7016a27ac0128081013e041cb5a81d7004e01e4571874d02090096001823f049201f400d845f08a635bc9a6964a8007055c0018025047e01f412482ef016a027c00d86b115b627840718ab915221d4c003816306ea0572012c003004a055c00c82bb0006013c13480250fd2055c00c802f00364d2403289e100ee086c44586b100c62684438815b02e62a1c408813f063e2a4203bc01b26924ffc168806303921ac40b980011f35019600181570032006c03293ff069e0722032c003004a055c00c80b3009e09cc13a87e9005e006c9a4806500c621c491580a7044e1b9c4818bd104ce38b410f89d70312021a032c04f000600940ab801904e61fa401782050d62291c087832f152203544128a86809f000c0128157056a0062012c00302ae00640328025111603fc35882b1009d019606793ff059a018c1588586809f4b6403140259342000c0ab80192692233c017839d004a006c0678123009e08143588587191a01bc1b280ad152e2bdc74e404f8006055c00c9349119e00bc1ce802500c618d458292d9286e029c15883d10e8203fc0308065009e4ffa032c3d301cd018e56d801a805f006c067935301c609c4a7c8adb040a161c2cd88f513f100969a489e08007251403b96792076055c0fd806300ca2a441b8800304d209d4017822506720fe44d0813d004a097456080611d4900be5438095005e2b0204ac2e706e20d2ca1f400380ca2a441b881fb00ee40ec11f8157057a4b646238a9d150e031c173800313c2007c56086d1287e52343ea87d910da1f043ff872513420c6c3d48457087d019603b96792076055c1388095188e019203bd6792076055c4a28077044a03241388095059a0b3c1b781db271103260ab903b00ee08944a28abf01a62b040648829295a2ab2064cabf128a07ec0698ac10cba2a441b886d10ab61444a4787d10f8e59e40ab903b00ee08945ba8f3105ca499c064926b2bfe278455a82691ada16d416740d3928a2a44749801f13c226840b18123030e03940734077957e2a1c0698a910c4201dc56040d3928a59e40ab809500cb01941c18ac080cb04ac1c986db03a2076c1d0938d19d61c3a017c01f005d018e00789452cf240ec0ab8063022222445ae873900ca501c04a921d07022782032c339170d018e81d815700c608941984063928a055cb3c80d5012a2a4409081fb207608fc15e807f150e0b9c06981c502c6059c4f0801f15822684a1f87d50fa21e043dd87c10f8e0554187831b2bfe018c032822081ab0dbc1b883a11521034e5438945012a2a4403b89a1158204fc09240c985ca0dd40b194730f9a1e3c0f74095acf2055c04a89e101922ad40bd812b158231f44d040c9812a27840b2967901920e4c5608523175e2682064c157168e59e204ac1572cf24f9454e8391258a321406986e3081a2ad4111960280ef007cb3c8157250600be00189e0804b007c4f0967902ae009419c9283000726840178a91000604fc543402f926e062c49d4025804a59e40ab801704ba099c11287e5061621dc1c980d4804b59e40ab802500ee4a0c00b80c12a1a097c1148be9005d01de00f89e12cf2055c19c928313422a440c58a86804b01dc12d802480ef007c4f082dd02462682017c75515aa03aa012c01f004a4f7cad08100804b0094b3c8157067e3cc46814025acba099c00f8c648007048c1bc800280472c7c429401b804a018407f81b1003602b4012806100460ac401781bd191e0acc0ab402f8036009403080231f9a0ac40d880ad016a0014647828915320acc0ab85a50ba6) (ReplayFast.packedGroup 6 0x24c1ce8143014e051c12a825700a213845b7405180a203540a086e502460a5c36e4147859a01d413080d5022e009c0d984dd01c9029e05680a711fe053419f809309be19d46eb86dc828702b404680f706de050c166809f0289050e0568093005a0dbc04f825504ae050cb0a814581be04340a095e501a9050e016825701ee038c0a292d9028608f20a2d301003101ee32e8b7880a30e740bb81e917f500b6676802d00fa041c0288c011be606f4186844880a3000c016807d020e02ac143805102c6051403d81cd23fe051ca338c011d9e35646268e3b15a64b74014414780a202ac0b18145020e00b40a382871802059c76740418082315a0b3cad300523cec20c84af1d7e0c3484f414580fa059c6c5816700a202ac0b18027020e038c0b48145005105a614380271b9207348ff879f0fce1e649128e350d8e0d0418c8def0e76358a0b3c05101560a1c0b18107039a01f40718167004e0a1c6e481cd23fe1e7c3f381691c6a3b3a0b4c49303ca3cea0b3c1671a82059475d4167933a009c6e491ff0f3220140b38165211d059ea4b84c5004e0594a4c90871e7653420b2c3ed0361058e028807d020e3a240da94e680a301447b1812b1edd0146083802d180201420a2c1b1084a3bec75d405181c601f44ce825100a104ae21281b080a30144626873b11c900b608392bb005a0d1416586c501760e742e3812b2d26165c36c828d24fe123c5ea8415030100b601680ab07264aec083807d01ee02ec1a286c702c63f3c693848b17aa10540a28b5082c7106c0e380808023004415f404b8022012a07ac01113d1005e00b80f481db004407640db8022036a084c01102110436008810c82c300444a440d78022035a061c011018503c600880f082630044098415d802e0a920a4c0110291056e00883d682b300447f54157802211ca096c0110259033600880cc82ab00441df414f802e09ea0a3c0110749051600881688283004448c413f80222c0a09ec011049504ee008895e825f005c65c412b802e32ea094c0110305049600b907e824300447d8411f802241ca08bc01120bd0456008909a8227004484141038022040a087c0111279042e0088912820f00446ba410580222052080c017051503fe008844681fb004456640fb8022339207cc01115b103de00896a881d700441dd40e780224fb2072c0112a6d038e00893de81bf0044ab640d5802253da069c0112ac9034600895a0819f004492e40c9802e0c4a063c011290d02fe0088c20817700445e040b580225062059c0170e8902c600b890e815b004405d40ab802202fa053c011040d028e0088910812b005c2d440918022258a031c01112c901760088934805b0044b54834509c61b1c84d82bf05ea00967bf8018803700440ac4017802e004600d801100c60174012401b80c6006c0168cec8113006c53340878036255a03bc031000d01d600d8c6480df135c99e825e80cf37046db84251b750196180885280a3090c6ac830d0289012e01f81d4808f3d8c7b384191edd00be09a816d10a5001e0038ac1008e00bc01280030706019c8304007808e4cd4003402f805e001e012800705b5011e55c8003008d00be55f801f00a1009602589e1000600bc55c926f0fb220ac00380a1134207e4012404b800600bc55c8007014214a47a9402f934200bc025836f000e0284001806480cf0dbc00380a100062684032cbc50905012e55f804b00a32b0400380a11c522682025c007014200bc99a89e10252012c1c98a911d2614cc1e5404ba66a278401780070142000c1cc820b156a14ec1b3933902f6020c4008c3f009641944a2404b957e000c00380a1039e0d545564047829e3d4a017c02f13c2001c4d080470d7e0dca023c02f13c2001c050804b158206cc01f80468097000c99a96630e29011e0fb80070142000c3308383261a2ae400380a10006218499a8ab51582146c154402f8702001c050812902fa1192012c01f1581001e0018025057e006c92889a1000e00bc4f080252cc22e3c55c402f805e006c0128ab9000e2ad41008adb01fa223c05880ab016a293c023816b02de3c6c548826d04d629c2023c025005e006c10088cf01fa02ac0038adb111e1bf402381c106de01ba023c025008e2b04025801b005e2684028820101fa02d40378387149d012e0128003057d011e2a589e10a22009455c89a10ea658f2012c4e3157e00944f089a109ba237c55640259342001c55a933515821b3c2718abf0a3e1974a6d4007804a138c012800715824cd44f089a109ba01945564007804a1374556800700ce138c4d08abf0e920504001804702ea012a033c0511341011e55f8749134207d446688d100065a0c3f587d50fb6019c0234025800e2ae42318024800f251403a8ac10ada001a03ac94513421d341c194410faa214403784dd09c62ab4abe8abe800f00bc55c8003000e3d4a037c02f1572000c0d0405183ee1d3400186e913c60eac3ec878f105627840288075014201bc0f98ab880eb14d4aed406f93c2137455684e300cb237c55f4051813e278405180511289018e0088e7880bb58d400dc091003600440288365009d01460088e9a809f3dbc2128f628077542c8b64033980210aa017c0110361009600181b08043493416e830705fa3dca00cc0310005004600880190036008407f80cf0b0e))) (q (ReplayFast.packedGroup 6 0x1d40638a991cb9007600e802b002e1c5400f930506721154017811505fd00be00e802b002e1c543d2880d003e4c1415186d70db61d545ff833906da13842bc8a9b03fe00da015c01d002e062200ec01d00fa007c271813509c2004c00b90a10d8e0a8cb1a808f011900760098010802f009c00b86bf04ce518c00e866d003e0aac16e401d8cda010a00bc0170d5600743aa802f187600ac11c402f802e116436c866b0d5602cc3aa8305018e2fe200bc735004e01dc3aa8afb27ee25c400b401d803a1c2c04f866d003e04d457e8852803b199433580a7003e19b409a80a9013e049c00e80c90a76596c017802b0629007600f86650cd6029c00e80c90a220e0479c89fd02821d0a054c01f2965029e37f8458813f19b4050408d80fa023200bc66b002d01562e08054813700fc8f54095807e041a049c01301f9023e2498152811b000c0aa4085811a2f5a03dc22f0ee5017e01d83ef00cd016608b865d019d00ae0b08006804b1814009c0eb049200ac009807d0d661afc363833b00b2009404082731626065c118812480b30cec07c801f027e092420a81b3001e0cac01f82e9026e0a7c59d82ba80570204009833b00261b1c589807d05961b1435f8249032e08cc09a84bd004a04bc138802a8027004c03e8ca5000500ae4eb839d011a0202009c013010a0202009c0270492004c02c800f05d2227c5dd85d500f65a84015809280b3004c43b80c1011d004e00982490baa09cc13a8271058a0ac404d809500be3ea402c88771806069c215409b8026092415882c5058e09d413985d50b2204047d48059013621da02cc00f032a067c02c829c802709240668929056a17d47db830b23e642ec344800f002632fa04dc65116fd024e34786ee811f4b640018f7f011e13842718415091a02a2047cadb1d320202046c06704a600ea042c07d107901ee1669229046a1ce40ee40699cba2d0c215405b80b6046c2168dce80b7046c2138d3a80af09448db939900b5014616e8f8f060e4402026c85f0eae1c4c36b804d274649fc99a89d3086901360018180808f009c224402f805e1afc0178001266a01d42a280bb23d602ac29d8757041a1dbc7e0848f0dae1b1c01bc03700461b846a789d307de0fc405c403781de072c4e9818f00d2042a017d335015600dc10680470a8a4cd401780030295011e2a29335017600dc270807523d602ac0718757008e1c0c1ed8b550b4a01e41fd8dd704ba043c9094047841a1d5c3b78b37107d00de27087050dfe4cd407183db004e01da01ac489006e00d2017c9d3005d006e17d8ed08003006c000801f035e00fc0d18047049203ac15880b7015e4b640268d2300a22b6c013805680a304fc6918adb0ef614ac0b882e1027501361a280478002011c026872f0e5a006c0cc81a300a201ec19f822d044a01240f0957902b101ee1589327059d01460008047003e01343ad81af0e8e006c01f8117019e035432e810901ca1374001802d01be0cf41e08031004e0522026c6c5008f006c0288001007e011c0d7804d01aa0424072801f022e068c69180d30e960e4406d86d10672039c09484df0d0e037a028c001034601340d78d23008e02bc05b82b1003600fc96c8adb00a2015e11c801901362cd40a78adc80a3095c02b404d8002011c158801b003e06bc0d1836f009a095c2bd805125b2015e55080c280a3045c06780d30cba57c406a404d809a000400f80470562006c0d781a306de15ec094805115ea4b64061405181a6045c1fe80ce809b013401680e0809b000400f81af007e068c64187f10af6044ca18842900f5011e00d8001035e068c2bd80d6805b0134068401b800206bc14a40018036041c00087cf00ae02ac03a808d0036041c1438001011e20d4042802d047e03dc0288339008e0e7413e8af50125014602b8075015600b40428001011e0144130801b047e041c14380f701c608f43c8858d0b2e16642ee81df0cf6124c1ce80939dba381c569841924fe3d9a000c02d010a01d402b82610036041c05d80e300020144014408f820e006c472408d803600b4008807500ae098410d810701ee3f4c7bf8645008e08ec2e2933c810b006c02b80752c69015e083801b00ea00b40718027000e362c00894972932137479d808480a303dc96c802d04c2014400d810702563b72028c1070156006c016823f050e02ec0008bfb180e079c2cf8f3b25123b3c569828280534f244f64001847e02ac14380bb211a3dbc56980010052079c1304047805a006c083804704c212543858294808f047c0008046803702ac00d8393005a041c05d807500a2015c17882f70672316a02bc0271ead0146001802d020e098401881bd08920da418080d88037014401c802d020e03dc071836f0036015c04694970006009c0dc85a5061a2c52046c261267a2d5400140578006027c02b92d90289015e0b080048037014401c802d020e02ac07b80bb01c60e7402b801b04ae023406a8141022e221c069408da5b208a41ec80188037098401386c7073a0cfc047869910520d4c96c82d111062c3c00d405781560234130802709c20cfc41482eb011e4b644ed82cd05a2163402b800302c216940dc830d2425023e06a8141022e1044067408d813e095c2708e2301aa04340a08117019e1d240c84051805a041c05580f70176038c056808d011e) (q (ReplayFast.packedGroup 6 0xec1f78df91892049c24e84a300e243fc0289049095e43e2002c00f000a00ac016c6bf004e0064070402b800a009c00c826728c60202002c0050002001c01b801905720fb4a424005800a00ac00680031d35003601086c718b62454b338ced01e20d4402482f305ee01ec7988015259e213473f84eb0016057c7d44005800a00b4001806f001a00f2016c005005a0fbc1f68184805b0064016400580563b3c2dd804d04261e64912824d000a1b1cb33891518b6016c02280f106a20124179831900f60af410e40059d9e000c026807f07e2001200bc0170125016e805830d1d45013600c8d47061a374201bc037222d00ae01582dd061a04742198e52805b016c69d4019801e0174030802d004e1afc068805300320134037800700da10bc849402d805a0b7418390610006009c66390fc80c30174016806b00c101b60168ebb060e41c2035c2bb0d7e0134104817e80c300b415d82dd060e0824830405d801e00b4021c37d0eda1a7c429830d084a458a01cc30d176100ce13b82f106a203c2016c02d000200b40198038805b00b4b2e4039807204c44728877000655a46ab40398242010c01c800100ee388405240398242010ca458083018e280c040805d007202240588ba512b217ec379405d8242010ca4581511c42280c04093e701f64a4a021c13100860004098804300c20484456888b018e0cfc02e832306a2308c17b80490b320a149ff93f709b613b4275800b0986151c7d440618262010c445812104ee0bc41a8800100bb03c4037800d007a3b3a021c06105ba00ac021830d085e44dc03080430866021c729404da56e002ca8b401b80360c1c6cf401b8036214a012cb130101007e02e808f004a29fc0058a7b0ea6007c53a804d041e007410a89cd06de046453c404d804a29fc005807514f5007e0128a7f001629ec00f8a8f1399007e012801f14fd0096047898f0122273403c8025072229bc36894410faa21440268a750cc208da026c4e3009a29f2012c079131e00942718a7d28821f54428804d98a601aa012c98f0dd229d40128a7d0cb629d433b812700d9009653a898f004a049c3308072804b29d44c786e9004a049c16e804d20c101e653d898f0e9a01e402e4091931e31f402e40798272001a03aca7d00ea263c3a99577105e007c3ed94d3139901d6231805c80e71afc036c00f158501ae26e8a7680ab003c185404b86be06ec011403f801e0b72012c38314fd003e00781a500aa012a007c1a5001e0094035812d004e00fc036825d0196055c8f990b302220eca01fc03f05d20412035c06b2ac60254215406d816a04c40f182ba804b06940098345004a15940404025804a0692035c095057501a6589825f0101013607280ed01a9011e035806d014500ae7c980372275008e4f7837d0045005e2f58080801701d499a801709c6151421580ab0176002c083802b004e19c402380730099011e0008b30805715143ab83672a42130c3259052802f001c050801700ea4cd41de8005026a00ac57e80471585005e0509335026a005c1b384e100ea01e42158e5d0af202440348b670b3e025a048ca170c6e00142168a1880f3007400b80ab017600042458f3b0026000c12e807904cd01d699a81050eae02442a2853b055e031c03a80c11d3639740018bf9069200c2048d33500ea10aa047c077014901fe1e78f0680ef023c14380ab00fe01bc311807f00ed023e03f8e9a80ab007c9208055026901ee06e82b680ef06c400f810280832b5c58991ff0f3248945698261194636247f1804104890036186800c802320cc15d807713960e3c03d8477002204d203dc0d70542070c7e040778706007c15d82a100c711dc0478f4e8023015400880a500fe01bc03b80a500fe018c32e906f00f60e32031c055014a01fc0378bab0206018c07989b880f7000432e88f680ef138c48b401181ae0042025c04b0005015602a801101ae015600f87570a8a395201ec4331be90086010803d1d9e05946ac403daad227fa010cecf189a0fac0d8400d93fe11dc03780010651002e005800d0026005c000814a801b01f41a280810e7a159402a883c8017002c00e83448017002c03b8039007a02dc0068021061619c425d807a8043007429f871509620d14a3c8b01004101ee08a802714a62adc0398517291605e41908d7c80ef007c07a400b8a8a1d5c00e885f274e01dc0058bf9068a39da03bd33501e9012e1508133133500fe01f8295009600fc03b404b9d3600fe02580cb004a012c0018027007e0ac4b63807b012a097493988fa80f716ec2d2807b0122108c214809e812302441f683df1ba901ee0029045085e0c446f1403f804a012c494800f0132027401f819d032609745ee82d71b7a32fc03d80bd0ff9027600780f48133012c04c809504b9026615a800f058a026407a404b804e027409e8d07009636fc00f81ab0dda0a8204ec42b2ac639740628249001e03ec05381111a3a02740ae40a79cba009c59680f12cce47ca04fcdcf01d245ea048cdcb01d245da047c0951d35023617d88ee80ef03fc62f406f80de3a6c04a906c80df3b247b78e9b20da0c1c000907c808700bc060802f20c6312c8898f87049e020400280030062594403780c709a202fc60d8d20806f0c3416e402f9b4a346c6d9402b88c2197c048401d803e005c38a82a3003a) (ReplayFast.packedGroup 5 0x23c0058001000a000c003860500fa0044004400b800a000c0008016800b39e400383450003003c0028027000a001c009825b04ae0064001801d0ba617f400d800d00020ad442c8023002a007c01c800b017d00562e98007122a316c93382f705e600a41ca8015064a00ac40b802c8003000c00d8001001b003415d401b92a63e043f8401988ee000474d4013a90a27fc001801305720fb400d40138182001600280030062009402980d10069001e00380190026004403e899c8033001c00c86c7004a006419c94a30d8e09540188121001e0084363805301a2355c01982ba803300dc00d80c1005e0fb400c403780d2099c01d81312bda4cf42658cf7006e028201dc26701120aea002c0050361007e5a3801e80730af402c4005800a013a01bc0050fc500d6002889a805b0fdc00f402ba7fe007a014c2bd1635009600281bc80470014913401d800a169200dc0051f0d00660028f8a801335a4002c009001e0012004c0090101001600d8027000a09341278024800b006c0138005003200a404582510481006e002801911ca09346204011808e0202004c0190012099c0138005007200fa004c005003600440048027001e0d7a004c005129600ec38880088023003c0008005003a009c008401d8036001483a802308660072014c00511ca009c6594023800a34b200ec0051961006e11f801d005a025403b8005003223a400d8023006a00ac46983ef00521e6c56987610926015c2be86e90d3a19da016c2bb001e0014104819a80570bec0324029800a43441838eda803b003c00e8c01000210aa00ec001003900960028019037d008e002801900ce0c1c17d8d42803b0014008c03919062b0c4a98303086637da004c00506120232002c02b005a0024002800f008500260028009001e00641be80850101002603b8009000a006411f9615001e00f40258ad30ed90026002801101d6008c008802b000a00740048024803b00440758005003a008e0138062803b003c03b801101d600ac0028019006a11dc00e80411a2200540f3401d80320a641838a84802300ac0028019006e124c0048261004e0074088832b013601bc0088bb2803b006413080270926012c23b95f302b500262498c070642267c00e802302224f4c0048028803b1e3400e8fe6806f003c00280370087009c0214037803200d403b823f005600141308ad7199247fc34b879b15a61d8401b83071d760a9c77e8f0904fe3c1a01ec01906fa017c59c403780ee0064033803b1f06452413f913c8057001403b800f0056009c02a402b803200bc16e830721ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37468 : (runProg 6 (evenMask 217) (s37468,get4 s37468 0) p37468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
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
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h32 h38 h56 h76 h82 h88 h90 h96 h98 h100 h102 h104 h108 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,Z7350,(R u1 Z3 1)⟩,⟨(R u79 Z786 79),(R (R Z5190 u56 56) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,(R Z6222 u82 82),Z1912,Z1912⟩,⟨(R (R Z2696 u100 100) u120 120),Z6897,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4092 u76 76),(R (R Z7522 u88 88) u98 98),(R (R Z192 u76 76) u100 100)⟩,⟨Z1072,(R (R Z5595 u56 56) u120 120),Z1072,Z1072⟩,⟨Z2119,(R Z6458 u28 28),Z2119,Z2119⟩,⟨(R u63 Z3023 63),(R Z7034 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4727 u56 56) u120 120),(R Z7639 u28 28),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1296 26),Z5864,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2330,(R Z6623 u118 118),Z2330,Z2330⟩,⟨Z3210,(R (R Z7130 u98 98) u104 104),Z3210,Z3210⟩⟩,⟨⟨Z689,(R (R Z4942 u76 76) u100 100),(R Z7742 u98 98),Z689⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z6094 u118 118),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u49 Z2511 49),(R Z6791 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,(R (R Z7225 u82 82) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R (R Z7401 u88 88) u98 98),(R u65 Z31 65)⟩,⟨Z940,(R Z5276 u100 100),Z940,Z940⟩,⟨(R u38 Z1934 38),Z6272,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2770 38),Z6919,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z261,Z4282,(R (R Z7548 u88 88) u104 104),Z261⟩,⟨Z1089,(R Z5769 u100 100),Z1089,Z1089⟩,⟨Z2153,Z6500,Z2153,Z2153⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7054 u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z459,Z4779,(R (R Z7658 u28 28) u118 118),Z459⟩,⟨Z1369,(R Z5962 u82 82),Z1369,Z1369⟩,⟨(R u38 Z2357 38),(R Z6694 u118 118),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3237 63),(R Z7157 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z710,(R (R (R (R Z5018 u56 56) u76 76) u100 100) u120 120),(R (R Z7766 u98 98) u118 118),Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6124 u28 28),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6817,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,(R Z7245 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R (R Z7446 u98 98) u104 104),(R u1 Z89 1)⟩,⟨Z971,Z5351,Z971,Z971⟩,⟨Z2015,(R Z6350 u88 88),Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z6962,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4504 u56 56) u120 120),(R (R Z7571 u28 28) u104 104),(R Z298 u102 102)⟩,⟨(R Z1154 u31 31),(R (R (R Z5787 u56 56) u100 100) u120 120),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2181,(R Z6555 u98 98),Z2181,Z2181⟩,⟨(R u108 Z3114 108),(R (R Z7088 u88 88) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4861 u100 100),(R (R Z7690 u98 98) u104 104),(R u15 Z519 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6019,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2381,(R Z6734 u88 88),Z2381,Z2381⟩,⟨(R u127 Z3261 127),(R (R Z7181 u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5072,Z7807,(R u15 Z728 15)⟩,⟨Z1765,Z6158,Z1765,Z1765⟩,⟨(R u113 Z2569 113),(R Z6837 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3575,(R (R Z7265 u82 82) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R (R Z7501 u28 28) u88 88),Z141⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5405 u56 56) u120 120),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z2043 38),Z6408,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u26 Z2984 26),(R Z6995 u98 98),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z356,Z4656,(R Z7603 u118 118),Z356⟩,⟨(R u32 Z1199 32),(R (R Z5835 u56 56) u120 120),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2274 108),Z6578,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3164 127),(R (R Z7108 u28 28) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,Z4899,(R (R Z7716 u104 104) u118 118),Z618⟩,⟨Z1492,Z6060,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6754 u82 82) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R (R Z7204 u82 82) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5154 u56 56) u100 100) u120 120),Z7850,(R u79 Z751 79)⟩,⟨Z1821,(R (R Z6188 u28 28) u82 82),Z1821,Z1821⟩,⟨Z2645,(R Z6863 u104 104),Z2645,Z2645⟩,⟨Z3633,(R (R Z7308 u28 28) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,(R Z7359 u98 98),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5205 u56 56) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1920 u102 102),(R Z6230 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,(R Z6901 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z206 1),Z4140,(R (R Z7527 u88 88) u98 98),(R u1 Z206 1)⟩,⟨Z1077,(R (R Z5635 u56 56) u120 120),Z1077,Z1077⟩,⟨Z2130,(R (R Z6466 u28 28) u104 104),Z2130,Z2130⟩,⟨(R u127 Z3045 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4735 u76 76),(R (R Z7643 u28 28) u98 98),(R u1 Z415 1)⟩,⟨(R u26 Z1306 26),(R (R Z5870 u56 56) u120 120),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2343,(R Z6642 u104 104),Z2343,Z2343⟩,⟨Z3219,(R (R Z7135 u98 98) u118 118),Z3219,Z3219⟩⟩,⟨⟨Z693,(R (R (R Z4949 u56 56) u76 76) u120 120),(R Z7747 u98 98),Z693⟩,⟨(R u32 Z1516 32),Z6100,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2517 49),(R (R Z6796 u88 88) u98 98),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3451,(R (R Z7229 u28 28) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R Z7407 u88 88),(R u1 Z37 1)⟩,⟨Z950,Z5297,Z950,Z950⟩,⟨(R u38 Z1938 38),Z6290,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2820 63),(R Z6944 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z268,(R (R Z4302 u56 56) u120 120),(R Z7553 u88 88),Z268⟩,⟨Z1093,(R Z5774 u100 100),Z1093,Z1093⟩,⟨(R Z2158 u44 44),Z6530,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3099,Z7062,Z3099,Z3099⟩⟩,⟨⟨(R u26 Z478 26),(R Z4789 u100 100),(R (R Z7665 u28 28) u118 118),(R u26 Z478 26)⟩,⟨Z1376,Z5970,Z1376,Z1376⟩,⟨Z2361,(R Z6702 u118 118),Z2361,Z2361⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7167,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z714,(R Z5037 u76 76),(R Z7774 u118 118),Z714⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z6131 u98 98),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R u113 Z2540 113),(R Z6821 u28 28),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,(R (R Z7249 u82 82) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3847,(R Z7459 u118 118),(R u1 Z102 1)⟩,⟨Z977,(R Z5375 u100 100),Z977,Z977⟩,⟨(R Z2024 u104 104),(R (R Z6364 u88 88) u98 98),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6974 u28 28),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4568 u100 100),(R Z7578 u98 98),(R u15 Z320 15)⟩,⟨Z1171,(R (R Z5820 u56 56) u120 120),Z1171,Z1171⟩,⟨(R Z2214 u44 44),(R Z6560 u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3119,(R (R Z7093 u88 88) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4880 u56 56) u120 120),(R (R Z7695 u98 98) u118 118),(R u79 Z555 79)⟩,⟨Z1452,Z6028,Z1452,Z1452⟩,⟨Z2390,Z6739,Z2390,Z2390⟩,⟨(R u63 Z3265 63),(R (R Z7188 u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z734 15),Z5084,(R Z7820 u104 104),(R u15 Z734 15)⟩,⟨Z1788,(R Z6164 u118 118),Z1788,Z1788⟩,⟨(R u49 Z2597 49),(R Z6842 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3591,(R (R Z7274 u82 82) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z159,Z3880,(R (R Z7506 u28 28) u88 88),Z159⟩,⟨Z1023,(R (R Z5415 u56 56) u120 120),Z1023,Z1023⟩,⟨Z2083,(R Z6423 u104 104),Z2083,Z2083⟩,⟨Z2997,(R Z7002 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z372,Z4680,(R (R Z7616 u104 104) u118 118),Z372⟩,⟨Z1273,(R (R Z5844 u56 56) u120 120),Z1273,Z1273⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6594 u118 118),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3177,(R Z7112 u28 28),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),(R Z4905 u76 76),(R Z7728 u118 118),(R u15 Z634 15)⟩,⟨Z1496,Z6067,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6761 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z757 79),Z5167,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1828,(R (R Z6195 u82 82) u98 98),Z1828,Z1828⟩,⟨Z2661,(R Z6868 u104 104),Z2661,Z2661⟩,⟨Z3641,(R (R Z7318 u88 88) u118 118),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R Z7370 u104 104),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5248 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1926 38),Z6242,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2738 113),(R Z6906 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4168,(R (R Z7532 u88 88) u104 104),(R u65 Z226 65)⟩,⟨Z1081,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1081,Z1081⟩,⟨Z2135,(R Z6482 u28 28),Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R (R Z7043 u82 82) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4748 u56 56) u76 76) u120 120),(R (R Z7648 u28 28) u98 98),(R u65 Z440 65)⟩,⟨(R (R u26 Z1310 26) u28 28),(R Z5907 u28 28),(R (R u26 Z1310 26) u28 28),(R (R u26 Z1310 26) u28 28)⟩,⟨Z2348,(R (R Z6648 u104 104) u118 118),Z2348,Z2348⟩,⟨Z3226,Z7144,Z3226,Z3226⟩⟩,⟨⟨Z697,(R (R Z4981 u76 76) u100 100),(R (R (R Z7752 u98 98) u104 104) u118 118),Z697⟩,⟨Z1534,Z6107,Z1534,Z1534⟩,⟨(R u113 Z2527 113),(R Z6803 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,(R (R Z7235 u28 28) u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R Z7411 u28 28),(R u1 Z42 1)⟩,⟨Z960,(R (R Z5304 u56 56) u120 120),Z960,Z960⟩,⟨(R u38 Z1942 38),Z6298,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2849 127),(R (R Z6949 u88 88) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z284,(R (R Z4360 u56 56) u120 120),(R (R Z7562 u88 88) u118 118),Z284⟩,⟨Z1110,(R Z5778 u100 100),Z1110,Z1110⟩,⟨(R u108 Z2165 108),(R Z6536 u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3106,(R Z7075 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4795,(R (R Z7672 u28 28) u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨Z1389,(R Z5990 u98 98),Z1389,Z1389⟩,⟨(R u38 Z2365 38),(R Z6710 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3252 127),Z7171,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z718,(R (R (R Z5048 u56 56) u76 76) u120 120),(R Z7781 u104 104),Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6140,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6826 u28 28),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3525,(R (R Z7254 u82 82) u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R Z7488 u118 118),(R u65 Z117 65)⟩,⟨Z986,(R Z5380 u100 100),Z986,Z986⟩,⟨Z2029,(R Z6386 u88 88),Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R (R Z6980 u28 28) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4579 u56 56) u100 100) u120 120),(R Z7586 u118 118),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),(R (R Z5825 u56 56) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2223 108),(R Z6566 u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3128 63),(R Z7097 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z567,Z4888,Z7702,Z567⟩,⟨Z1478,(R Z6034 u82 82),Z1478,Z1478⟩,⟨Z2397,Z6745,Z2397,Z2397⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7193 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5124 u56 56) u120 120),(R (R Z7828 u104 104) u118 118),(R u79 Z742 79)⟩,⟨Z1809,(R Z6172 u82 82),Z1809,Z1809⟩,⟨(R u113 Z2622 113),(R Z6847 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,(R Z7279 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z165,Z3980,(R (R Z7512 u88 88) u98 98),Z165⟩,⟨Z1051,(R (R (R Z5470 u56 56) u100 100) u120 120),Z1051,Z1051⟩,⟨Z2107,(R Z6442 u118 118),Z2107,Z2107⟩,⟨Z3008,Z7012,Z3008,Z3008⟩⟩,⟨⟨Z377,Z4704,(R Z7630 u118 118),Z377⟩,⟨(R Z1282 u90 90),(R (R Z5850 u56 56) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z6600,Z2295,Z2295⟩,⟨Z3196,(R Z7118 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),(R Z4917 u76 76),(R Z7733 u98 98),(R u79 Z648 79)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z6075 u104 104),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R Z2477 u44 44),(R Z6767 u28 28),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3378,(R (R Z7214 u82 82) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z5175 u56 56) u120 120),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1837,(R Z6202 u82 82),Z1837,Z1837⟩,⟨(R Z2670 u56 56),(R Z6881 u118 118),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3651,(R Z7325 u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,Z7387,(R u65 Z27 65)⟩,⟨Z887,(R Z5270 u100 100),Z887,Z887⟩,⟨(R u38 Z1930 38),(R Z6256 u98 98),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2745 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4184,(R (R Z7539 u88 88) u104 104),(R u65 Z237 65)⟩,⟨Z1085,(R Z5762 u100 100),Z1085,Z1085⟩,⟨Z2143,(R Z6490 u28 28),Z2143,Z2143⟩,⟨(R u127 Z3063 127),(R Z7049 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4765 u56 56) u120 120),(R Z7652 u28 28),(R u65 Z449 65)⟩,⟨Z1341,(R Z5947 u118 118),Z1341,Z1341⟩,⟨(R u38 Z2353 38),(R Z6667 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3232 63),Z7151,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z705,(R (R Z5014 u76 76) u100 100),(R (R Z7757 u98 98) u118 118),Z705⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6115 u88 88),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),(R Z6808 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,(R Z7239 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R (R Z7427 u28 28) u104 104),(R u65 Z62 65)⟩,⟨Z966,(R (R Z5324 u56 56) u120 120),Z966,Z966⟩,⟨Z1978,Z6316,Z1978,Z1978⟩,⟨Z2912,(R Z6956 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z294,Z4452,(R (R Z7566 u88 88) u118 118),Z294⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R (R Z5783 u56 56) u100 100) u120 120),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2172,(R (R Z6542 u98 98) u104 104),Z2172,Z2172⟩,⟨Z3110,(R Z7084 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4835 u56 56) u120 120),(R (R Z7685 u28 28) u118 118),(R Z510 u90 90)⟩,⟨Z1429,Z5998,Z1429,Z1429⟩,⟨Z2375,(R Z6721 u98 98),Z2375,Z2375⟩,⟨(R u127 Z3257 127),(R (R Z7176 u28 28) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z722,(R (R (R Z5055 u56 56) u76 76) u120 120),(R Z7799 u104 104),Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6146,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),Z6830,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3547,(R Z7261 u82 82),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R (R Z7494 u88 88) u104 104),(R u65 Z128 65)⟩,⟨Z1006,Z5398,Z1006,Z1006⟩,⟨Z2035,(R Z6400 u88 88),Z2035,Z2035⟩,⟨Z2966,Z6988,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z344 79),Z4624,(R Z7594 u98 98),(R u79 Z344 79)⟩,⟨(R u32 Z1187 32),Z5830,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2230,Z6572,Z2230,Z2230⟩,⟨(R u127 Z3153 127),Z7104,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4893,(R Z7710 u118 118),(R (R Z588 u28 28) u44 44)⟩,⟨Z1482,(R Z6046 u88 88),Z1482,Z1482⟩,⟨Z2401,(R (R Z6750 u82 82) u88 88),Z2401,Z2401⟩,⟨(R u127 Z3296 127),(R Z7199 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5150 u100 100),(R (R Z7832 u104 104) u118 118),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),(R Z6182 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2633 113),(R Z6854 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,(R Z7289 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4040 u56 56) u120 120),(R Z7518 u88 88),(R Z188 u76 76)⟩,⟨Z1063,(R (R Z5500 u56 56) u120 120),Z1063,Z1063⟩,⟨Z2112,(R Z6452 u28 28),Z2112,Z2112⟩,⟨(R Z3015 u90 90),(R Z7019 u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z390,Z4716,(R Z7634 u28 28),Z390⟩,⟨Z1287,(R (R Z5857 u56 56) u120 120),Z1287,Z1287⟩,⟨Z2319,Z6616,Z2319,Z2319⟩,⟨Z3200,(R Z7126 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z659 79),(R Z4930 u76 76),(R Z7738 u98 98),(R u79 Z659 79)⟩,⟨(R u26 Z1506 26),Z6088,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u108 Z2493 108),(R Z6777 u118 118),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3397,(R Z7218 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5184 u56 56) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R (R Z6208 u82 82) u104 104),Z1871,Z1871⟩,⟨Z2682,(R Z6891 u98 98),Z2682,Z2682⟩,⟨Z3682,(R Z7334 u28 28),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R Z7351 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R (R Z5191 u56 56) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1913,(R (R Z6226 u82 82) u118 118),Z1913,Z1913⟩,⟨(R Z2697 u100 100),Z6898,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4104 u76 76),(R (R Z7523 u88 88) u98 98),(R (R Z193 u76 76) u100 100)⟩,⟨Z1074,(R Z5610 u100 100),Z1074,Z1074⟩,⟨Z2121,(R Z6459 u28 28),Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R Z7036 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4728 u56 56) u120 120),(R Z7640 u28 28),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1297 26),(R (R Z5866 u56 56) u120 120),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2338,(R Z6624 u118 118),Z2338,Z2338⟩,⟨Z3213,(R Z7131 u98 98),Z3213,Z3213⟩⟩,⟨⟨Z690,(R Z4945 u76 76),(R Z7744 u98 98),Z690⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z6095 u118 118),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u49 Z2514 49),(R Z6793 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3436,(R Z7226 u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R Z7402 u88 88),(R u65 Z32 65)⟩,⟨Z941,(R (R Z5289 u56 56) u120 120),Z941,Z941⟩,⟨(R u38 Z1935 38),Z6280,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u38 Z2773 38),(R Z6930 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u38 Z262 38),Z4294,(R (R Z7549 u88 88) u104 104),(R u38 Z262 38)⟩,⟨Z1090,(R Z5770 u100 100),Z1090,Z1090⟩,⟨Z2154,(R Z6507 u104 104),Z2154,Z2154⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7058 u98 98),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4781 u56 56) u120 120),(R Z7659 u28 28),(R u26 Z471 26)⟩,⟨Z1370,(R Z5964 u82 82),Z1370,Z1370⟩,⟨Z2358,(R Z6695 u118 118),Z2358,Z2358⟩,⟨(R u63 Z3239 63),Z7159,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z711,(R Z5030 u76 76),(R Z7767 u98 98),Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6126,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6818 u28 28),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,(R (R Z7246 u82 82) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R Z7450 u98 98),(R u1 Z90 1)⟩,⟨Z973,Z5356,Z973,Z973⟩,⟨Z2016,(R (R Z6354 u28 28) u88 88),Z2016,Z2016⟩,⟨(R u113 Z2940 113),Z6968,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4560 u100 100),(R Z7574 u28 28),(R Z299 u102 102)⟩,⟨(R Z1155 u31 31),Z5817,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2187 u98 98),(R Z6556 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3115,(R Z7089 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z531 15),(R Z4862 u100 100),(R Z7691 u98 98),(R u15 Z531 15)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6022 u118 118),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2384,Z6735,Z2384,Z2384⟩,⟨(R u127 Z3262 127),(R Z7185 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z730 15),Z5076,(R Z7813 u118 118),(R u15 Z730 15)⟩,⟨Z1770,Z6159,Z1770,Z1770⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z6839 u98 98),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3578,(R Z7268 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z146,Z3875,(R (R (R Z7502 u28 28) u88 88) u98 98),Z146⟩,⟨(R Z1020 u82 82),(R (R Z5409 u56 56) u120 120),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u38 Z2045 38),(R Z6410 u98 98),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2986,(R Z6997 u98 98),Z2986,Z2986⟩⟩,⟨⟨Z359,(R (R Z4664 u56 56) u120 120),Z7604,Z359⟩,⟨(R Z1205 u56 56),(R (R Z5836 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2280 108),Z6580,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3165 127),(R Z7109 u28 28),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4901 u56 56) u120 120),(R Z7717 u104 104),(R u15 Z621 15)⟩,⟨Z1493,(R Z6062 u98 98),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6755 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,(R (R (R Z7205 u82 82) u88 88) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z753 79),(R Z5156 u100 100),(R Z7851 u118 118),(R u79 Z753 79)⟩,⟨Z1822,(R Z6190 u82 82),Z1822,Z1822⟩,⟨Z2647,(R Z6865 u104 104),Z2647,Z2647⟩,⟨Z3635,(R (R Z7310 u88 88) u98 98),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3704,(R Z7361 u98 98),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5207,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),(R Z6232 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2706 49),(R Z6902 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4152 u100 100),(R (R Z7528 u88 88) u98 98),(R u1 Z213 1)⟩,⟨Z1078,(R (R Z5644 u56 56) u120 120),Z1078,Z1078⟩,⟨Z2131,(R (R Z6467 u28 28) u104 104),Z2131,Z2131⟩,⟨(R u127 Z3049 127),(R Z7040 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4744 u76 76),(R (R Z7644 u28 28) u98 98),(R u1 Z426 1)⟩,⟨(R u26 Z1307 26),(R (R Z5872 u56 56) u120 120),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2344,(R Z6643 u104 104),Z2344,Z2344⟩,⟨Z3222,(R Z7136 u98 98),Z3222,Z3222⟩⟩,⟨⟨Z694,(R Z4950 u76 76),(R (R Z7748 u98 98) u104 104),Z694⟩,⟨(R u26 Z1517 26),(R Z6102 u82 82),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2524 49),(R Z6797 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R (R (R Z7231 u28 28) u82 82) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R Z7408 u88 88),(R u1 Z38 1)⟩,⟨Z951,Z5298,Z951,Z951⟩,⟨(R u38 Z1939 38),Z6292,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2826 63),(R Z6946 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z275,(R (R Z4303 u56 56) u120 120),(R (R Z7555 u88 88) u118 118),Z275⟩,⟨Z1094,(R Z5775 u100 100),Z1094,Z1094⟩,⟨(R Z2159 u44 44),Z6532,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u108 Z3100 108),Z7067,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z481,Z4791,(R (R Z7669 u28 28) u104 104),Z481⟩,⟨Z1381,Z5978,Z1381,Z1381⟩,⟨(R u38 Z2362 38),(R Z6703 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3248 127),(R Z7168 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z715,(R (R (R Z5039 u56 56) u76 76) u120 120),(R Z7778 u104 104),Z715⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z6132 u98 98),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2541,(R (R Z6822 u28 28) u104 104),Z2541,Z2541⟩,⟨Z3506,(R (R (R Z7250 u82 82) u98 98) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R Z7471 u104 104),(R u1 Z104 1)⟩,⟨Z980,(R Z5377 u100 100),Z980,Z980⟩,⟨(R Z2025 u104 104),(R Z6368 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z6975 u28 28) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4574 u100 100),(R Z7581 u104 104),(R u79 Z328 79)⟩,⟨Z1174,Z5822,Z1174,Z1174⟩,⟨(R u108 Z2217 108),(R (R Z6562 u98 98) u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3125 63),(R Z7094 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4883,(R Z7696 u98 98),(R u79 Z556 79)⟩,⟨(R Z1469 u31 31),Z6030,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2393,Z6740,Z2393,Z2393⟩,⟨(R u63 Z3267 63),(R (R Z7190 u28 28) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5085 u56 56) u120 120),(R (R Z7821 u104 104) u118 118),(R u15 Z735 15)⟩,⟨Z1789,Z6166,Z1789,Z1789⟩,⟨(R u49 Z2598 49),(R Z6844 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3593,(R (R Z7275 u82 82) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z160,Z3881,(R (R Z7509 u28 28) u88 88),Z160⟩,⟨Z1025,(R (R Z5416 u56 56) u120 120),Z1025,Z1025⟩,⟨Z2084,Z6434,Z2084,Z2084⟩,⟨Z3002,(R Z7007 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z374,(R (R Z4684 u56 56) u120 120),(R Z7617 u104 104),Z374⟩,⟨Z1274,Z5845,Z1274,Z1274⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6595 u118 118),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3182,(R Z7114 u28 28),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z645 79),(R Z4908 u76 76),Z7729,(R u79 Z645 79)⟩,⟨Z1497,Z6068,Z1497,Z1497⟩,⟨Z2454,(R (R Z6762 u82 82) u118 118),Z2454,Z2454⟩,⟨Z3357,(R (R Z7211 u82 82) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z758,(R (R Z5169 u56 56) u120 120),Z758,Z758⟩,⟨Z1830,(R (R Z6196 u82 82) u98 98),Z1830,Z1830⟩,⟨Z2667,Z6873,Z2667,Z2667⟩,⟨Z3642,(R Z7319 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,Z7374,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5253,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1927 38),Z6244,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2739 113),(R (R Z6907 u82 82) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4172,(R Z7535 u88 88),(R u65 Z227 65)⟩,⟨Z1082,(R (R Z5690 u56 56) u120 120),Z1082,Z1082⟩,⟨Z2136,(R Z6483 u28 28),Z2136,Z2136⟩,⟨(R u127 Z3057 127),(R Z7044 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4761,(R (R Z7649 u28 28) u98 98),(R u65 Z441 65)⟩,⟨(R (R u26 Z1311 26) u28 28),(R Z5915 u98 98),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R u38 Z2350 38),(R Z6651 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3227 u118 118),(R Z7145 u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z702,(R (R (R Z4988 u56 56) u76 76) u120 120),(R (R Z7753 u98 98) u104 104),Z702⟩,⟨Z1535,Z6108,Z1535,Z1535⟩,⟨(R u113 Z2528 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,(R (R (R Z7236 u28 28) u82 82) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R Z7413 u98 98),(R u1 Z43 1)⟩,⟨Z961,(R (R Z5307 u56 56) u120 120),Z961,Z961⟩,⟨(R u38 Z1943 38),(R Z6302 u28 28),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2850 127),(R Z6951 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z285,(R Z4432 u100 100),(R Z7563 u88 88),Z285⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5779 u100 100),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u108 Z2166 108),(R Z6538 u98 98),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3107 108),(R Z7080 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4796 u56 56) u120 120),(R Z7677 u28 28),(R Z507 u76 76)⟩,⟨Z1390,(R Z5991 u98 98),Z1390,Z1390⟩,⟨(R u38 Z2366 38),(R Z6711 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3253 127),(R Z7172 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z719,(R (R (R Z5051 u56 56) u76 76) u120 120),Z7793,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6142 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),(R (R Z6827 u28 28) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,(R (R (R Z7255 u82 82) u98 98) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R (R Z7489 u28 28) u88 88),(R u65 Z118 65)⟩,⟨Z989,(R Z5381 u100 100),Z989,Z989⟩,⟨(R u38 Z2031 38),(R Z6391 u88 88),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2958 113),(R Z6981 u28 28),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4580 u56 56) u100 100) u120 120),Z7587,(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),Z5826,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2224 108),(R Z6567 u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3140 63),Z7098,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z576,Z4890,(R Z7703 u118 118),Z576⟩,⟨Z1479,(R Z6036 u82 82),Z1479,Z1479⟩,⟨(R Z2398 u102 102),Z6747,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7194 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5128 u100 100),(R Z7829 u104 104),(R u79 Z743 79)⟩,⟨Z1810,(R Z6174 u82 82),Z1810,Z1810⟩,⟨(R u113 Z2623 113),(R Z6849 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,(R Z7282 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z167,Z4024,(R Z7513 u88 88),Z167⟩,⟨Z1052,(R (R Z5485 u56 56) u120 120),Z1052,Z1052⟩,⟨Z2108,(R Z6444 u118 118),Z2108,Z2108⟩,⟨Z3012,(R Z7014 u118 118),Z3012,Z3012⟩⟩,⟨⟨Z378,(R (R Z4709 u56 56) u120 120),Z7631,Z378⟩,⟨(R Z1283 u90 90),(R (R Z5851 u56 56) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,(R Z6603 u104 104),Z2300,Z2300⟩,⟨Z3197,Z7120,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4918 u56 56) u76 76) u120 120),(R (R Z7734 u98 98) u104 104),(R u79 Z656 79)⟩,⟨(R u32 Z1502 32),Z6079,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2478,Z6768,Z2478,Z2478⟩,⟨Z3392,(R (R Z7215 u28 28) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z762 15),Z5177,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1839 u44 44),(R Z6204 u82 82),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2671,Z6882,Z2671,Z2671⟩,⟨Z3654,Z7329,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7398 u88 88),(R u65 Z28 65)⟩,⟨Z917,(R Z5272 u100 100),Z917,Z917⟩,⟨(R u38 Z1931 38),Z6260,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2750 u118 118),(R Z6914 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z238 65),Z4188,(R Z7542 u88 88),(R u65 Z238 65)⟩,⟨Z1086,(R Z5764 u100 100),Z1086,Z1086⟩,⟨Z2144,(R Z6492 u28 28),Z2144,Z2144⟩,⟨Z3068,(R Z7050 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),Z4768,(R (R Z7653 u28 28) u104 104),(R u65 Z450 65)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5954,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2354,(R Z6668 u118 118),Z2354,Z2354⟩,⟨(R u63 Z3233 63),(R Z7154 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z706,(R (R Z5015 u76 76) u100 100),(R Z7758 u98 98),Z706⟩,⟨(R (R Z1548 u90 90) u96 96),Z6118,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2532 113),(R Z6811 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,(R Z7240 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R (R Z7432 u28 28) u118 118),(R u65 Z63 65)⟩,⟨Z967,(R Z5342 u100 100),Z967,Z967⟩,⟨Z1998,(R Z6342 u118 118),Z1998,Z1998⟩,⟨(R u49 Z2917 49),(R (R Z6957 u88 88) u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4456,(R Z7567 u28 28),(R Z295 u102 102)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z5784 u100 100),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2174 108),(R (R Z6543 u98 98) u104 104),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3111 108),(R (R Z7085 u88 88) u98 98),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4839 u100 100),(R (R Z7687 u28 28) u118 118),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6003 u104 104),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2377,(R Z6724 u104 104),Z2377,Z2377⟩,⟨(R u127 Z3258 127),(R Z7177 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z723,(R Z5063 u100 100),(R Z7800 u104 104),Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6148,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6832 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3566,(R Z7262 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R Z7498 u88 88),(R u65 Z129 65)⟩,⟨Z1016,Z5399,Z1016,Z1016⟩,⟨Z2037,(R Z6402 u28 28),Z2037,Z2037⟩,⟨Z2977,(R Z6990 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z346 79),Z4628,(R (R Z7595 u98 98) u118 118),(R u79 Z346 79)⟩,⟨(R u32 Z1190 32),(R (R Z5832 u56 56) u120 120),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2241,(R Z6574 u104 104),Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R Z7105 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4894,(R Z7712 u104 104),(R (R Z589 u28 28) u44 44)⟩,⟨Z1483,Z6050,Z1483,Z1483⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6751 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7200 u82 82) u118 118),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5151 u100 100),Z7839,(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),(R Z6184 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2634 113),Z6855,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,(R (R Z7290 u82 82) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4052 u76 76),(R Z7519 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1064,(R (R Z5503 u56 56) u120 120),Z1064,Z1064⟩,⟨Z2113,(R (R Z6454 u28 28) u98 98),Z2113,Z2113⟩,⟨(R Z3016 u90 90),(R (R Z7020 u104 104) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z400 u88 88),Z4718,(R Z7635 u28 28),(R Z400 u88 88)⟩,⟨(R u26 Z1293 26),(R (R Z5860 u56 56) u120 120),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2326,Z6619,Z2326,Z2326⟩,⟨Z3201,Z7127,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z660 79),(R Z4932 u76 76),(R (R Z7739 u98 98) u118 118),(R u79 Z660 79)⟩,⟨(R u26 Z1507 26),Z6090,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2504 u104 104),(R Z6783 u98 98),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3420,(R (R Z7220 u82 82) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5186,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z1873 38),(R Z6210 u82 82),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2688,Z6893,Z2688,Z2688⟩,⟨Z3683,(R (R Z7336 u28 28) u104 104),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3697,(R (R Z7355 u98 98) u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R Z5198 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1918 u102 102),(R (R Z6227 u82 82) u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z6899 u118 118),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z194,(R (R (R Z4110 u56 56) u76 76) u120 120),(R (R (R Z7524 u88 88) u98 98) u104 104),Z194⟩,⟨Z1075,(R Z5611 u100 100),Z1075,Z1075⟩,⟨Z2122,(R Z6460 u28 28),Z2122,Z2122⟩,⟨(R u63 Z3025 63),(R Z7037 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4733 u76 76),(R (R Z7641 u28 28) u118 118),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1298 26),(R (R Z5867 u56 56) u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2339,(R Z6631 u104 104),Z2339,Z2339⟩,⟨Z3215,(R Z7133 u98 98),Z3215,Z3215⟩⟩,⟨⟨Z691,(R Z4947 u76 76),(R Z7745 u98 98),Z691⟩,⟨(R u32 Z1514 32),(R Z6096 u118 118),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2515 49),(R (R Z6794 u28 28) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,(R (R Z7227 u28 28) u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R (R Z7404 u88 88) u104 104),(R u65 Z34 65)⟩,⟨Z948,Z5293,Z948,Z948⟩,⟨(R u38 Z1936 38),Z6284,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2775 u56 56),(R Z6932 u88 88),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u38 Z263 38),Z4298,(R (R (R Z7550 u88 88) u104 104) u118 118),(R u38 Z263 38)⟩,⟨Z1091,(R (R (R Z5771 u56 56) u100 100) u120 120),Z1091,Z1091⟩,⟨Z2155,(R Z6526 u118 118),Z2155,Z2155⟩,⟨(R (R Z3096 u28 28) u44 44),Z7060,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z472,Z4783,(R (R Z7660 u28 28) u104 104),Z472⟩,⟨Z1371,Z5967,Z1371,Z1371⟩,⟨(R u38 Z2359 38),(R Z6696 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3241 63),Z7160,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z712,(R Z5031 u76 76),(R (R Z7768 u98 98) u118 118),Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6128,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6819 u28 28) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,(R Z7247 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R (R Z7451 u98 98) u118 118),(R u1 Z91 1)⟩,⟨Z974,(R (R Z5360 u56 56) u120 120),Z974,Z974⟩,⟨Z2019,(R (R Z6356 u28 28) u88 88),Z2019,Z2019⟩,⟨(R u113 Z2943 113),(R (R Z6972 u28 28) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4562 u100 100),(R (R Z7576 u28 28) u118 118),(R u15 Z308 15)⟩,⟨Z1167,Z5818,Z1167,Z1167⟩,⟨Z2189,(R Z6558 u98 98),Z2189,Z2189⟩,⟨(R u108 Z3116 108),(R Z7091 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4865 u56 56) u100 100) u120 120),(R Z7693 u98 98),(R u79 Z550 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6023 u118 118),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2386,(R Z6736 u28 28),Z2386,Z2386⟩,⟨(R u127 Z3263 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5078 u100 100),Z7814,(R u15 Z731 15)⟩,⟨Z1786,(R Z6162 u118 118),Z1786,Z1786⟩,⟨Z2594,(R Z6840 u98 98),Z2594,Z2594⟩,⟨Z3579,(R Z7269 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z152,Z3876,(R (R Z7503 u28 28) u88 88),Z152⟩,⟨(R Z1021 u88 88),(R (R Z5412 u56 56) u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2048,Z6414,Z2048,Z2048⟩,⟨Z2992,(R (R Z6999 u98 98) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z365,Z4668,(R Z7614 u104 104),Z365⟩,⟨Z1235,(R (R Z5840 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6588,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3166 127),(R Z7110 u28 28),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4902 u56 56) u120 120),Z7722,(R u15 Z622 15)⟩,⟨Z1494,(R Z6063 u98 98),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6757 u82 82) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,(R (R Z7206 u82 82) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z754 79),Z5165,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1824,(R Z6192 u82 82),Z1824,Z1824⟩,⟨Z2655,(R Z6866 u104 104),Z2655,Z2655⟩,⟨Z3637,(R (R Z7313 u88 88) u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R Z7363 u104 104),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5219 u56 56) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,Z6236,Z1923,Z1923⟩,⟨(R u49 Z2707 49),(R (R Z6903 u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4160,(R (R (R Z7529 u88 88) u98 98) u118 118),(R u65 Z221 65)⟩,⟨Z1079,(R (R Z5647 u56 56) u120 120),Z1079,Z1079⟩,⟨Z2133,(R Z6470 u28 28),Z2133,Z2133⟩,⟨(R u127 Z3050 127),(R (R Z7041 u28 28) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4746 u76 76),(R (R (R Z7645 u28 28) u98 98) u104 104),(R u65 Z434 65)⟩,⟨(R u26 Z1308 26),Z5875,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2345,(R (R Z6646 u104 104) u118 118),Z2345,Z2345⟩,⟨(R Z3224 u118 118),(R Z7138 u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z695,(R Z4951 u76 76),(R (R Z7750 u98 98) u104 104),Z695⟩,⟨(R u26 Z1518 26),(R Z6104 u82 82),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2525 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3454,(R (R Z7232 u28 28) u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R (R Z7409 u88 88) u118 118),(R u1 Z39 1)⟩,⟨Z952,(R (R Z5300 u56 56) u120 120),Z952,Z952⟩,⟨(R u38 Z1940 38),(R Z6294 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2846 127),(R (R Z6947 u28 28) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z276,(R (R Z4304 u56 56) u120 120),(R Z7556 u88 88),Z276⟩,⟨Z1095,(R (R (R Z5776 u56 56) u100 100) u120 120),Z1095,Z1095⟩,⟨(R Z2162 u44 44),(R Z6534 u98 98),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3101,(R Z7068 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z492,Z4792,(R (R Z7670 u28 28) u104 104),Z492⟩,⟨Z1382,(R Z5982 u28 28),Z1382,Z1382⟩,⟨(R u38 Z2363 38),(R Z6704 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3249 127),Z7169,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z716,(R (R (R Z5044 u56 56) u76 76) u120 120),(R Z7779 u104 104),Z716⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),Z6136,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨(R u49 Z2542 49),(R Z6823 u28 28),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,(R (R Z7251 u82 82) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R (R Z7472 u104 104) u118 118),(R u65 Z115 65)⟩,⟨Z982,(R Z5378 u100 100),Z982,Z982⟩,⟨(R Z2027 u104 104),(R (R Z6375 u88 88) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6978 u28 28),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4577 u56 56) u100 100) u120 120),Z7584,(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),Z5823,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2218 108),(R (R Z6563 u98 98) u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3126 63),(R Z7095 u28 28),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4884,(R Z7698 u104 104),(R u79 Z557 79)⟩,⟨(R Z1470 u31 31),Z6031,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2395 u102 102),(R Z6741 u104 104),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7191 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5099 u56 56) u120 120),(R Z7822 u104 104),(R u15 Z737 15)⟩,⟨Z1791,Z6168,Z1791,Z1791⟩,⟨(R u49 Z2610 49),(R Z6845 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3595,(R (R (R Z7276 u82 82) u104 104) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z161,Z3882,(R (R (R Z7510 u28 28) u88 88) u118 118),Z161⟩,⟨Z1046,(R (R Z5440 u56 56) u120 120),Z1046,Z1046⟩,⟨Z2104,Z6435,Z2104,Z2104⟩,⟨Z3003,(R Z7009 u104 104),Z3003,Z3003⟩⟩,⟨⟨Z375,Z4688,Z7627,Z375⟩,⟨Z1277,(R (R Z5847 u56 56) u120 120),Z1277,Z1277⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6596 u118 118),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3194,(R (R Z7116 u28 28) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4911 u76 76) u100 100),(R Z7730 u118 118),(R u79 Z646 79)⟩,⟨Z1499,Z6070,Z1499,Z1499⟩,⟨(R Z2475 u44 44),(R Z6763 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3359,(R (R Z7212 u82 82) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z759 15),Z5173,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1831,(R Z6198 u82 82),Z1831,Z1831⟩,⟨(R Z2668 u56 56),Z6878,(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3644,(R Z7320 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R Z7375 u118 118),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5255 u56 56) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1928 38),(R Z6246 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2743 113),(R Z6908 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4178 u56 56) u120 120),(R Z7536 u88 88),(R u65 Z232 65)⟩,⟨Z1083,(R (R Z5702 u56 56) u120 120),Z1083,Z1083⟩,⟨Z2141,(R (R Z6486 u28 28) u118 118),Z2141,Z2141⟩,⟨(R u127 Z3061 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4762,(R (R (R Z7650 u28 28) u98 98) u118 118),(R u65 Z446 65)⟩,⟨(R (R u26 Z1312 26) u28 28),Z5931,(R (R u26 Z1312 26) u28 28),(R (R u26 Z1312 26) u28 28)⟩,⟨Z2351,Z6663,Z2351,Z2351⟩,⟨(R Z3228 u118 118),Z7148,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z703,(R Z4995 u76 76),(R Z7755 u98 98),Z703⟩,⟨Z1536,Z6110,Z1536,Z1536⟩,⟨(R u113 Z2529 113),(R Z6805 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,(R (R Z7237 u28 28) u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R Z7416 u104 104),(R u1 Z44 1)⟩,⟨Z964,(R (R Z5310 u56 56) u120 120),Z964,Z964⟩,⟨(R u38 Z1944 38),Z6306,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2852 127),(R (R Z6952 u88 88) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z287,Z4440,(R (R Z7564 u88 88) u118 118),Z287⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z5780 u56 56) u100 100) u120 120),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2168,(R Z6539 u98 98),Z2168,Z2168⟩,⟨Z3108,(R Z7082 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4810 u56 56) u120 120),(R (R Z7683 u28 28) u118 118),(R (R Z508 u76 76) u90 90)⟩,⟨Z1392,Z5994,Z1392,Z1392⟩,⟨Z2367,(R Z6712 u118 118),Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z720,(R Z5052 u76 76),(R Z7794 u118 118),Z720⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6143 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6828 u28 28),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3545,(R (R Z7256 u82 82) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R Z7490 u88 88),(R u65 Z126 65)⟩,⟨Z1004,Z5393,Z1004,Z1004⟩,⟨(R u38 Z2032 38),(R (R Z6394 u88 88) u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2961,(R Z6982 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z341 79),(R Z4582 u100 100),(R Z7588 u98 98),(R u79 Z341 79)⟩,⟨Z1181,Z5827,Z1181,Z1181⟩,⟨(R u108 Z2225 108),(R Z6568 u98 98),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3151 127),Z7099,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z586 u28 28),(R (R Z4891 u56 56) u120 120),(R Z7705 u104 104),(R Z586 u28 28)⟩,⟨Z1480,Z6040,Z1480,Z1480⟩,⟨(R Z2399 u102 102),(R Z6748 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3291 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5135 u56 56) u120 120),(R (R Z7830 u104 104) u118 118),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),(R Z6176 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2624 113),Z6852,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,(R Z7287 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z173,Z4034,(R Z7514 u88 88),Z173⟩,⟨Z1053,(R (R Z5491 u56 56) u120 120),Z1053,Z1053⟩,⟨Z2109,Z6446,Z2109,Z2109⟩,⟨(R Z3013 u90 90),(R Z7016 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z379,(R (R Z4710 u56 56) u120 120),(R Z7632 u118 118),Z379⟩,⟨(R Z1285 u90 90),Z5853,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2302,Z6607,Z2302,Z2302⟩,⟨Z3198,(R Z7121 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),(R Z4921 u76 76),(R Z7735 u98 98),(R u79 Z657 79)⟩,⟨(R u32 Z1503 32),Z6086,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2479 u44 44),(R Z6772 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3394,(R Z7216 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5180 u56 56) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1840 u44 44),(R (R Z6206 u82 82) u104 104),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2672 u56 56),(R Z6887 u88 88),(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3656,(R Z7330 u118 118),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R (R Z7399 u28 28) u88 88),(R u65 Z29 65)⟩,⟨Z938,(R Z5273 u100 100),Z938,Z938⟩,⟨(R u38 Z1932 38),Z6264,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2761 38),(R (R Z6915 u82 82) u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4242 u56 56) u120 120),(R (R Z7544 u88 88) u118 118),(R u65 Z239 65)⟩,⟨Z1087,(R (R (R Z5765 u56 56) u100 100) u120 120),Z1087,Z1087⟩,⟨Z2145,(R Z6494 u98 98),Z2145,Z2145⟩,⟨Z3071,(R (R Z7051 u82 82) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),(R Z4774 u100 100),(R Z7654 u28 28),(R u65 Z452 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5959,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2355,Z6672,Z2355,Z2355⟩,⟨(R u63 Z3234 63),(R Z7155 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z708,(R (R Z5016 u76 76) u100 100),(R (R Z7764 u98 98) u118 118),Z708⟩,⟨(R (R Z1549 u90 90) u96 96),Z6120,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2533 113),Z6814,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3491,(R (R Z7241 u82 82) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R Z7433 u28 28),(R u65 Z66 65)⟩,⟨Z969,Z5348,Z969,Z969⟩,⟨Z2001,(R Z6344 u118 118),Z2001,Z2001⟩,⟨(R u49 Z2920 49),(R Z6958 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4460 u56 56) u120 120),(R (R Z7568 u28 28) u98 98),(R Z296 u102 102)⟩,⟨Z1129,(R Z5785 u100 100),Z1129,Z1129⟩,⟨(R u108 Z2175 108),(R (R Z6544 u98 98) u104 104),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3112,(R Z7086 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z512,Z4842,(R Z7688 u98 98),Z512⟩,⟨(R (R Z1442 u90 90) u96 96),Z6006,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2378,(R Z6729 u118 118),Z2378,Z2378⟩,⟨(R u127 Z3259 127),(R (R Z7178 u82 82) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),Z5066,(R (R Z7801 u104 104) u118 118),(R u15 Z726 15)⟩,⟨(R u38 Z1723 38),Z6154,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2550 49),Z6835,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3572,(R (R Z7263 u82 82) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R (R Z7499 u88 88) u118 118),(R u65 Z130 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5400 u56 56) u120 120),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2039,(R Z6404 u28 28),Z2039,Z2039⟩,⟨(R u26 Z2978 26),(R Z6993 u98 98),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z349,(R (R Z4638 u56 56) u120 120),(R Z7596 u98 98),Z349⟩,⟨(R u32 Z1193 32),Z5833,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u108 Z2269 108),(R Z6575 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3162 127),Z7106,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4895 u56 56) u120 120),(R Z7714 u104 104),(R (R Z590 u28 28) u44 44)⟩,⟨Z1490,(R Z6054 u28 28),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6752 u28 28) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R (R Z7202 u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),(R Z5152 u100 100),Z7841,(R u79 Z749 79)⟩,⟨Z1817,(R (R Z6186 u28 28) u82 82),Z1817,Z1817⟩,⟨(R u113 Z2635 113),(R Z6856 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,(R Z7291 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4058 u76 76),(R (R Z7520 u88 88) u118 118),(R Z190 u100 100)⟩,⟨Z1070,(R (R Z5506 u56 56) u120 120),Z1070,Z1070⟩,⟨Z2115,(R (R Z6455 u28 28) u98 98),Z2115,Z2115⟩,⟨(R Z3017 u90 90),Z7026,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4724 u56 56) u120 120),(R (R Z7636 u28 28) u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1294 26),(R (R Z5861 u56 56) u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2327,Z6620,Z2327,Z2327⟩,⟨Z3203,(R Z7128 u98 98),Z3203,Z3203⟩⟩,⟨⟨Z671,(R (R (R Z4934 u56 56) u76 76) u120 120),(R Z7740 u98 98),Z671⟩,⟨Z1510,Z6091,Z1510,Z1510⟩,⟨(R u49 Z2509 49),(R Z6786 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3432,(R Z7223 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5187 u56 56) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1874 38),(R Z6212 u82 82),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6894 u104 104),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3684,(R Z7340 u28 28),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3699,(R Z7356 u98 98),(R u1 Z18 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z5201,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1919 u102 102),(R (R Z6228 u82 82) u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6900,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4112 u56 56) u76 76) u120 120),(R (R Z7525 u88 88) u98 98),(R u1 Z200 1)⟩,⟨Z1076,(R (R (R Z5614 u56 56) u100 100) u120 120),Z1076,Z1076⟩,⟨Z2125,(R Z6464 u28 28),Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R Z7038 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R Z4734 u76 76),(R Z7642 u28 28),Z406⟩,⟨(R u26 Z1305 26),(R (R Z5869 u56 56) u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2342,(R Z6639 u104 104),Z2342,Z2342⟩,⟨Z3216,(R Z7134 u98 98),Z3216,Z3216⟩⟩,⟨⟨Z692,(R Z4948 u76 76),(R (R Z7746 u98 98) u118 118),Z692⟩,⟨(R u32 Z1515 32),Z6098,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2516 49),(R Z6795 u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3439,(R (R (R Z7228 u28 28) u82 82) u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R Z7405 u88 88),Z35⟩,⟨Z949,(R (R Z5295 u56 56) u120 120),Z949,Z949⟩,⟨(R u38 Z1937 38),(R Z6288 u118 118),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2806,Z6935,Z2806,Z2806⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4301 u56 56) u120 120),(R (R Z7551 u88 88) u104 104),(R u38 Z267 38)⟩,⟨Z1092,(R Z5772 u100 100),Z1092,Z1092⟩,⟨Z2156,(R Z6527 u118 118),Z2156,Z2156⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7061 u104 104),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u26 Z475 26),Z4787,(R Z7663 u28 28),(R u26 Z475 26)⟩,⟨Z1375,Z5968,Z1375,Z1375⟩,⟨Z2360,Z6698,Z2360,Z2360⟩,⟨(R u63 Z3242 63),Z7162,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z713,(R (R (R Z5033 u56 56) u76 76) u120 120),(R Z7769 u104 104),Z713⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z6130 u98 98),(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨(R u113 Z2538 113),(R Z6820 u28 28),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3501,(R (R Z7248 u82 82) u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R Z7454 u104 104),(R u1 Z92 1)⟩,⟨Z976,(R Z5374 u100 100),Z976,Z976⟩,⟨Z2022,(R (R Z6362 u88 88) u98 98),Z2022,Z2022⟩,⟨(R u113 Z2946 113),(R Z6973 u28 28),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4566 u100 100),(R Z7577 u28 28),(R u15 Z309 15)⟩,⟨Z1168,Z5819,Z1168,Z1168⟩,⟨(R Z2211 u44 44),(R Z6559 u98 98),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3117 108),(R Z7092 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4879,(R Z7694 u98 98),(R u79 Z551 79)⟩,⟨Z1447,(R Z6024 u118 118),Z1447,Z1447⟩,⟨Z2387,(R Z6738 u98 98),Z2387,Z2387⟩,⟨Z3264,(R Z7187 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),Z5081,(R Z7815 u118 118),(R u15 Z732 15)⟩,⟨Z1787,(R Z6163 u118 118),Z1787,Z1787⟩,⟨(R u49 Z2596 49),(R (R Z6841 u98 98) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3589,(R (R Z7270 u82 82) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z158,Z3879,(R (R (R Z7505 u28 28) u88 88) u104 104),Z158⟩,⟨(R (R Z1022 u82 82) u88 88),Z5414,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2055 u56 56),Z6416,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2994,(R Z7000 u98 98),Z2994,Z2994⟩⟩,⟨⟨Z369,Z4676,(R Z7615 u104 104),Z369⟩,⟨(R u26 Z1236 26),Z5843,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6591,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3175,(R (R Z7111 u28 28) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z632 15),(R Z4904 u76 76),Z7727,(R u15 Z632 15)⟩,⟨Z1495,(R Z6064 u98 98),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6760 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,(R (R Z7207 u82 82) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z755 79),Z5166,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1825,(R (R Z6194 u82 82) u98 98),Z1825,Z1825⟩,⟨Z2656,(R (R Z6867 u104 104) u118 118),Z2656,Z2656⟩,⟨Z3639,(R Z7317 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z7367,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5244 u56 56) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1925 38),(R Z6240 u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2719 49),(R (R Z6905 u28 28) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4164,(R (R Z7530 u88 88) u98 98),(R u65 Z225 65)⟩,⟨Z1080,(R (R Z5651 u56 56) u120 120),Z1080,Z1080⟩,⟨Z2134,(R Z6478 u28 28),Z2134,Z2134⟩,⟨(R u127 Z3051 127),(R Z7042 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4747 u76 76),(R (R Z7646 u28 28) u98 98),(R u65 Z437 65)⟩,⟨(R (R u26 Z1309 26) u28 28),Z5879,(R (R u26 Z1309 26) u28 28),(R (R u26 Z1309 26) u28 28)⟩,⟨Z2347,(R (R Z6647 u104 104) u118 118),Z2347,Z2347⟩,⟨(R Z3225 u118 118),Z7142,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z696,(R (R (R Z4963 u56 56) u76 76) u120 120),(R (R Z7751 u98 98) u104 104),Z696⟩,⟨(R u26 Z1519 26),Z6106,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2526 113),(R Z6802 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,(R (R Z7234 u28 28) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R Z7410 u88 88),(R u1 Z41 1)⟩,⟨Z953,Z5303,Z953,Z953⟩,⟨(R u38 Z1941 38),(R Z6296 u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2847 127),(R Z6948 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z281,(R (R Z4358 u56 56) u120 120),(R Z7561 u88 88),Z281⟩,⟨Z1096,(R Z5777 u100 100),Z1096,Z1096⟩,⟨(R u108 Z2163 108),(R Z6535 u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3105 108),(R Z7072 u98 98),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z503,Z4794,(R (R (R Z7671 u28 28) u104 104) u118 118),Z503⟩,⟨Z1388,(R Z5983 u28 28),Z1388,Z1388⟩,⟨Z2364,Z6706,Z2364,Z2364⟩,⟨(R u127 Z3250 127),(R Z7170 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z717,(R Z5047 u76 76),(R (R Z7780 u104 104) u118 118),Z717⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6139,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6825 u28 28),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3519,(R (R Z7253 u82 82) u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R Z7486 u118 118),(R u65 Z116 65)⟩,⟨Z983,(R (R (R Z5379 u56 56) u100 100) u120 120),Z983,Z983⟩,⟨(R Z2028 u104 104),(R Z6379 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6979 u28 28),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4578 u56 56) u100 100) u120 120),Z7585,(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),Z5824,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2219 108),(R (R Z6564 u98 98) u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3127 63),Z7096,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4886 u56 56) u120 120),Z7701,(R Z562 u76 76)⟩,⟨(R Z1471 u31 31),Z6032,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2396 u102 102),Z6742,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3270 63),(R (R Z7192 u82 82) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5120,(R Z7827 u104 104),(R (R u15 Z741 15) u31 31)⟩,⟨Z1808,(R Z6170 u82 82),Z1808,Z1808⟩,⟨(R u113 Z2621 113),(R (R Z6846 u98 98) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,(R (R Z7277 u82 82) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,Z3886,(R (R Z7511 u28 28) u88 88),Z164⟩,⟨Z1048,(R (R Z5451 u56 56) u120 120),Z1048,Z1048⟩,⟨Z2105,Z6438,Z2105,Z2105⟩,⟨Z3005,Z7010,Z3005,Z3005⟩⟩,⟨⟨Z376,(R (R Z4700 u56 56) u120 120),Z7629,Z376⟩,⟨Z1280,Z5849,Z1280,Z1280⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6598,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3195,(R Z7117 u28 28),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),(R Z4914 u76 76),(R Z7732 u118 118),(R u79 Z647 79)⟩,⟨Z1500,Z6071,Z1500,Z1500⟩,⟨(R Z2476 u44 44),(R Z6765 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3372,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z760 15),Z5174,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1834,(R Z6200 u82 82),Z1834,Z1834⟩,⟨(R Z2669 u56 56),Z6880,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3649,(R Z7322 u98 98),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R Z7380 u104 104),(R u65 Z26 65)⟩,⟨(R u26 Z875 26),(R Z5269 u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u38 Z1929 38),(R Z6248 u28 28),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2744 113),(R Z6909 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4180 u56 56) u120 120),(R Z7538 u88 88),(R u65 Z233 65)⟩,⟨Z1084,(R Z5761 u100 100),Z1084,Z1084⟩,⟨Z2142,(R (R Z6488 u28 28) u118 118),Z2142,Z2142⟩,⟨(R u127 Z3062 127),(R Z7047 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4763,(R (R Z7651 u28 28) u98 98),(R u65 Z447 65)⟩,⟨(R (R u26 Z1314 26) u28 28),Z5943,(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨Z2352,(R Z6666 u118 118),Z2352,Z2352⟩,⟨(R Z3229 u118 118),(R Z7150 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z704,(R (R (R Z4999 u56 56) u76 76) u120 120),(R Z7756 u98 98),Z704⟩,⟨Z1546,(R Z6114 u88 88),Z1546,Z1546⟩,⟨(R u113 Z2530 113),(R Z6806 u28 28),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,(R (R Z7238 u82 82) u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,Z7420,(R u1 Z45 1)⟩,⟨Z965,(R (R Z5311 u56 56) u120 120),Z965,Z965⟩,⟨Z1977,(R Z6310 u98 98),Z1977,Z1977⟩,⟨(R Z2855 u120 120),(R Z6955 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z290,Z4448,(R Z7565 u88 88),Z290⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z5781 u100 100),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2169,(R Z6540 u98 98),Z2169,Z2169⟩,⟨(R u108 Z3109 108),(R (R Z7083 u28 28) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4828 u100 100),(R Z7684 u28 28),(R (R Z509 u76 76) u90 90)⟩,⟨Z1393,Z5996,Z1393,Z1393⟩,⟨(R u38 Z2368 38),(R Z6714 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3256 127),(R Z7175 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z721,(R (R (R Z5054 u56 56) u76 76) u120 120),Z7795,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6144 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6829 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3546,(R (R Z7258 u82 82) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R (R Z7491 u88 88) u98 98),(R u65 Z127 65)⟩,⟨Z1005,(R (R Z5394 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u38 Z2034 38),(R Z6398 u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2965,(R Z6985 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),(R Z4586 u100 100),(R (R Z7590 u98 98) u104 104),(R u79 Z343 79)⟩,⟨(R u32 Z1184 32),Z5828,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2229,Z6570,Z2229,Z2229⟩,⟨(R u127 Z3152 127),(R Z7100 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4892,Z7708,(R Z587 u44 44)⟩,⟨Z1481,Z6042,Z1481,Z1481⟩,⟨(R Z2400 u102 102),(R Z6749 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3293 127),(R Z7198 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z745 79),Z5137,(R Z7831 u104 104),(R u79 Z745 79)⟩,⟨(R Z1813 u100 100),(R (R Z6178 u82 82) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2632 113),Z6853,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,(R (R Z7288 u82 82) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4038 u56 56) u120 120),(R (R Z7515 u88 88) u104 104),Z179⟩,⟨Z1057,(R (R Z5496 u56 56) u120 120),Z1057,Z1057⟩,⟨Z2110,Z6448,Z2110,Z2110⟩,⟨(R Z3014 u90 90),(R Z7018 u104 104),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z380,(R (R Z4712 u56 56) u120 120),(R (R Z7633 u28 28) u98 98),Z380⟩,⟨(R Z1286 u90 90),(R (R Z5854 u56 56) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2318,Z6615,Z2318,Z2318⟩,⟨Z3199,Z7125,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4927 u76 76) u100 100),(R Z7737 u98 98),(R u79 Z658 79)⟩,⟨(R u32 Z1504 32),Z6087,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u108 Z2492 108),Z6776,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3395,(R (R Z7217 u82 82) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5183,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1843 u44 44),(R (R Z6207 u82 82) u104 104),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2673 u56 56),Z6888,(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3680,(R (R Z7333 u28 28) u98 98),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3739,(R Z7400 u88 88),(R u65 Z30 65)⟩,⟨Z939,(R (R (R Z5274 u56 56) u100 100) u120 120),Z939,Z939⟩,⟨(R u38 Z1933 38),(R Z6267 u104 104),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2763 38),(R Z6916 u82 82),(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨Z247,(R (R Z4244 u56 56) u120 120),(R Z7545 u88 88),Z247⟩,⟨Z1088,(R Z5768 u100 100),Z1088,Z1088⟩,⟨Z2146,(R Z6495 u98 98),Z2146,Z2146⟩,⟨Z3073,(R Z7052 u82 82),Z3073,Z3073⟩⟩,⟨⟨Z455,Z4777,(R Z7657 u28 28),Z455⟩,⟨(R (R Z1366 u28 28) u31 31),Z5960,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u38 Z2356 38),Z6691,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3235 63),(R (R Z7156 u104 104) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z709,(R (R Z5017 u76 76) u100 100),(R Z7765 u98 98),Z709⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6122 u28 28),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),Z6815,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,(R Z7244 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3810,(R Z7442 u118 118),Z88⟩,⟨Z970,(R (R Z5349 u56 56) u120 120),Z970,Z970⟩,⟨Z2002,Z6346,Z2002,Z2002⟩,⟨(R u49 Z2921 49),(R Z6959 u28 28),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4502 u56 56) u120 120),(R Z7569 u28 28),(R Z297 u102 102)⟩,⟨Z1130,(R (R (R Z5786 u56 56) u100 100) u120 120),Z1130,Z1130⟩,⟨(R u108 Z2178 108),(R Z6547 u98 98),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3113 108),(R Z7087 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4846 u56 56) u120 120),(R Z7689 u98 98),(R u15 Z518 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6014,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2380,(R Z6731 u82 82),Z2380,Z2380⟩,⟨(R u127 Z3260 127),(R Z7180 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5070 u56 56) u120 120),(R Z7802 u104 104),(R u15 Z727 15)⟩,⟨Z1736,Z6155,Z1736,Z1736⟩,⟨(R u49 Z2551 49),Z6836,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3574,(R Z7264 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z139,Z3873,(R Z7500 u88 88),Z139⟩,⟨(R (R Z1018 u82 82) u88 88),Z5402,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z2041 38),Z6406,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u26 Z2981 26),(R (R Z6994 u98 98) u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z353,(R (R Z4640 u56 56) u120 120),Z7601,Z353⟩,⟨(R u32 Z1196 32),Z5834,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u108 Z2271 108),(R Z6576 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3163 127),(R Z7107 u28 28),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4898 u56 56) u120 120),(R Z7715 u104 104),(R (R Z591 u28 28) u44 44)⟩,⟨Z1491,(R Z6056 u28 28),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6753 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R (R (R Z7203 u28 28) u82 82) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),(R Z5153 u100 100),(R Z7842 u118 118),(R u79 Z750 79)⟩,⟨Z1819,(R (R Z6187 u28 28) u82 82),Z1819,Z1819⟩,⟨(R u113 Z2636 113),(R Z6861 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,(R (R Z7292 u82 82) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4084 u76 76) u100 100),(R Z7521 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1071,(R (R Z5507 u56 56) u120 120),Z1071,Z1071⟩,⟨Z2116,(R (R Z6456 u28 28) u98 98),Z2116,Z2116⟩,⟨Z3018,(R Z7032 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4725 u56 56) u120 120),(R Z7637 u28 28),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1295 26),(R (R Z5863 u56 56) u120 120),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2329,(R Z6622 u118 118),Z2329,Z2329⟩,⟨Z3209,(R Z7129 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z688,(R Z4936 u76 76),(R (R Z7741 u98 98) u104 104),Z688⟩,⟨(R u32 (R u26 Z1511 26) 32),Z6092,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u49 Z2510 49),Z6790,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3433,(R Z7224 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5189,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1911,(R Z6218 u82 82),Z1911,Z1911⟩,⟨(R Z2695 u120 120),Z6895,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3686,(R Z7342 u28 28),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37468 ok37468)
