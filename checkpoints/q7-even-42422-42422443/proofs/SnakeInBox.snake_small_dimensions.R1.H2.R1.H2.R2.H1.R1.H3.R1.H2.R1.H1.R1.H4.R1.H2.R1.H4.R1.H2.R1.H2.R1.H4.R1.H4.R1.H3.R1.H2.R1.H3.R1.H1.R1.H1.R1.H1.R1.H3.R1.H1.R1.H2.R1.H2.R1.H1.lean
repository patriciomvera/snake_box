import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s29021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497560630) (lf 7785480252) (lf 57349)) (node (lf 57727112241161) (lf 963869282075574312) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618214931) (lf 122606552645644) (lf 50033618214931) (lf 50033618214931)) (node (lf 14020102025499227619388) (lf 909817289648668684) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 109960827576454) (lf 9664036880) (lf 109960827576454) (lf 109960827576454)) (node (lf 64324987297813) (lf 12885426220) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733373595) (lf 1004413778584485924) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424537) (lf 8117306064141126238228) (lf 3424537) (lf 3424537))) (node (node (lf 83418980840614172431630340) (lf 1135006070465789976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001260109995) (lf 1135006070466052148) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 122609103093820) (lf 7047258149) (lf 7047258149)) (node (lf 3244369) (lf 6789203550022498926628) (lf 3244369) (lf 3244369))) (node (node (lf 778273) (lf 8043591149838238384156) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 1117024662405972080) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577880275) (lf 6789068426640514777096) (lf 16577880275) (lf 16577880275)) (node (lf 109964250185744) (lf 7305739408983605051434) (lf 109964250185744) (lf 109964250185744)))) (node (node (node (lf 1335435) (lf 113263121031246) (lf 1335435) (lf 1335435)) (node (lf 1351112876580225060) (lf 1135012667535654952) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 64327135158293) (lf 111063492804620) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105583) (lf 93462515236876) (lf 2105583) (lf 2105583))) (node (node (lf 42334217707533) (lf 9664364560) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107957911) (lf 14362001452) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398229021) (lf 860288695038050342) (lf 51133398229021) (lf 51133398229021)) (node (lf 3162407) (lf 801722101559345172) (lf 3162407) (lf 3162407))) (node (node (lf 12282159239) (lf 112163608428568) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 927841584434233398) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642281) (lf 1004423676470984774) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 945846087204700196) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 9150449837458353291292) (lf 1237135) (lf 1237135)) (node (lf 58829979623499) (lf 1117005965339295822) (lf 58829979623499) (lf 58829979623499)) (node (lf 112434676557187076642734132) (lf 6567788562548890320904) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 810737553593761820) (lf 8117540263416377835562) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 10000343173) (lf 14631067738) (lf 10000343173) (lf 10000343173)) (node (lf 92487031301390908245950482) (lf 136347495596072) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441649815) (lf 14966226956) (lf 119311441649815) (lf 119311441649815)) (node (lf 8658067521) (lf 990893079265738764) (lf 8658067521) (lf 8658067521))) (node (node (lf 13892706443) (lf 10469212184) (lf 13892706443) (lf 13892706443)) (node (lf 31339772813337) (lf 131954818023470) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135028616763637916) (lf 105014769451050) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3473719) (lf 7748524305053594992660) (lf 3473719) (lf 3473719))) (node (node (lf 1269787) (lf 14630469656) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 1135017069743407162) (lf 1581247) (lf 1581247)) (node (lf 15772246187) (lf 990907373118521426) (lf 15772246187) (lf 15772246187)) (node (lf 3539313) (lf 990882085760368676) (lf 3539313) (lf 3539313))) (node (node (lf 319523) (lf 119857237147676) (lf 319523) (lf 319523)) (node (lf 630859) (lf 138552827412566) (lf 630859) (lf 630859)) (node (lf 66528440295481) (lf 801715508247674888) (lf 66528440295481) (lf 66528440295481)) (node (lf 1597480) (lf 972875383832248370) (lf 1597480) (lf 1597480)))) (node (node (node (lf 11208417415) (lf 900805697044971536) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864371) (lf 98961684070444) (lf 64325255864371) (lf 64325255864371)) (node (lf 136903762043081) (lf 81370840555540) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326211) (lf 972892974139195404) (lf 3326211) (lf 3326211))) (node (node (lf 12013707411) (lf 360472) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 837768492375031860) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 122607492825138) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 6789149506826970382372) (lf 3178821) (lf 3178821))) (node (node (lf 33537050976269) (lf 1134992876326158364) (lf 33537050976269) (lf 33537050976269)) (node (lf 178126521466884) (lf 1135012667535818816) (lf 178126521466884) (lf 178126521466884)) (node (lf 7449731119) (lf 14966227048) (lf 7449731119) (lf 7449731119)) (node (lf 3441021) (lf 828753598686363686) (lf 3441021) (lf 3441021))) (node (node (lf 1026919682161262724) (lf 119852807585832) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 113813078204559) (lf 122604673794056) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389615707) (lf 738671705165299724) (lf 8389615707) (lf 8389615707)) (node (lf 107214866432046) (lf 8117540271112959230008) (lf 107214866432046) (lf 107214866432046))))) (node (node (node (node (lf 155655) (lf 13087719478) (lf 945866980207509578) (lf 155655)) (node (lf 57728185999369) (lf 1135006070465789992) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361377491) (lf 93464864047116) (lf 133605361377491) (lf 133605361377491)) (node (lf 14020102025498824769596) (lf 90166933094412) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 5033271307) (lf 810727103401459728) (lf 5033271307) (lf 5033271307)) (node (lf 101716973625493) (lf 13422460972) (lf 101716973625493) (lf 101716973625493)) (node (lf 138003407855771) (lf 972867685841567780) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522845) (lf 6789149498030877360148) (lf 3522845) (lf 3522845))) (node (node (lf 99516339626117) (lf 12214255640) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998078618) (lf 136351522422836) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876133) (lf 118753631862844) (lf 1876133) (lf 1876133)) (node (lf 3359063) (lf 801730900605157412) (lf 3359063) (lf 3359063))) (node (node (lf 516111) (lf 819740899725983772) (lf 516111) (lf 516111)) (node (lf 8486430125394151096454) (lf 13690896460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16309182643) (lf 666607518621007880) (lf 16309182643) (lf 16309182643)) (node (lf 13087408144) (lf 828755797709619242) (lf 13087408144) (lf 13087408144)))) (node (node (node (lf 7158066364012550996100) (lf 112163272949836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594852366) (lf 117661166649384) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610133) (lf 115455096930316) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056431) (lf 990885382684229644) (lf 2056431) (lf 2056431))) (node (node (lf 81000833945388945089052676) (lf 138548129792016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802102669463) (lf 16912449580) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718556701) (lf 1004411579695415334) (lf 68725718556701) (lf 68725718556701)) (node (lf 3506477) (lf 7748461254658811691028) (lf 3506477) (lf 3506477))) (node (node (lf 13745439023113) (lf 131954818023448) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738221912093) (lf 136351656640566) (lf 35738221912093) (lf 35738221912093)) (node (lf 13282196226605860044840) (lf 122608835002438) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3342691) (lf 90167738597412) (lf 3342691) (lf 3342691))) (node (node (lf 1826959) (lf 13423050780) (lf 1826959) (lf 1826959)) (node (lf 120410416455883) (lf 138552290541646) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986667575) (lf 8117315064743311228936) (lf 7986667575) (lf 7986667575)) (node (lf 864780749122306076) (lf 7453313365971596410930) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 1105927) (lf 16107724912) (lf 1105927) (lf 1105927)) (node (lf 100617462112403) (lf 14630469672) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116066455) (lf 765693306889125908) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050873) (lf 111055640952844) (lf 17249050873) (lf 17249050873))) (node (node (lf 1140973577) (lf 98959536488472) (lf 1140973577) (lf 1140973577)) (node (lf 66524816023607) (lf 119852807913518) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 972882534281707562) (lf 778327) (lf 778327)) (node (lf 3473723) (lf 7969939277134040809492) (lf 3473723) (lf 3473723))) (node (node (lf 10537361555) (lf 85764860084252) (lf 10537361555) (lf 10537361555)) (node (lf 11806208975238779568160) (lf 136351925076026) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16980517093) (lf 122609640308818) (lf 16980517093) (lf 16980517093)) (node (lf 3342709) (lf 7453250308979743342630) (lf 3342709) (lf 3342709))) (node (node (lf 1368227) (lf 9150666010240467468316) (lf 1368227) (lf 1368227)) (node (lf 761933) (lf 136355548954736) (lf 761933) (lf 761933)) (node (lf 66527500640313) (lf 828737106011947016) (lf 66527500640313) (lf 66527500640313)) (node (lf 102265520603180) (lf 909828284765143096) (lf 102265520603180) (lf 102265520603180)))) (node (node (node (lf 13745036271623) (lf 79167790317584) (lf 13745036271623) (lf 13745036271623)) (node (lf 29140480991253) (lf 1135006070465789996) (lf 29140480991253) (lf 29140480991253)) (node (lf 136354006221000) (lf 860278799299035172) (lf 136354006221000) (lf 136354006221000)) (node (lf 3293449) (lf 118754235842572) (lf 3293449) (lf 3293449))) (node (node (lf 12013756563) (lf 13422149656) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 105565196386356) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 1004411580903374904) (lf 1990887) (lf 1990887)) (node (lf 3293509) (lf 8117315080136474017828) (lf 3293509) (lf 3293509))) (node (node (lf 85837127537679366701088780) (lf 85767544471580) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 112163608494156) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 765686706262343688) (lf 16040943823) (lf 16040943823)) (node (lf 3383707) (lf 91266444918822) (lf 3383707) (lf 3383707))) (node (node (lf 56628540203047) (lf 138546786959400) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978770998018190) (lf 972852292678778888) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980599019) (lf 828743699054886924) (lf 16980599019) (lf 16980599019)) (node (lf 1597486) (lf 990893080876646456) (lf 1597486) (lf 1597486))))) (node (node (node (node (lf 1204357) (lf 12483584058) (lf 972892976018292818) (lf 1204357)) (node (lf 128655344099490) (lf 12214255656) (lf 128655344099490) (lf 128655344099490)) (node (lf 1089988771729391762) (lf 105015708942348) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1056891) (lf 828753594659684364) (lf 1056891) (lf 1056891))) (node (node (lf 13624270987) (lf 918844284810657808) (lf 13624270987) (lf 13624270987)) (node (lf 828761849185206420) (lf 136352864600108) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029675162) (lf 105014367158308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490079) (lf 747678909788897300) (lf 3490079) (lf 3490079))) (node (node (lf 98966046916740) (lf 102260219002904) (lf 98966046916740) (lf 98966046916740)) (node (lf 35738222026797) (lf 7527136373262611120182) (lf 35738222026797) (lf 35738222026797)) (node (lf 6912794663) (lf 6980100156) (lf 6912794663) (lf 6912794663)) (node (lf 3211609) (lf 7453313358275015016484) (lf 3211609) (lf 3211609))) (node (node (lf 1319063) (lf 7527109337371195686940) (lf 1319063) (lf 1319063)) (node (lf 14497161414) (lf 117661435084876) (lf 14497161414) (lf 14497161414)) (node (lf 68727597867093) (lf 6567779555349635563528) (lf 68727597867093) (lf 68727597867093)) (node (lf 100066497314840) (lf 990885382684377130) (lf 100066497314840) (lf 100066497314840)))) (node (node (node (lf 2483101701) (lf 113262784577614) (lf 2483101701) (lf 2483101701)) (node (lf 1966272) (lf 136352864600104) (lf 1966272) (lf 1966272)) (node (lf 1761367) (lf 122610042732556) (lf 1761367) (lf 1761367)) (node (lf 2023647) (lf 97860561813516) (lf 2023647) (lf 2023647))) (node (node (lf 81000834017453136398098436) (lf 810733698323546136) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7010591510958326464662) (lf 109963242799150) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766861) (lf 1004421475300212774) (lf 139103053766861) (lf 139103053766861)) (node (lf 3457327) (lf 828743703081713684) (lf 3457327) (lf 3457327))) (node (node (lf 48932092846101) (lf 13690830872) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570810925) (lf 7527136375461634375738) (lf 68723570810925) (lf 68723570810925)) (node (lf 1958123) (lf 990902975072010314) (lf 1958123) (lf 1958123)) (node (lf 3309929) (lf 7969939285930133831716) (lf 3309929) (lf 3309929))) (node (node (lf 2214830097) (lf 7600977378459460927516) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 14630469716) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130743) (lf 765686707470549000) (lf 16712130743) (lf 16712130743)) (node (lf 1116982328255512604) (lf 972875381952970802) (lf 1116982328255512604) (lf 1116982328255512604)))) (node (node (node (lf 4764852231) (lf 16913031292) (lf 4764852231) (lf 4764852231)) (node (lf 8929061901273753084066) (lf 1117024657037197352) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061472918) (lf 122605479100436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018049) (lf 6979813388) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805715081) (lf 112155286634520) (lf 10805715081) (lf 10805715081)) (node (lf 35737953542185) (lf 16643981358) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827023) (lf 122606955855914) (lf 1827023) (lf 1827023)) (node (lf 3309885) (lf 8117540251321749930004) (lf 3309885) (lf 3309885))) (node (node (lf 12550627475) (lf 837755296490520604) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 13423345728) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 138554573144292) (lf 122610042863704) (lf 138554573144292) (lf 138554573144292)) (node (lf 3449251) (lf 801731997163995174) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 100059182366760) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832738507) (lf 14966128703) (lf 14832738507) (lf 14832738507)) (node (lf 141303956054201) (lf 990866690986704904) (lf 141303956054201) (lf 141303956054201)) (node (lf 117658683621420) (lf 101162854875192) (lf 117658683621420) (lf 117658683621420)))) (node (node (node (lf 9740061028098481635332) (lf 79170474672144) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538930286613) (lf 109963645501484) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398278219) (lf 1004400584444756004) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326221) (lf 6272631656766815633428) (lf 3326221) (lf 3326221))) (node (node (lf 1220629) (lf 837768490630152216) (lf 1220629) (lf 1220629)) (node (lf 136351858475188) (lf 918833285667848244) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925315) (lf 1004421476508172344) (lf 1925315) (lf 1925315)) (node (lf 3227975) (lf 765702100633337892) (lf 3227975) (lf 3227975))) (node (node (lf 121506840682645) (lf 85767544487964) (lf 121506840682645) (lf 121506840682645)) (node (lf 1468229558850871302) (lf 13826064462) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1657395039200723048) (lf 909801896485683208) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506559) (lf 945847188998209574) (lf 3506559) (lf 3506559))) (node (node (lf 126455045701766) (lf 136347495284776) (lf 126455045701766) (lf 126455045701766)) (node (lf 7583948817) (lf 74773770788872) (lf 7583948817) (lf 7583948817)) (node (lf 16846315707) (lf 81370839941132) (lf 16846315707) (lf 16846315707)) (node (lf 963869287243235380) (lf 111057654333500) (lf 963869287243235380) (lf 963869287243235380))))) (node (node (node (node (lf 1204359) (lf 927847087293972544) (lf 990910673062690904) (lf 1204359)) (node (lf 33538124898341) (lf 109964048203816) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327403610195) (lf 14965768204) (lf 64327403610195) (lf 64327403610195)) (node (lf 909407) (lf 972868784883023884) (lf 909407) (lf 909407))) (node (node (lf 909820593553129611) (lf 1117002668415320080) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 31339772796967) (lf 1135019264605519916) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294605) (lf 122606553301028) (lf 51133398294605) (lf 51133398294605)) (node (lf 3227941) (lf 7969759133148945661972) (lf 3227941) (lf 3227941))) (node (node (lf 5838675991) (lf 918839882200645656) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 13423263798) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781927) (lf 909835982755938374) (lf 16577781927) (lf 16577781927)) (node (lf 3440987) (lf 828752498369429540) (lf 3440987) (lf 3440987))) (node (node (lf 1269911) (lf 900825489059872796) (lf 1269911) (lf 1269911)) (node (lf 14497161352) (lf 9150666036628746534988) (lf 14497161352) (lf 14497161352)) (node (lf 68727329169461) (lf 8117306057544056471560) (lf 68727329169461) (lf 68727329169461)) (node (lf 1597464) (lf 7969903260431649685546) (lf 1597464) (lf 1597464)))) (node (node (node (lf 106501) (lf 1597524) (lf 106501) (lf 106501)) (node (lf 1466419) (lf 1135019264605519912) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 6980100108) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445859000902036996286) (lf 891813885987192844) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5301985295) (lf 918820090991050776) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 1116992771199516718) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297944780) (lf 105014501474342) (lf 138553297944780) (lf 138553297944780)) (node (lf 3309875) (lf 972858889278554132) (lf 3309875) (lf 3309875))) (node (node (lf 84628054252200188107210772) (lf 1080977167783411736) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 532543) (lf 9298023806540972556346) (lf 532543) (lf 532543)) (node (lf 16040943819) (lf 111058459639871) (lf 16040943819) (lf 16040943819)) (node (lf 3408241) (lf 8117540260117842952228) (lf 3408241) (lf 3408241))) (node (node (lf 10805813393) (lf 9298077833243826683932) (lf 10805813393) (lf 10805813393)) (node (lf 8634004080183119200394) (lf 16912449620) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781943) (lf 765686711228645384) (lf 16577781943) (lf 16577781943)) (node (lf 105564055535656) (lf 891810590539431986) (lf 105564055535656) (lf 105564055535656)))) (node (node (node (lf 11208302727) (lf 109960826650640) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 376876) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 945837291984273428) (lf 48934106603545) (lf 48934106603545)) (node (lf 3219847) (lf 972888576092618764) (lf 3219847) (lf 3219847))) (node (node (lf 5570207763) (lf 98959536521240) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119913) (lf 900819993112264756) (lf 66524279119913) (lf 66524279119913)) (node (lf 942115) (lf 1004418177570586674) (lf 942115) (lf 942115)) (node (lf 3440961) (lf 990873289667346452) (lf 3440961) (lf 3440961))) (node (node (lf 14698373275) (lf 85767544438812) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 112163071557696) (lf 1630403) (lf 1630403)) (node (lf 138554573095116) (lf 122610311299164) (lf 138554573095116) (lf 138554573095116)) (node (lf 3219847) (lf 7453313359374526644262) (lf 3219847) (lf 3219847))) (node (node (lf 98967120789636) (lf 112155286667304) (lf 98967120789636) (lf 98967120789636)) (node (lf 7449731147) (lf 1004392885984198664) (lf 7449731147) (lf 7449731147)) (node (lf 136905708208312) (lf 945830696323792904) (lf 136905708208312) (lf 136905708208312)) (node (lf 1335340) (lf 7969903268128231079992) (lf 1335340) (lf 1335340)))) (node (node (node (lf 79174032212100) (lf 1116971880478474256) (lf 79174032212100) (lf 79174032212100)) (node (lf 64325255864341) (lf 1116994970222805036) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439179) (lf 122606552842276) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293461) (lf 7305649324896429572116) (lf 3293461) (lf 3293461))) (node (node (lf 46732801187861) (lf 963869282075574296) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064487979) (lf 113261777895476) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 108864469516348) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195211) (lf 7969759141945038684196) (lf 3195211) (lf 3195211))) (node (node (lf 120957017759898) (lf 7084360458003596869660) (lf 120957017759898) (lf 120957017759898)) (node (lf 113812943986823) (lf 14631370842) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852679251) (lf 74774575415304) (lf 7852679251) (lf 7852679251)) (node (lf 810737552788455440) (lf 6789203553321033809962) (lf 810737552788455440) (lf 810737552788455440))) (node (node (lf 22542605918217) (lf 109963242799144) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513271052682756112) (lf 81370235961356) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 9298289549712696230074) (lf 801730896981164044) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 13087703092) (lf 118754235842620) (lf 13087703092) (lf 13087703092)))))) (node (node (node (node (node (lf 90117) (lf 107214598209590) (lf 909835984165224518) (lf 90117)) (node (lf 31338833158153) (lf 981883680853491752) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470512453668972429395) (lf 105014500835340) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 114852675792889672658288700) (lf 945846087204503564) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 109960827576452) (lf 109960826830864) (lf 109960827576452) (lf 109960827576452)) (node (lf 101716973740197) (lf 1116998268757737516) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003542139035) (lf 945846088077295652) (lf 138003542139035) (lf 138003542139035)) (node (lf 3490073) (lf 738671709728833556) (lf 3490073) (lf 3490073))) (node (node (lf 83418980840616371454885892) (lf 864791188308672536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260109979) (lf 117659824472116) (lf 138001260109979) (lf 138001260109979)) (node (lf 958565) (lf 115455096930364) (lf 958565) (lf 958565)) (node (lf 3162451) (lf 801730897652367396) (lf 3162451) (lf 3162451))) (node (node (lf 221207) (lf 98966515908636) (lf 221207) (lf 221207)) (node (lf 118211393151111) (lf 8043708269816829296716) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577880243) (lf 666607515668217864) (lf 16577880243) (lf 16577880243)) (node (lf 918823943845543952) (lf 7453313361573549899818) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 1597579) (lf 1638563) (lf 1597579) (lf 1597579)) (node (lf 1351112876580225036) (lf 112163608428584) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 6241853525) (lf 111057050353676) (lf 6241853525) (lf 6241853525)) (node (lf 2105567) (lf 909820588183601164) (lf 2105567) (lf 2105567))) (node (node (lf 24740957888517) (lf 117657408552976) (lf 24740957888517) (lf 24740957888517)) (node (lf 135802102669491) (lf 14630469676) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 1004403883113906214) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326247) (lf 801722105317441556) (lf 3326247) (lf 3326247))) (node (node (lf 14429642887) (lf 113263120072728) (lf 14429642887) (lf 14429642887)) (node (lf 35738221977645) (lf 12214501430) (lf 35738221977645) (lf 35738221977645)) (node (lf 13282196226605860044900) (lf 108858631249990) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3514795) (lf 972867685371576356) (lf 3514795) (lf 3514795))) (node (node (lf 1564823) (lf 9298023790048298139676) (lf 1564823) (lf 1564823)) (node (lf 12175328519692063703115) (lf 117661569302606) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2023543) (lf 6789149491433807593480) (lf 2023543) (lf 2023543)) (node (lf 819744752848519196) (lf 972870984980430890) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 11074084997) (lf 14631329882) (lf 11074084997) (lf 11074084997)) (node (lf 92487031319405306755432466) (lf 138546787287080) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415255) (lf 1004392886789505044) (lf 135804250415255) (lf 135804250415255)) (node (lf 8658034801) (lf 101162049536012) (lf 8658034801) (lf 8658034801))) (node (node (lf 13892706439) (lf 1080949679992307736) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136309) (lf 13690830894) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553297830044) (lf 122606955495466) (lf 138553297830044) (lf 138553297830044)) (node (lf 3506487) (lf 891794097865015316) (lf 3506487) (lf 3506487))) (node (node (lf 3959660571) (lf 16107044888) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 9298077849736501100602) (lf 1564859) (lf 1564859)) (node (lf 16980517099) (lf 1004423677276291154) (lf 16980517099) (lf 16980517099)) (node (lf 3178869) (lf 90167738957860) (lf 3178869) (lf 3178869))) (node (node (lf 352291) (lf 131951865233436) (lf 352291) (lf 352291)) (node (lf 6241755211) (lf 131956025983066) (lf 6241755211) (lf 6241755211)) (node (lf 66528306077785) (lf 828737102253850632) (lf 66528306077785) (lf 66528306077785)) (node (lf 138549404860456) (lf 990889782341763122) (lf 138549404860456) (lf 138549404860456)))) (node (node (node (lf 13355901063) (lf 702640712344371216) (lf 13355901063) (lf 13355901063)) (node (lf 33538661834789) (lf 963869282075574316) (lf 33538661834789) (lf 33538661834789)) (node (lf 136354006221000) (lf 122605479460884) (lf 136354006221000) (lf 136354006221000)) (node (lf 3350935) (lf 115455700910092) (lf 3350935) (lf 3350935))) (node (node (lf 14161191059) (lf 136347495268376) (lf 14161191059) (lf 14161191059)) (node (lf 66524279021593) (lf 900825490670485556) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876163) (lf 101159298105400) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 747687702123823140) (lf 3195205) (lf 3195205))) (node (node (lf 51129237020685) (lf 810733698323677212) (lf 51129237020685) (lf 51129237020685)) (node (lf 178127595208708) (lf 119859653066816) (lf 178127595208708) (lf 178127595208708)) (node (lf 16175194347) (lf 666607512983797768) (lf 16175194347) (lf 16175194347)) (node (lf 3506557) (lf 945847186716327974) (lf 3506557) (lf 3506557))) (node (node (lf 1368103) (lf 360488) (lf 1368103) (lf 1368103)) (node (lf 1071978770998051014) (lf 1004411577682149384) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389615675) (lf 747678904554258444) (lf 8389615675) (lf 8389615675)) (node (lf 13423370286) (lf 972878681561825336) (lf 13423370286) (lf 13423370286))))) (node (node (node (node (lf 9518673074317735018500) (lf 1135007172595253302) (lf 972888577971781706) (lf 9518673074317735018500)) (node (lf 1400875) (lf 864791188308672552) (lf 1400875) (lf 1400875)) (node (lf 133605361344659) (lf 105015306240012) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599005) (lf 90167738400780) (lf 16980599005) (lf 16980599005))) (node (node (lf 2885804043) (lf 98965710602256) (lf 2885804043) (lf 2885804043)) (node (lf 828761849185206420) (lf 117661166649388) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 138003407790235) (lf 1004421475165995044) (lf 138003407790235) (lf 138003407790235)) (node (lf 3359007) (lf 747678906030800916) (lf 3359007) (lf 3359007))) (node (node (lf 810733704834072708) (lf 1080963973643681816) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998013082) (lf 138550545711156) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892455) (lf 122610042732604) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 801730901410463780) (lf 3408215) (lf 3408215))) (node (node (lf 778255) (lf 100066027552796) (lf 778255) (lf 778255)) (node (lf 8486466154191170060422) (lf 1117004865827668044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1126035163082014898) (lf 666607519426314248) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 89620666875928) (lf 891806189405831210) (lf 89620666875928) (lf 89620666875928)))) (node (node (node (lf 1089541) (lf 13691543628) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594819598) (lf 119860189937704) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852499029) (lf 122609640030220) (lf 7852499029) (lf 7852499029)) (node (lf 2056415) (lf 93465468026892) (lf 2056415) (lf 2056415))) (node (node (lf 81000834017446539126980612) (lf 9298275985030361579536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100617327796375) (lf 1117024657037197356) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718491165) (lf 1004413778718703654) (lf 68725718491165) (lf 68725718491165)) (node (lf 3359023) (lf 7969822183543728963604) (lf 3359023) (lf 3359023))) (node (node (lf 18143619751945) (lf 136352864600088) (lf 18143619751945) (lf 18143619751945)) (node (lf 68723839311917) (lf 138550679928886) (lf 68723839311917) (lf 68723839311917)) (node (lf 13282196226605860028456) (lf 945866978798223434) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3178857) (lf 7969885242734605287460) (lf 3178857) (lf 3178857))) (node (node (lf 8191210140627507527822) (lf 1080973872201596956) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509478091) (lf 9150666037728258162766) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712130803) (lf 747672311913824264) (lf 16712130803) (lf 16712130803)) (node (lf 10940022812) (lf 7969822200036403380274) (lf 10940022812) (lf 10940022812)))) (node (node (node (lf 2617319431) (lf 16644333688) (lf 2617319431) (lf 2617319431)) (node (lf 133602945179827) (lf 16107044904) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798002144061571270) (lf 1004396185324437524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249050865) (lf 115454224334860) (lf 17249050865) (lf 17249050865))) (node (node (lf 1140957193) (lf 100059182333976) (lf 1140957193) (lf 1140957193)) (node (lf 31339772715033) (lf 688174) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 990885382885965866) (lf 778319) (lf 778319)) (node (lf 3506491) (lf 8117513229723985657876) (lf 3506491) (lf 3506491))) (node (node (lf 10537361547) (lf 85764994301980) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601592) (lf 138550948364346) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175112397) (lf 990910671653404760) (lf 16175112397) (lf 16175112397)) (node (lf 3252619) (lf 7969759143044550311974) (lf 3252619) (lf 3252619))) (node (node (lf 1400995) (lf 9298275991627431346204) (lf 1400995) (lf 1400995)) (node (lf 630797) (lf 138555109113976) (lf 630797) (lf 630797)) (node (lf 113643749955258445950812216) (lf 909801896486076424) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 105564055535660) (lf 972878680487854136) (lf 105564055535660) (lf 105564055535660)))) (node (node (node (lf 22541666164743) (lf 819734300642836496) (lf 22541666164743) (lf 22541666164743)) (node (lf 64324987412517) (lf 109963377033260) (lf 64324987412517) (lf 64324987412517)) (node (lf 136354006221000) (lf 1004393987374891044) (lf 136354006221000) (lf 136354006221000)) (node (lf 3326217) (lf 118755041148940) (lf 3326217) (lf 3326217))) (node (node (lf 14161240211) (lf 376856) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184565) (lf 13423247412) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892547) (lf 1004413779926663224) (lf 1892547) (lf 1892547)) (node (lf 3342661) (lf 747687705076613156) (lf 3342661) (lf 3342661))) (node (node (lf 85837127663781805736280084) (lf 10469343260) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834057990151) (lf 981896882375311436) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911055) (lf 801715503818178568) (lf 16040911055) (lf 16040911055)) (node (lf 3408255) (lf 91267250225190) (lf 3408255) (lf 3408255))) (node (node (lf 88859811120682653817520134) (lf 98959536537640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 1004421473286946824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980599003) (lf 81367887151116) (lf 16980599003) (lf 16980599003)) (node (lf 819754099167117364) (lf 101162855235640) (lf 819754099167117364) (lf 819754099167117364))))) (node (node (node (node (lf 1335429) (lf 13087752250) (lf 990907373722501202) (lf 1335429)) (node (lf 128654337392778) (lf 1116992771199516712) (lf 128654337392778) (lf 128654337392778)) (node (lf 1089990970752647314) (lf 122607894986764) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1056887) (lf 91263491948556) (lf 1056887) (lf 1056887))) (node (node (lf 11476885643) (lf 927851484065415184) (lf 11476885643) (lf 11476885643)) (node (lf 99517749035156) (lf 138551887888428) (lf 99517749035156) (lf 99517749035156)) (node (lf 9224371956933029609626) (lf 90166933577764) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522847) (lf 6789167512429386874900) (lf 3522847) (lf 3522847))) (node (node (lf 98966516703364) (lf 12482723864) (lf 98966516703364) (lf 98966516703364)) (node (lf 35738222026781) (lf 105565330604086) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911047) (lf 14966128700) (lf 16040911047) (lf 16040911047)) (node (lf 3277145) (lf 7748461263454904713252) (lf 3277145) (lf 3277145))) (node (node (lf 1319055) (lf 102265050841116) (lf 1319055) (lf 1319055)) (node (lf 118760746303624) (lf 119860458373196) (lf 118760746303624) (lf 118760746303624)) (node (lf 68727597867061) (lf 6789140484234552836104) (lf 68727597867061) (lf 68727597867061)) (node (lf 13423370264) (lf 93465468174378) (lf 13423370264) (lf 13423370264)))) (node (node (node (lf 73733) (lf 13826023502) (lf 73733) (lf 73733)) (node (lf 1966224) (lf 138551887888424) (lf 1966224) (lf 1966224)) (node (lf 48934106587207) (lf 120952655151116) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023615) (lf 97863514603532) (lf 2023615) (lf 2023615))) (node (node (lf 1171471) (lf 837755296490422296) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 918833285130780718) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733389981) (lf 1004423674323501094) (lf 121510733389981) (lf 121510733389981)) (node (lf 3506479) (lf 891794094777925652) (lf 3506479) (lf 3506479))) (node (node (lf 48932092846089) (lf 1080976068271767576) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570810909) (lf 864793388674187322) (lf 68723570810909) (lf 68723570810909)) (node (lf 2056427) (lf 1004423676739420234) (lf 2056427) (lf 2056427)) (node (lf 3342697) (lf 8117513238520078680100) (lf 3342697) (lf 3342697))) (node (node (lf 4362346525) (lf 918820091528314908) (lf 4362346525) (lf 4362346525)) (node (lf 120410416439435) (lf 1135026961187029076) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880279) (lf 7453250292487068925960) (lf 16577880279) (lf 16577880279)) (node (lf 1134996726765027356) (lf 990889780730888242) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 4765048839) (lf 702640708586242064) (lf 4765048839) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 1135043453861691432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 1004411578487455764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248952513) (lf 7785119756) (lf 17248952513) (lf 17248952513))) (node (node (lf 87970662170760) (lf 327704) (lf 87970662170760) (lf 87970662170760)) (node (lf 35737953542169) (lf 1117024657037197358) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 122606955954218) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 972858890352525332) (lf 3350935) (lf 3350935))) (node (node (lf 14698111123) (lf 864776894657396764) (lf 14698111123) (lf 14698111123)) (node (lf 12953526433) (lf 1117002671636545600) (lf 12953526433) (lf 12953526433)) (node (lf 131957100675276) (lf 118755041206360) (lf 131957100675276) (lf 131957100675276)) (node (lf 3506553) (lf 801732000922091558) (lf 3506553) (lf 3506553))) (node (node (lf 88255274378863047984037892) (lf 102258474057768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14765629642) (lf 74773166129160) (lf 14765629642) (lf 14765629642)) (node (lf 140754200477912) (lf 74773770502152) (lf 140754200477912) (lf 140754200477912)) (node (lf 117660831105068) (lf 7748524324844804292664) (lf 117660831105068) (lf 117660831105068)))) (node (node (node (lf 9740061028098951421956) (lf 963849490866176016) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 64325524332597) (lf 918836583665713196) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626072694859) (lf 860288694903832612) (lf 67626072694859) (lf 67626072694859)) (node (lf 3490065) (lf 6567779561946705330196) (lf 3490065) (lf 3490065))) (node (node (lf 29139004497941) (lf 864790088797028376) (lf 29139004497941) (lf 29139004497941)) (node (lf 136352328261814) (lf 112162266251316) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925283) (lf 105015709335608) (lf 1925283) (lf 1925283)) (node (lf 3260743) (lf 7305676355290286866468) (lf 3260743) (lf 3260743))) (node (node (lf 87971467575444) (lf 1116978477548290076) (lf 87971467575444) (lf 87971467575444)) (node (lf 1468229559387742214) (lf 117661166649428) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1974511) (lf 972852292208394248) (lf 1974511) (lf 1974511)) (node (lf 878287698908119056) (lf 972868785957175334) (lf 878287698908119056) (lf 878287698908119056))) (node (node (lf 1035927981061849222) (lf 819754091852234792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583932433) (lf 74774576095240) (lf 7583932433) (lf 7583932433)) (node (lf 16846250203) (lf 81371645247500) (lf 16846250203) (lf 16846250203)) (node (lf 963877534721294388) (lf 115455700910140) (lf 963877534721294388) (lf 963877534721294388))))) (node (node (node (node (lf 1335431) (lf 981890282822516800) (lf 118755041280088) (lf 1335431)) (node (lf 24741897609229) (lf 918839882200645672) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241820755) (lf 108864469516300) (lf 6241820755) (lf 6241820755)) (node (lf 115457138689183988937637950) (lf 91266444738572) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 24740957888523) (lf 1135017066924834832) (lf 24740957888523) (lf 24740957888523)) (node (lf 93696104730989123407855638) (lf 13825065004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605909) (lf 860280998456541222) (lf 68725718605909) (lf 68725718605909)) (node (lf 3260709) (lf 765693307493105684) (lf 3260709) (lf 3260709))) (node (node (lf 5838921751) (lf 105558753935384) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 1080973873946427446) (lf 68723570860085) (lf 68723570860085)) (node (lf 15503777959) (lf 1004418178912763974) (lf 15503777959) (lf 15503777959)) (node (lf 3490139) (lf 828752499174735908) (lf 3490139) (lf 3490139))) (node (node (lf 1269903) (lf 7527136358968959959068) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 9298276018015710412876) (lf 1663051) (lf 1663051)) (node (lf 112434676557187077582389332) (lf 738665112659066888) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 85764591607836) (lf 909820590197129258) (lf 85764591607836) (lf 85764591607836)))) (node (node (node (lf 2483200005) (lf 138551552344148) (lf 2483200005) (lf 2483200005)) (node (lf 32439284441139) (lf 13825065000) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415315) (lf 14966128652) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105473) (lf 909828284765110284) (lf 2105473) (lf 2105473))) (node (node (lf 9731956875) (lf 927827290380009496) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 102260219002926) (lf 1515577) (lf 1515577)) (node (lf 121510666272924) (lf 122606687518758) (lf 121510666272924) (lf 121510666272924)) (node (lf 3326259) (lf 990873288056471572) (lf 3326259) (lf 3326259))) (node (node (lf 84628054252196339615170568) (lf 688152) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516155) (lf 109963645714490) (lf 516155) (lf 516155)) (node (lf 16040943787) (lf 111058459811914) (lf 16040943787) (lf 16040943787)) (node (lf 3441009) (lf 972867686445547556) (lf 3441009) (lf 3441009))) (node (node (lf 12953329821) (lf 10469670940) (lf 12953329821) (lf 12953329821)) (node (lf 8634058123378647646346) (lf 119861129461846) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577650871) (lf 6789203534629336137736) (lf 16577650871) (lf 16577650871)) (node (lf 13423370280) (lf 909824989048946738) (lf 13423370280) (lf 13423370280)))) (node (node (node (lf 13355786375) (lf 79170474541072) (lf 13355786375) (lf 13355786375)) (node (lf 33538930286643) (lf 109963242799148) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426882073) (lf 1004421474092253204) (lf 66526426882073) (lf 66526426882073)) (node (lf 3285391) (lf 990902974870536204) (lf 3285391) (lf 3285391))) (node (node (lf 5570453523) (lf 105557411594264) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119897) (lf 7527091336166825705524) (lf 66524279119897) (lf 66524279119897)) (node (lf 13060808272824844976162) (lf 1004423675128807474) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3506497) (lf 81371645935636) (lf 3506497) (lf 3506497))) (node (node (lf 8043618171440365453450) (lf 963856087935942684) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 9150503900445091135552) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 120954064461916) (lf 1957999) (lf 1957999)) (node (lf 3375485) (lf 7969822193439333613606) (lf 3375485) (lf 3375485))) (node (node (lf 125356406513826) (lf 113254932512808) (lf 125356406513826) (lf 125356406513826)) (node (lf 7449731143) (lf 1004393985495842824) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315055288) (lf 972852293282758664) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 1597484) (lf 909828286778523704) (lf 1597484) (lf 1597484)))) (node (node (node (lf 900799099506311300) (lf 810727101253910544) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538661720085) (lf 109964048203820) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003542139091) (lf 891802892548751396) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326229) (lf 7453223277486374420500) (lf 3326229) (lf 3326229))) (node (node (lf 83417800140907063963435012) (lf 981883680853491736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665754) (lf 963869282075836468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 108858027065404) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 8117333094534983532580) (lf 3244363) (lf 3244363))) (node (node (lf 120956816408724) (lf 7527082315773431414812) (lf 120956816408724) (lf 120956816408724)) (node (lf 127008023060679) (lf 16107765872) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852679219) (lf 6051198663690790535176) (lf 7852679219) (lf 7852679219)) (node (lf 819744752043212816) (lf 7453286339975785627690) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 57727112241189) (lf 918833285130780712) (lf 57727112241189) (lf 57727112241189)) (node (lf 184725470281744) (lf 122605478772748) (lf 184725470281744) (lf 184725470281744)) (node (lf 2072701) (lf 828752495148040204) (lf 2072701) (lf 2072701)) (node (lf 878304194132918326) (lf 118755041148988) (lf 878304194132918326) (lf 878304194132918326)))))) (node (node (node (node (node (lf 155653) (lf 963877534855512118) (lf 945864781184254022) (lf 155653)) (node (lf 57728185999397) (lf 12080021544) (lf 57728185999397) (lf 57728185999397)) (node (lf 12470512451469814947858) (lf 122606686879756) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 14020102025499227422780) (lf 972867685371379724) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1138699) (lf 918813493921431568) (lf 1138699) (lf 1138699)) (node (lf 101716973740181) (lf 112163608428588) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855819) (lf 1004418176631062564) (lf 138003407855819) (lf 138003407855819)) (node (lf 3391773) (lf 738671710534139924) (lf 3391773) (lf 3391773))) (node (node (lf 83418980840616371656237060) (lf 109963377033240) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 855786745484361882) (lf 119858847760436) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852564517) (lf 122609640030268) (lf 7852564517) (lf 7852564517)) (node (lf 3277139) (lf 7969795170742057713700) (lf 3277139) (lf 3277139))) (node (node (lf 221199) (lf 9297969746852769595420) (lf 221199) (lf 221199)) (node (lf 8486466157489772093634) (lf 113263388508236) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846315731) (lf 7748299118475156291592) (lf 16846315731) (lf 16846315731)) (node (lf 107212048072720) (lf 7969822195638356869162) (lf 107212048072720) (lf 107212048072720)))) (node (node (node (lf 1335443) (lf 1638595) (lf 1335443) (lf 1335443)) (node (lf 1351112876580175884) (lf 113263120072744) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 7852466261) (lf 122609103093772) (lf 7852466261) (lf 7852466261)) (node (lf 2105535) (lf 945849385739436044) (lf 2105535) (lf 2105535))) (node (node (lf 42334217805837) (lf 119856431841296) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 16107044908) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556749) (lf 105014501015590) (lf 68725718556749) (lf 68725718556749)) (node (lf 3391789) (lf 828743699323617300) (lf 3391789) (lf 3391789))) (node (node (lf 14429905047) (lf 13422460952) (lf 14429905047) (lf 14429905047)) (node (lf 35738221977629) (lf 1116992771199762486) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282160193960349040680) (lf 108859436351551) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260771) (lf 990882084149493796) (lf 3260771) (lf 3260771))) (node (node (lf 1826967) (lf 918844285615964188) (lf 1826967) (lf 1826967)) (node (lf 12175256455500821782538) (lf 119860592590926) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8121147479) (lf 747672308961034248) (lf 8121147479) (lf 8121147479)) (node (lf 878301993364799516) (lf 93466273841194) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 11074183301) (lf 1135026965952036954) (lf 11074183301) (lf 11074183301)) (node (lf 92487031319406406267060242) (lf 14362001448) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 135804116164807) (lf 860278798225293332) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658034753) (lf 101162854842380) (lf 8658034753) (lf 8658034753))) (node (node (lf 927820697673220230) (lf 1134992876326060056) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 35737953558569) (lf 1117004865827602478) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 909832139498405930) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 7748542319452104507412) (lf 3359035) (lf 3359035))) (node (node (lf 6107144219) (lf 16643981336) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 12482936890) (lf 1564855) (lf 1564855)) (node (lf 16175161549) (lf 115455701016658) (lf 16175161549) (lf 16175161549)) (node (lf 3277173) (lf 6789167522324991524902) (lf 3277173) (lf 3277173))) (node (node (lf 417827) (lf 136349911810076) (lf 417827) (lf 417827)) (node (lf 5167996941) (lf 136354072559706) (lf 5167996941) (lf 5167996941)) (node (lf 66528306077753) (lf 7969822176946659196936) (lf 66528306077753) (lf 66528306077753)) (node (lf 98966985670700) (lf 97864320352306) (lf 98966985670700) (lf 98966985670700)))) (node (node (node (lf 13356032135) (lf 85771570872336) (lf 13356032135) (lf 13356032135)) (node (lf 33538661834773) (lf 981883680853491756) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564376776) (lf 81371645861908) (lf 14564376776) (lf 14564376776)) (node (lf 3178761) (lf 115456506216460) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 98959536537624) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 7527136372163099492404) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876131) (lf 105015708975160) (lf 1876131) (lf 1876131)) (node (lf 3227973) (lf 7305658340891777351716) (lf 3227973) (lf 3227973))) (node (node (lf 51131384569877) (lf 109961632120860) (lf 51131384569877) (lf 51131384569877)) (node (lf 178127595274244) (lf 136352327729216) (lf 178127595274244) (lf 178127595274244)) (node (lf 16175194343) (lf 738665108095467528) (lf 16175194343) (lf 16175194343)) (node (lf 3539325) (lf 972868784883204134) (lf 3539325) (lf 3539325))) (node (node (lf 30239724216359) (lf 131948911886376) (lf 30239724216359) (lf 30239724216359)) (node (lf 999912930287337614) (lf 909801897895477256) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255135803) (lf 765693303332175884) (lf 8255135803) (lf 8255135803)) (node (lf 13086916654) (lf 972878682367131704) (lf 13086916654) (lf 13086916654))))) (node (node (node (node (lf 1106053) (lf 864793393975787578) (lf 990902976481296458) (lf 1106053)) (node (lf 32438747504683) (lf 109963377033256) (lf 32438747504683) (lf 32438747504683)) (node (lf 1089990970954113218) (lf 97862910623756) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 17249050845) (lf 765703198936973324) (lf 17249050845) (lf 17249050845))) (node (node (lf 5033517067) (lf 900822189719633936) (lf 5033517067) (lf 5033517067)) (node (lf 101167217918116) (lf 1638444) (lf 101167217918116) (lf 101167217918116)) (node (lf 9224371956933029675210) (lf 990882084351082532) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408159) (lf 7748380189865518874644) (lf 3408159) (lf 3408159))) (node (node (lf 85771907383428) (lf 1116992771199516696) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 837769591886659638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 122610311200828) (lf 7047274567) (lf 7047274567)) (node (lf 3424599) (lf 828752495416639524) (lf 3424599) (lf 3424599))) (node (node (lf 86441664369572614215221262) (lf 7084387479601361141788) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 1135019264605585484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727597867123) (lf 6125057697579801018376) (lf 68727597867123) (lf 68727597867123)) (node (lf 10939105304) (lf 909820588183748650) (lf 10939105304) (lf 10939105304)))) (node (node (node (lf 872488965) (lf 13691805772) (lf 872488965) (lf 872488965)) (node (lf 16174817425) (lf 1638440) (lf 16174817425) (lf 16174817425)) (node (lf 6241820693) (lf 118760074313740) (lf 6241820693) (lf 6241820693)) (node (lf 2056383) (lf 93466273333260) (lf 2056383) (lf 2056383))) (node (node (lf 81000834017453136398098442) (lf 85764591550488) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 135801968418983) (lf 837768490630152238) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492372788973043788) (lf 1004418176765280294) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3408175) (lf 8117396136133673811988) (lf 3408175) (lf 3408175))) (node (node (lf 31337759285257) (lf 138551887888408) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311901) (lf 9150666024534118629430) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 1004418179181199434) (lf 1925227) (lf 1925227)) (node (lf 3211625) (lf 8117459195324550135844) (lf 3211625) (lf 3211625))) (node (node (lf 1318945) (lf 1117002669220626460) (lf 1318945) (lf 1318945)) (node (lf 113813212455051) (lf 981902372551442516) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712130791) (lf 6567806576947399835656) (lf 16712130791) (lf 16712130791)) (node (lf 13087506460) (lf 828760194950823986) (lf 13087506460) (lf 13087506460)))) (node (node (node (lf 4764803079) (lf 16644595832) (lf 4764803079) (lf 4764803079)) (node (lf 133603213615283) (lf 16643981352) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191327264458147414166) (lf 1004400583371014164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249050817) (lf 118753161871372) (lf 17249050817) (lf 17249050817))) (node (node (lf 10035172900632860393480) (lf 105557411561496) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136297) (lf 136347495596078) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 1004423674591936554) (lf 1827035) (lf 1827035)) (node (lf 3522875) (lf 945837292588253204) (lf 3522875) (lf 3522875))) (node (node (lf 12550643867) (lf 810733698323644444) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 9298276008120105762874) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980517069) (lf 118760074444888) (lf 16980517069) (lf 16980517069)) (node (lf 3375481) (lf 765703203097755686) (lf 3375481) (lf 3375481))) (node (node (lf 1466531) (lf 3087368232) (lf 1466531) (lf 1466531)) (node (lf 6241755149) (lf 9298276037806919712880) (lf 6241755149) (lf 6241755149)) (node (lf 113643749955258445145505848) (lf 945830694041911304) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 113262784528428) (lf 990893079265771576) (lf 113262784528428) (lf 113262784528428)))) (node (node (node (lf 22541666230281) (lf 837748699420753936) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412501) (lf 12214255660) (lf 64324987412501) (lf 64324987412501)) (node (lf 16644776136) (lf 765702102982148132) (lf 16644776136) (lf 16644776136)) (node (lf 3244301) (lf 7785480204) (lf 3244301) (lf 3244301))) (node (node (lf 14161436819) (lf 131948911902744) (lf 14161436819) (lf 14161436819)) (node (lf 105565532897460) (lf 1080973873812209716) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892515) (lf 1004418177973239864) (lf 1892515) (lf 1892515)) (node (lf 3162439) (lf 747687705881919524) (lf 3162439) (lf 3162439))) (node (node (lf 85837127663781805736280076) (lf 1116978477548273692) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468229559387799623) (lf 13691846732) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1080995317913796814) (lf 828737101985054728) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3441023) (lf 891803992664358950) (lf 3441023) (lf 3441023))) (node (node (lf 100066766635142) (lf 13422149672) (lf 100066766635142) (lf 100066766635142)) (node (lf 7583948877) (lf 990866691188293640) (lf 7583948877) (lf 7583948877)) (node (lf 16980598971) (lf 945837291111350284) (lf 16980598971) (lf 16980598971)) (node (lf 837768497676632116) (lf 972886377069330492) (lf 837768497676632116) (lf 837768497676632116))))) (node (node (node (node (lf 1597573) (lf 1135009371618508858) (lf 990907374527807570) (lf 1597573)) (node (lf 1053944578863022218) (lf 109963645501480) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056095482002) (lf 12818284556) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056863) (lf 909818389160312844) (lf 1056863) (lf 1056863))) (node (node (lf 13624369291) (lf 109960827142160) (lf 13624369291) (lf 13624369291)) (node (lf 101167217803412) (lf 112155823800364) (lf 101167217803412) (lf 101167217803412)) (node (lf 9224371956382669815962) (lf 122606553202724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178789) (lf 765693304540315668) (lf 3178789) (lf 3178789))) (node (node (lf 1237015) (lf 1080966172666970136) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 9150449851752004452406) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911015) (lf 7785406524) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 7969822192339821985828) (lf 3359067) (lf 3359067))) (node (node (lf 1564833) (lf 9150422815860589019164) (lf 1564833) (lf 1564833)) (node (lf 13490503816) (lf 136353133035596) (lf 13490503816) (lf 13490503816)) (node (lf 66528305913909) (lf 738665109706276872) (lf 66528305913909) (lf 66528305913909)) (node (lf 13086916632) (lf 93466273480746) (lf 13086916632) (lf 13086916632)))) (node (node (node (lf 1409392645) (lf 117660831105108) (lf 1409392645) (lf 1409392645)) (node (lf 16107700368) (lf 13690830888) (lf 16107700368) (lf 16107700368)) (node (lf 103367511432038939215151126) (lf 122610311200780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1958111) (lf 97864319909900) (lf 1958111) (lf 1958111))) (node (node (lf 3154255887) (lf 864776894657298456) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925142) (lf 98961684070446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 105014501376038) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162419) (lf 909808493555843092) (lf 3162419) (lf 3162419))) (node (node (lf 84626873552489231146975240) (lf 1117004865827602456) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570745373) (lf 105565599039546) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925323) (lf 111057654505546) (lf 1925323) (lf 1925323)) (node (lf 3285391) (lf 945846088681275428) (lf 3285391) (lf 3285391))) (node (node (lf 2214797329) (lf 7896125283639350624284) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478226456770) (lf 16107044948) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880247) (lf 7969759126551875895304) (lf 16577880247) (lf 16577880247)) (node (lf 1135014318951071772) (lf 97863514685490) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 9597689991) (lf 79167521751056) (lf 9597689991) (lf 9597689991)) (node (lf 8929061900174174208146) (lf 98959536537644) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777753) (lf 909808494965243924) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 108858631045132) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 136347495235608) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 6863008549512073887796) (lf 66524816023605) (lf 66524816023605)) (node (lf 942183) (lf 122607492366386) (lf 942183) (lf 942183)) (node (lf 3375425) (lf 972858891157831700) (lf 3375425) (lf 3375425))) (node (node (lf 12550627467) (lf 109961632088092) (lf 12550627467) (lf 12550627467)) (node (lf 17248559289) (lf 1135017070146060352) (lf 17248559289) (lf 17248559289)) (node (lf 138554573144268) (lf 122610042962008) (lf 138554573144268) (lf 138554573144268)) (node (lf 3539321) (lf 828753594928267302) (lf 3539321) (lf 3539321))) (node (node (lf 88255274414891845003001860) (lf 105557411594280) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1695823) (lf 122604673400840) (lf 1695823) (lf 1695823)) (node (lf 140754200477880) (lf 74774575808520) (lf 140754200477880) (lf 140754200477880)) (node (lf 119857706909740) (lf 7969885253729721565240) (lf 119857706909740) (lf 119857706909740)))) (node (node (node (lf 110510650499207) (lf 981863889644093456) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339638464533) (lf 102260219002924) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961242) (lf 90164181827620) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178773) (lf 6789140490831622602772) (lf 3178773) (lf 3178773))) (node (node (lf 46731190542357) (lf 109963242799128) (lf 46731190542357) (lf 46731190542357)) (node (lf 136352328261812) (lf 9298077846437966217268) (lf 136352328261812) (lf 136352328261812)) (node (lf 1990851) (lf 122607895380024) (lf 1990851) (lf 1990851)) (node (lf 3293511) (lf 7453250307880231714852) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489084564) (lf 6715425576528734748700) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118211393167559) (lf 1638484) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105585) (lf 990866690986311688) (lf 2105585) (lf 2105585)) (node (lf 89619861667856) (lf 990883184466690086) (lf 89619861667856) (lf 89619861667856))) (node (node (lf 1035927981061849222) (lf 837768490630152232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 184725470298188) (lf 122604674252808) (lf 184725470298188) (lf 184725470298188)) (node (lf 16846250171) (lf 747687700647411724) (lf 16846250171) (lf 16846250171)) (node (lf 981883685752750132) (lf 115456506216508) (lf 981883685752750132) (lf 981883685752750132))))) (node (node (node (node (lf 1597575) (lf 13087801408) (lf 120954064535644) (lf 1597575)) (node (lf 33538124898317) (lf 12885426216) (lf 33538124898317) (lf 33538124898317)) (node (lf 7852433491) (lf 108858027065356) (lf 7852433491) (lf 7852433491)) (node (lf 2105595) (lf 91267250044940) (lf 2105595) (lf 2105595))) (node (node (lf 24740957921293) (lf 918813494458548240) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407757334) (lf 688172) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294557) (lf 860285396503117862) (lf 51133398294557) (lf 51133398294557)) (node (lf 3309861) (lf 765693308298412052) (lf 3309861) (lf 3309861))) (node (node (lf 12282159251) (lf 12885426200) (lf 12282159251) (lf 12282159251)) (node (lf 33539064438813) (lf 1117002670965456950) (lf 33539064438813) (lf 33539064438813)) (node (lf 1108016365720617126) (lf 1004421477447696454) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539291) (lf 891802890870947876) (lf 3539291) (lf 3539291))) (node (node (lf 1564827) (lf 864776895999770652) (lf 1564827) (lf 1564827)) (node (lf 50033081294923) (lf 963883575726997582) (lf 50033081294923) (lf 50033081294923)) (node (lf 112434528969722038816768052) (lf 738665113464373256) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 89620666974236) (lf 909820591002435626) (lf 89620666974236) (lf 89620666974236)))) (node (node (node (lf 172037) (lf 981902379597906006) (lf 172037) (lf 172037)) (node (lf 63225878470707) (lf 119852807913512) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441748119) (lf 12818743308) (lf 119311441748119) (lf 119311441748119)) (node (lf 8658067577) (lf 945857082320945164) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731956871) (lf 85767544340504) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558581) (lf 112163608428590) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553297944732) (lf 1004400584847409194) (lf 138553297944732) (lf 138553297944732)) (node (lf 3359031) (lf 81370840268820) (lf 3359031) (lf 3359031))) (node (node (lf 84628054252200188107210760) (lf 136347495596056) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516151) (lf 981894682412531770) (lf 516151) (lf 516151)) (node (lf 16846250187) (lf 122609103437898) (lf 16846250187) (lf 16846250187)) (node (lf 3482023) (lf 972867687250853924) (lf 3482023) (lf 3482023))) (node (node (lf 12953329809) (lf 1116978477548601372) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 131955757547606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150697582724241866934) (lf 801715504489578504) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 10939433000) (lf 7969939293626715226162) (lf 10939433000) (lf 10939433000)))) (node (node (node (lf 11208351879) (lf 702640709391581200) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579237) (lf 918833285130780716) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426865689) (lf 990873288258060308) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293443) (lf 111057654333452) (lf 3293443) (lf 3293443))) (node (node (lf 10134659219) (lf 13422133272) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 819754093865517108) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892581) (lf 122607492726834) (lf 1892581) (lf 1892581)) (node (lf 3522881) (lf 6272640672762163413028) (lf 3522881) (lf 3522881))) (node (node (lf 1286173) (lf 10469310492) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 9298077853035035983936) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 122610311397468) (lf 7584211023) (lf 7584211023)) (node (lf 3391869) (lf 8117396146029278461990) (lf 3391869) (lf 3391869))) (node (node (lf 125355399856260) (lf 5637505064) (lf 125355399856260) (lf 125355399856260)) (node (lf 61028197556295) (lf 1004400582565707784) (lf 61028197556295) (lf 61028197556295)) (node (lf 140754200232120) (lf 990866691792273416) (lf 140754200232120) (lf 140754200232120)) (node (lf 136350381572140) (lf 7969939296925250109496) (lf 136350381572140) (lf 136350381572140)))) (node (node (node (lf 900799099506311300) (lf 109960826814480) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325524299813) (lf 918839882200645676) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733439131) (lf 1004411579561197604) (lf 121510733439131) (lf 121510733439131)) (node (lf 3375385) (lf 7748371182666264117268) (lf 3375385) (lf 3375385))) (node (node (lf 83418980732527781374738436) (lf 12080021528) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550600218) (lf 12080283700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 122608834625596) (lf 7852597349) (lf 7852597349)) (node (lf 3178833) (lf 765702103586127908) (lf 3178833) (lf 3178833))) (node (node (lf 120957017759892) (lf 810733700471226396) (lf 120957017759892) (lf 120957017759892)) (node (lf 118210990497927) (lf 16644636792) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255332403) (lf 6124985639985762959368) (lf 8255332403) (lf 8255332403)) (node (lf 878301992559493136) (lf 801734199945347114) (lf 878301992559493136) (lf 878301992559493136))) (node (node (lf 31338833174537) (lf 927840484519739432) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728595) (lf 105014366601228) (lf 1728595) (lf 1728595)) (node (lf 68727329235005) (lf 90163980304396) (lf 68727329235005) (lf 68727329235005)) (node (lf 864791194952532022) (lf 120953259130940) (lf 864791194952532022) (lf 864791194952532022)))))) (node (node (node (node (node (lf 90119) (lf 12215148598) (lf 8117513259410799607882) (lf 90119)) (node (lf 57727112224777) (lf 1080962874132037672) (lf 57727112224777) (lf 57727112224777)) (node (lf 12470512453668838203410) (lf 105014769303564) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 14020088513050675216444) (lf 990882084149297164) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2885787659) (lf 7527082309176361648144) (lf 2885787659) (lf 2885787659)) (node (lf 99517816152213) (lf 113263120072748) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410684874907) (lf 972882533879054372) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 6272640663966070390804) (lf 3490077) (lf 3490077))) (node (node (lf 99516339626131) (lf 918834384642424856) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126004372998078634) (lf 131953475846196) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 827429) (lf 118753161895996) (lf 827429) (lf 827429)) (node (lf 3293523) (lf 8117369123332002562084) (lf 3293523) (lf 3293523))) (node (node (lf 778263) (lf 900819991501651996) (lf 778263) (lf 778263)) (node (lf 7896134315035445444742) (lf 963882476215369804) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846315699) (lf 8117233999950018412552) (lf 16846315699) (lf 16846315699)) (node (lf 10939924496) (lf 828755796904312874) (lf 10939924496) (lf 10939924496)))) (node (node (node (lf 1597587) (lf 131954818703472) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594852390) (lf 13422460968) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5973385237) (lf 115461539381260) (lf 5973385237) (lf 5973385237)) (node (lf 2056439) (lf 972870983906312204) (lf 2056439) (lf 2056439))) (node (node (lf 80999653353768227677749252) (lf 9150566924451595370512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135802102669479) (lf 16643981356) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995575837) (lf 122606687060006) (lf 51132995575837) (lf 51132995575837)) (node (lf 3457325) (lf 7305739396888977145876) (lf 3457325) (lf 3457325))) (node (node (lf 963870385950048390) (lf 1638424) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311925) (lf 119858981978166) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282196222757368004648) (lf 108859436556358) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309923) (lf 90166933291044) (lf 3309923) (lf 3309923))) (node (node (lf 1564815) (lf 109961632448540) (lf 1564815) (lf 1564815)) (node (lf 12175328513094859710474) (lf 136353267253326) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 8121147447) (lf 7969741112153366380552) (lf 8121147447) (lf 8121147447)) (node (lf 837759151358033948) (lf 828760191998033970) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 90169886703749) (lf 16107462768) (lf 90169886703749) (lf 90169886703749)) (node (lf 102816619602099) (lf 1135024762163740712) (lf 102816619602099) (lf 102816619602099)) (node (lf 118211661586583) (lf 1004393986301149204) (lf 118211661586583) (lf 118211661586583)) (node (lf 8657969217) (lf 108856349261836) (lf 8657969217) (lf 8657969217))) (node (node (lf 1187857) (lf 2953117720) (lf 1187857) (lf 1187857)) (node (lf 35737953558553) (lf 13825065006) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 1004413778987139114) (lf 778331) (lf 778331)) (node (lf 3391803) (lf 909808496374530068) (lf 3391803) (lf 3391803))) (node (node (lf 6107389979) (lf 16912449560) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 119859250413626) (lf 1581121) (lf 1581121)) (node (lf 16980467917) (lf 122609640210514) (lf 16980467917) (lf 16980467917)) (node (lf 3309941) (lf 765703200144965670) (lf 3309941) (lf 3309941))) (node (node (lf 1351843) (lf 138548935098396) (lf 1351843) (lf 1351843)) (node (lf 5167996941) (lf 138553095848026) (lf 5167996941) (lf 5167996941)) (node (lf 66528305946681) (lf 828737105206640648) (lf 66528305946681) (lf 66528305946681)) (node (lf 100066497314860) (lf 891813885987225656) (lf 100066497314860) (lf 100066497314860)))) (node (node (node (lf 1122313) (lf 9150287701274697891856) (lf 1122313) (lf 1122313)) (node (lf 64325524299827) (lf 12080021548) (lf 64325524299827) (lf 64325524299827)) (node (lf 16644776150) (lf 122605479559188) (lf 16644776150) (lf 16644776150)) (node (lf 3211529) (lf 990910671452045324) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 102258474074136) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297269) (lf 864790090139303988) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925351) (lf 122607895019576) (lf 1925351) (lf 1925351)) (node (lf 3260741) (lf 7969741127546529169444) (lf 3260741) (lf 3260741))) (node (node (lf 51131384569869) (lf 918820090991181852) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459221260487196676) (lf 138551351017536) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16175194319) (lf 747672307484426248) (lf 16175194319) (lf 16175194319)) (node (lf 3359103) (lf 990883183661121574) (lf 3359103) (lf 3359103))) (node (node (lf 30239724199943) (lf 136347495268392) (lf 30239724199943) (lf 30239724199943)) (node (lf 1071978770998050958) (lf 1004413776705437704) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980599027) (lf 801722100888010764) (lf 16980599027) (lf 16980599027)) (node (lf 1335342) (lf 990893080071340088) (lf 1335342) (lf 1335342))))) (node (node (node (node (lf 1138821) (lf 918841538850160698) (lf 8117540285406610391122) (lf 1138821)) (node (lf 102266058326154) (lf 918834384642424872) (lf 102266058326154) (lf 102266058326154)) (node (lf 981902380672499858) (lf 122607492284428) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140754468946140) (lf 801731996492808204) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 11476787339) (lf 900825488254566416) (lf 11476787339) (lf 11476787339)) (node (lf 101167217918100) (lf 131954818023468) (lf 101167217918100) (lf 101167217918100)) (node (lf 8191345281055680184474) (lf 1004423674189283364) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440927) (lf 7969741118750436147220) (lf 3440927) (lf 3440927))) (node (node (lf 98966516703378) (lf 109963645501464) (lf 98966516703378) (lf 98966516703378)) (node (lf 35738222026805) (lf 900825490804703286) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047274535) (lf 12818645052) (lf 7047274535) (lf 7047274535)) (node (lf 3490135) (lf 7305739405685070168100) (lf 3490135) (lf 3490135))) (node (node (lf 1319067) (lf 900822190524940316) (lf 1319067) (lf 1319067)) (node (lf 119310502125705) (lf 8043744298613848326220) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727597867109) (lf 6272631650169745866760) (lf 68727597867109) (lf 68727597867109)) (node (lf 98966985670680) (lf 972870983906459690) (lf 98966985670680) (lf 98966985670680)))) (node (node (node (lf 1409359877) (lf 1135019269370642508) (lf 1409359877) (lf 1409359877)) (node (lf 1573008) (lf 131954818023464) (lf 1573008) (lf 1573008)) (node (lf 7852433429) (lf 118753631862796) (lf 7852433429) (lf 7852433429)) (node (lf 2023663) (lf 828760191729549324) (lf 2023663) (lf 2023663))) (node (node (lf 81000834017453136196747268) (lf 85764859985944) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135801968418967) (lf 864790088797028398) (lf 135801968418967) (lf 135801968418967)) (node (lf 12839352759550854397980) (lf 972868785353195558) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3440943) (lf 828743702276407316) (lf 3440943) (lf 3440943))) (node (node (lf 48929945329673) (lf 112155823800344) (lf 48929945329673) (lf 48929945329673)) (node (lf 33538661785629) (lf 900825491073138746) (lf 33538661785629) (lf 33538661785629)) (node (lf 7181262891) (lf 972888576562495562) (lf 7181262891) (lf 7181262891)) (node (lf 3260777) (lf 7969903257133114802212) (lf 3260777) (lf 3260777))) (node (node (lf 2214830105) (lf 1135017067730141212) (lf 2214830105) (lf 2214830105)) (node (lf 120410282221707) (lf 14362001492) (lf 120410282221707) (lf 120410282221707)) (node (lf 16712130775) (lf 6789167505832317108232) (lf 16712130775) (lf 16712130775)) (node (lf 1080953531236483100) (lf 828760195756130354) (lf 1080953531236483100) (lf 1080953531236483100)))) (node (node (node (lf 2617368583) (lf 16912769148) (lf 2617368583) (lf 2617368583)) (node (lf 6863008549520194945170) (lf 16912449576) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 1004403881905946644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249018097) (lf 120952453562380) (lf 17249018097) (lf 17249018097))) (node (node (lf 9731956873) (lf 13422100504) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136281) (lf 14630469678) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 105014769811498) (lf 1827031) (lf 1827031)) (node (lf 3277117) (lf 945837293393559572) (lf 3277117) (lf 3277117))) (node (node (lf 14698127515) (lf 819740897712603164) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 918844288031883328) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16980418765) (lf 118754235899992) (lf 16980418765) (lf 16980418765)) (node (lf 3424633) (lf 6789203551122010554406) (lf 3424633) (lf 3424633))) (node (node (lf 1351717) (lf 98959536521256) (lf 1351717) (lf 1351717)) (node (lf 6241755149) (lf 12818571276) (lf 6241755149) (lf 6241755149)) (node (lf 136905775325369) (lf 972852292208787464) (lf 136905775325369) (lf 136905775325369)) (node (lf 13086916652) (lf 101162049568824) (lf 13086916652) (lf 13086916652)))) (node (node (node (lf 9740061023700435124228) (lf 109960826781712) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538930286629) (lf 1116992771199516716) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794139) (lf 1004396186398179364) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 6125057704176870785044) (lf 3293453) (lf 3293453))) (node (node (lf 7748434236364146507923) (lf 819754091852234776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780468) (lf 1135017069340753972) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990891) (lf 972882535221231672) (lf 1990891) (lf 1990891)) (node (lf 3211591) (lf 6789167521225479897124) (lf 3211591) (lf 3211591))) (node (node (lf 121506572230805) (lf 109961632137244) (lf 121506572230805) (lf 121506572230805)) (node (lf 1468220762757849094) (lf 1117004871196672076) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1974385) (lf 74770817318920) (lf 1974385) (lf 1974385)) (node (lf 3473791) (lf 909818391173873702) (lf 3473791) (lf 3473791))) (node (node (lf 126456052375714) (lf 376872) (lf 126456052375714) (lf 126456052375714)) (node (lf 5302231057) (lf 1004423672310235144) (lf 5302231057) (lf 5302231057)) (node (lf 16846315739) (lf 972858889278226444) (lf 16846315739) (lf 16846315739)) (node (lf 107214463991860) (lf 990902974870536252) (lf 107214463991860) (lf 107214463991860))))) (node (node (node (node (lf 1138823) (lf 918839888039215168) (lf 115456506396754) (lf 1138823)) (node (lf 1053944578863022218) (lf 12482723880) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5973385299) (lf 6375833612) (lf 5973385299) (lf 5973385299)) (node (lf 974943) (lf 945847186716147724) (lf 974943) (lf 974943))) (node (node (lf 13624500363) (lf 13422952464) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 13690830892) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 90167738884132) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 7453250299084138692628) (lf 3195173) (lf 3195173))) (node (node (lf 3691192343) (lf 109964048203800) (lf 3691192343) (lf 3691192343)) (node (lf 33539064504365) (lf 918844287360794678) (lf 33539064504365) (lf 33539064504365)) (node (lf 16577781959) (lf 14966227004) (lf 16577781959) (lf 16577781959)) (node (lf 3391835) (lf 8117396144929766834212) (lf 3391835) (lf 3391835))) (node (node (lf 1826977) (lf 9297996768450533867548) (lf 1826977) (lf 1826977)) (node (lf 118760746303624) (lf 138552156323916) (lf 118760746303624) (lf 118760746303624)) (node (lf 68727329300565) (lf 7969732104954111623176) (lf 68727329300565) (lf 68727329300565)) (node (lf 1335320) (lf 7969885246033140170794) (lf 1335320) (lf 1335320)))) (node (node (node (lf 2483134469) (lf 1335380) (lf 2483134469) (lf 2483134469)) (node (lf 16107700368) (lf 1117004865827602472) (lf 16107700368) (lf 16107700368)) (node (lf 103367511432038939215052822) (lf 12818645004) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1958079) (lf 101159096745996) (lf 1958079) (lf 1958079))) (node (node (lf 5301739535) (lf 109961631989784) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651826838) (lf 109963377033262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053652125) (lf 122606687420454) (lf 139103053652125) (lf 139103053652125)) (node (lf 3277107) (lf 945837291111677972) (lf 3277107) (lf 3277107))) (node (node (lf 84628054144109948558278664) (lf 113255335444504) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 95509714830349899516968988) (lf 9150449853951027707962) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1925291) (lf 122609103339594) (lf 1925291) (lf 1925291)) (node (lf 3375473) (lf 945846089486581796) (lf 3375473) (lf 3375473))) (node (node (lf 4362346521) (lf 112160655638556) (lf 4362346521) (lf 4362346521)) (node (lf 8043708269824413548682) (lf 16643981396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577781975) (lf 765686710423339016) (lf 16577781975) (lf 16577781975)) (node (lf 107214597963816) (lf 97864319991858) (lf 107214597963816) (lf 107214597963816)))) (node (node (node (lf 10134560903) (lf 810727101253746704) (lf 10134560903) (lf 10134560903)) (node (lf 8929061901273685835922) (lf 13422149676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882133) (lf 1004413777510744084) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 945866977925742604) (lf 3187075) (lf 3187075))) (node (node (lf 3422724115) (lf 138546786926616) (lf 3422724115) (lf 3422724115)) (node (lf 31339638497305) (lf 7084369478396991160372) (lf 31339638497305) (lf 31339638497305)) (node (lf 942187) (lf 1004411580500721714) (lf 942187) (lf 942187)) (node (lf 3408193) (lf 990873288862040084) (lf 3408193) (lf 3408193))) (node (node (lf 14698111115) (lf 918820090991149084) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231119008) (lf 918839882737614912) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 138554170441932) (lf 120953259155548) (lf 138554170441932) (lf 138554170441932)) (node (lf 3187075) (lf 7305739406784581795878) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044026257412) (lf 13422133288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302214727) (lf 1004384089891045384) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315055288) (lf 8117513223126915891208) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 119859854393388) (lf 891813889074315320) (lf 119859854393388) (lf 119859854393388)))) (node (node (node (lf 110510650499205) (lf 9664004112) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325255864357) (lf 12482723884) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357895706) (lf 105014366797860) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277077) (lf 738671706776043540) (lf 3277077) (lf 3277077))) (node (node (lf 46732801155093) (lf 918833285130780696) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 8043708256622689763380) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 122607895478328) (lf 1990819) (lf 1990819)) (node (lf 3162443) (lf 7748398213060121411620) (lf 3162443) (lf 3162443))) (node (node (lf 990879889489084564) (lf 6862999529118679597084) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127007486189767) (lf 14362935382) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990771) (lf 74773770108936) (lf 1990771) (lf 1990771)) (node (lf 89619861700624) (lf 91267250585638) (lf 89619861700624) (lf 89619861700624))) (node (node (lf 31338833174565) (lf 864790088797028392) (lf 31338833174565) (lf 31338833174565)) (node (lf 184723188580368) (lf 105013292728332) (lf 184723188580368) (lf 184723188580368)) (node (lf 16846119099) (lf 765702099425329164) (lf 16846119099) (lf 16846119099)) (node (lf 12080930868) (lf 990910671452045372) (lf 12080930868) (lf 12080930868))))) (node (node (node (node (lf 1204363) (lf 1135012670153392192) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 1116998268757737512) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704933397) (lf 122608834625548) (lf 5704933397) (lf 5704933397)) (node (lf 2105591) (lf 828755793682972684) (lf 2105591) (lf 2105591))) (node (node (lf 42333143965709) (lf 112159850332176) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107957927) (lf 138546787287084) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605901) (lf 1004400584578973734) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326245) (lf 6789203541226405904404) (lf 3326245) (lf 3326245))) (node (node (lf 14429642899) (lf 1116998268757737496) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860077) (lf 112162400469046) (lf 68723570860077) (lf 68723570860077)) (node (lf 66527500738601) (lf 990900776048754758) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277149) (lf 909817289648865316) (lf 3277149) (lf 3277149))) (node (node (lf 1826971) (lf 105563585773596) (lf 1826971) (lf 1826971)) (node (lf 58829174317131) (lf 13825114190) (lf 58829174317131) (lf 58829174317131)) (node (lf 112434676543674628493180980) (lf 6272640657369000624136) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 89620667007004) (lf 945849387216158762) (lf 89620667007004) (lf 89620667007004)))) (node (node (node (lf 303109) (lf 14362894422) (lf 303109) (lf 303109)) (node (lf 92487031319406406334308386) (lf 688168) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804250415303) (lf 7785406476) (lf 135804250415303) (lf 135804250415303)) (node (lf 8658067569) (lf 972878680487821324) (lf 8658067569) (lf 8658067569))) (node (node (lf 13892722831) (lf 981870486713761816) (lf 13892722831) (lf 13892722831)) (node (lf 31339772813353) (lf 1638446) (lf 31339772813353) (lf 31339772813353)) (node (lf 1135028616763637916) (lf 860288695306485802) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3424567) (lf 81371645575188) (lf 3424567) (lf 3424567))) (node (node (lf 84628054252200188107194376) (lf 14362001432) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516143) (lf 13423296570) (lf 516143) (lf 516143)) (node (lf 16846250155) (lf 1004421478253002834) (lf 16846250155) (lf 16846250155)) (node (lf 3506545) (lf 990882084955062308) (lf 3506545) (lf 3506545))) (node (node (lf 303139) (lf 1134992876326518812) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 136353804124246) (lf 1679437) (lf 1679437)) (node (lf 2039929) (lf 801715507442368520) (lf 2039929) (lf 2039929)) (node (lf 1335336) (lf 972875383026942002) (lf 1335336) (lf 1335336)))) (node (node (node (lf 13355835527) (lf 6641530507245635469328) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579221) (lf 927840484519739436) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549304248486510676) (lf 1004423673115541524) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3318163) (lf 111058459639820) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 5637505048) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023593) (lf 100067638165556) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 105015306780722) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 6567788577942053109796) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 1116978477548240924) (lf 15944730714125) (lf 15944730714125)) (node (lf 178127595274316) (lf 12885590080) (lf 178127595274316) (lf 178127595274316)) (node (lf 7584210991) (lf 7785480287) (lf 7584210991) (lf 7584210991)) (node (lf 3416479) (lf 828753597881057318) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682161262724) (lf 117653515894824) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 131405532717255) (lf 1004403881100640264) (lf 131405532717255) (lf 131405532717255)) (node (lf 2056315) (lf 990866692597579784) (lf 2056315) (lf 2056315)) (node (lf 107214597963822) (lf 945857084602859576) (lf 107214597963822) (lf 107214597963822)))) (node (node (node (lf 109960357789828) (lf 79170474704912) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325524299797) (lf 105558753935404) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139083) (lf 909817291058266148) (lf 138003542139083) (lf 138003542139083)) (node (lf 3408153) (lf 7969732111551181389844) (lf 3408153) (lf 3408153))) (node (node (lf 83418980840616371656237074) (lf 1080962874132037656) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 102816351084699) (lf 1080962874132299828) (lf 102816351084699) (lf 102816351084699)) (node (lf 860261) (lf 111057050353724) (lf 860261) (lf 860261)) (node (lf 3211601) (lf 765702104391434276) (lf 3211601) (lf 3211601))) (node (node (lf 270359) (lf 7896017197248293535772) (lf 270359) (lf 270359)) (node (lf 127007083520135) (lf 16913072252) (lf 127007083520135) (lf 127007083520135)) (node (lf 7718199347) (lf 6272559592575707807752) (lf 7718199347) (lf 7718199347)) (node (lf 109960826740752) (lf 828755793951522858) (lf 109960826740752) (lf 109960826740752))) (node (node (lf 57728185999399) (lf 98961684070440) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033618231379) (lf 90166329114636) (lf 50033618231379) (lf 50033618231379)) (node (lf 14020102025499227619420) (lf 891802890870751244) (lf 14020102025499227619420) (lf 14020102025499227619420)) (node (lf 109964250497078) (lf 120954064437308) (lf 109964250497078) (lf 109964250497078)))))))
set_option maxRecDepth 524288 in
private def p29021 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42e67478f6502c23862505c45d08ae24fa2b1c5650ac613e23a7c7510e9d240e4818a0b119a0b244654a0b85c20b3c505490385c60b3416f89029b0f374c6bb81611b1135d685c8d7502ca059c6b14d759b0e05846ba50b99b0635bc0b18dd0a16f016485ac04100f142ce35a86e0a15b3b6420f9014962b00f40808a799bbe0d92208c5890821268658a90ac92db29e44d08995062225b27b8ce91083e3dc2858cc67083e35227facebf083e3fd2208c0ed08212cde1ad854109f129e659b8a83062629e2184c34306112c5658a82dd058e284a58aca1f05962c52857cda51afa05846b350ad921a2354162891ea157038c20950a9802a007403c50a7a13a07ca852c041021a428e00c8078a143133c23341f380b207ca84fc4cd099e103284ec5190a2a18e2120c1c504812cde18e8329166d426e1ae80e3082142662f683089d03426473e841b1d014266216841f1e65415e3259056a12f19341ab509586ba1042849c905058a245a848c50903b9423e286804d0a4e01c4334c7310e4219a2812c6330c624092846c04100fd048615b812100fd42260dc84b721110c2e1a1830aa1170d0c2f6830aa11305340bc42158a82025c10a4a8589fe149a4d2c891134a0274542508788b62df2455c8ab026604bc6f448ab9c7e04b46f748a789fe0d92433c8a710ce128c45550858c4e18742ed46e98e421ba233cc7210cf10f3e1e781632096414c6efc6eb0cf71b4c33d4dd79bae10746ef508389ce13a42fc508189be13842fc502f8a3640ba83fc55f067e02d4114507d8c820d3283dd0650c9218e283cc35909a2133c1c646b58eae1ad283bc1c7051201140ef5075817e034a839c0ed08290a6e19e829a8caf195c371507180660d8a0f8c1c900ca07c2837c29f205d0ede0a7814b076d41b62678559005205240d5506b8daa1aae3b486aaa0d306540d380d28d0b1d7c34250658bd2179c27c505d8a7215b282dc1c903e140be0e4902e8beb0d0c2fa90578ac618e282ac4cd068617dc31c417d8b1203b4129417b82f6063c0be505384da10bc06b810296230b741658b10a0a314040ea4fd98a22014c1b94fd583a6199e037865f8d2e195e3ac8666880f3f8c2038dc50a123c5410381bf00663f9427d8fd5080e371401986571fb213ec34e865f0dd20d8c1e38e3e8ddb06fc34a86e10e5607541b285950a4d17762f686388bb3177430f85d88caf195c7f286ed0dd2197c34e8509080e37147f284fb1e2a06fc1038fd4a09f1c243b4867c9fc30f2c71f46ed89f6138c26f836306ca0efc215841d20ba0eea32bc4071b8a3f9427d801f1c7e00b4828904f06ca1bb432b8fe0a0a3101c6e28e3f005a025c7c2905709f61ba432f869d0a123c54826c20703a53aae81d86e08ddb0f3c71f44079c7e0f2c203465789c6138420e9052880f38fc27d8407209e1ba432f869d0a123c54826801720a2074c10f8fca880f3f9437685091e2a101c27284e3050209ac7558fab008203840144407a0aa0efc7f284e309be416c34a86570e0641940208e3f1d560f1c1e7842f1fb23f8420383baa0cb416c34e865f0dd2142478a803f0dda3f9427d84e509c600a48328eab20cf10bc1b250658d3a197c3748fe509f6038c7ee841d06c9416e2848f15007e06fc37684fb20b541562848f15007e06fc3768fe509f641540208eab0502412c374865f0d3a416e82881d4a0ab142478a803f037e1bb47f284fb09ca138c01490550dd2197c34e905103aa0a04135905b1d55418e0df827d0432075a82dc0e11f55415682583671d5610740718fdca09b142401f8f148ddb4134376905b20a941862b78232a0b701647ad81c11fca13ec0fd8fd5a0b60752376c05b1faa012400c869d0cbe1ba434a86570dda14347f284fb09c613841b98365086210742088fdca0bf139426f8212a0a3139426e81fb20a141767f084791fb9196e32d87450b3d416e13e8fcaa0b316ec09282b4a0af086c82ac5091e29414e7ee847908251bde37b87570dc141460f88f5aa09f0d8c826c0391c7d412e281803d085e0d9a824c5870bee0952823c42101b2040a822c5050502075a237c5bb024a113a203c46f08f23f742bc80d9080d19de39a86768e9b04f42e681138d061c8c3a9410f867a045c2d3829d0b9a1af43b4874c8107044c008810e8103020c0068080a0830d6c820504381ba042a820c541012e0ee281fc5f5060d037606f80dd03551a8e22485bc87cf13441f346638cc61a8a37ac7210de940f63ab86f6a077195c37650398dde1be2382c65b0e091cb628683708cb3196439646b78cb61ada377c6590ddd07660e3828903b140de0e381d883bb071c0ee46a18eae1a820f0c1c703c140d628785268ab3047c09180288aab156426f8554a067048408e8028a06317ac0a78490a05f01940f9502d899a0ea41f34189831206142f182fd0c0a40ae36287690eb50d3e19c834ea0530a14070825296670c5c59950278296053c1dd502582de05c40d54fe98326066c0bc425d9fd209f478b41d3837e074a12dc25b204a40a4794825d1f6d096e813827304b609bc785502984c209dc7815025a04a409e813826704fa3c02813cf1b04c63eba812cf0d1f4e09ac7e8502387da2dc2810c41708463b2a80fc42706c135ee80f8d7b005a00c46f04d7ba03e35ec01b8d62a03f00bc01a803b1ac9) (q (ReplayFast.packedGroup 6 0x2dda0b2c16502ce37ba8bec12508a545ee2d285caa2f305240b9517781d6039c0d55175808204328b9c343029a06aa1bcc0c30ace0de28b8c14d0615449e1098569224d45be1439110a2db09648ad825aa2d714dc1095169829a42628b3c6d506a145960cd90d306151b0e08d85a9031a1b0c14d5163809607aa8b0c5e10c09457e34186c2a29b45340b549c5938a12ac5ca515d8c4e412415a515b81c2093a8acc12508a106261068188a2af0d741ad848ea2ab452c09e515382a606aa8a8c19b07cd453e344816ca29b1a1c36550f38286178c879816ca2971a043455149828a11d28a3c19b0925451601c914386c64506055913f8ce21baa89ec6590dc544ee0bd8fe902f2034c0208075223944e605f856706ea0fa287ed0fd06a144de06e8110a22b0d0c88a51358082229c014513386ea0f8a898cffb085e3ae2897c041225b229c03c512b8d0244a636c8350a24f15041f350e58bd64392892c0410221417e81b81db001e417a1bcc37907d105a607a8168a2470d3c0b686870db5448687f8364a23f160c2de42fd82860bf288ec149029600a217ec32105f9446e08b813ca233053484551178b6618e288ac5f10612444e2c18638845315841145111808a0782887c527221b196434b510b8c520c2a884c14305fb178c17e51078a6e4382882c641069e440e30287450dad440610682fca1ff1a7c37544778bca0e7423b50fda0c604f287dc5f7092943e607a8138a1ef16a408d8436a1eb1a1434650f38c0a1a263448764a1e3016482d50ef823204f2876c50903b543ae0a78492a1d3066c06950e78bc211da872c3a90925061639b86ab0d8a061411441898bc618140c4875b0d5608a2871c1590bee124a85fc37507c942f6323834ea14f02fc81647418dba1d0283ec6550dc1418e34186da830b061417e5057828a17841ff8474a0a7158411550518e0a1b9a822c5e108e9407e3a2876693431ba43484903811e025c1f348a780aa015c0d547718ace0fa23b7c50321b11db61ba84508ed7010c81b476981da162412a46ed8a061bb2090c34502411d7e0e490a6821f0b3c087475d899a42fa3acc4c721791d5e01988a68bd317a482b4211839208423a8c90313411d2e19c907c879f00f41e7473d80764112391c50520c51c860df90508e3700f4829435186720d42114c33f04510a7619e829c83d707040f5422b867e08aa113c33f044d07560df81d483af06fc0eb4245838a0912121c1c5048508fe0e2823e869b0ce41a6434b86720d2a1a4c33906911b7e01e901e88ef131c23b468f8dbe1a3a36ec6df0db91b3636f86cc831b1c8c0c646878e461a1a369c7230e3519ce39186728d071c8c341400b8da6002a34fc6d30d3d19c636986708cd71b4c33546bb8da61aea32ec7210cb919be390866e8e0f1c8438346b18e7a1ac2353c73d0d4d1c363a8870c8e8b1d7c3ae47178ebe1c5a363c75f0d8d1a963af86a48e4b1da439246618ed2198238ac7690e291c263b487088d8b1da436246bd8ed21af239ac7350e891c7e39a871e8e271cd438946cf8e6a1b3a380c74b0e011bee3a586fa8cdb1d2c33647118eb21c4237fc7590dfd19563ab86548e071d5c381461b8ede186a3b3c76b0c351ca63b8861a8e4f1db430d47258ece186a26dc72509b51a4e39484da8d231c9c26d418d8d220632347c69303191a2e347818c8cc31a2c0c6400b8cc2002a32ec65d0015195632a800a85f70cec17d42fd86760bf223ac4c708e910d62648434886f132421b5021884e4082869c1cb21a542ee1a190baa12f0d0484b41f3839207ca59bc1cb166d42661a19098a1570d74855506f8a3641ba1dbc35b076d41ce2c49072a0930734824503f868640fa818c4b52061076602281d883b7071c0ed43eb89a20faa107c1cb041d084e0e58212a1c3072c108448d899a12321dec35b07790ed61ad83b4a053073481443e589a20f921f1c4d107c50fa626883e885670d1415942b7868a0ada15cc345057110361ae840c861b0d0c186430786860c1a182c343060907be0e481ee83eb07240fa424f839a093a129c1cd04a510561ae8414881f0d7420741ed839207b21c5c3590715114e267845288a3133c228444f899e113a158c34505610ad61a282b484af073412b4251839a094212ac1cd04a9085e0e58216871b0d641c6438986b20e221c2c35907090e1e1ac838687730d6c1dc43bb86b60eea209c35d0825112e267844a889b133c226435786820d5a816c56720591256266849489231334248448f899a123a249c4cd0925409e1ad9026a1970d64865509f86ba427a10ac1cb042911be267846e82fb07340be5059868a4162340c7510d0107c628d81f08d1b1a340c650df807a0d92387c6c30e461c3a35fc7510d7d437686a859ca1b705340b941df83da07bc00684dd03bd43662ce90d786ca435637487469ee3035c58a4e8d9d1a3dc2869c08f0425434602e905aa19f14642ea50cd8a86152427c50cb80ca146c1c645e7839a17b42f38256a193005427181dca18f13ac00e905aa18710442338ec9884a10742178ec8a127430c84988cf058e2832849c2dd212543162f584b50c1d430e48b8b0f05962862208c35d08213a3e212842f1d1d3a3620e842f1d1943060d98313028605aa85fc157017606aa344c6df0d1142f60a385e507fe11d285dc5ed060d) (ReplayFast.packedGroup 6 0x18c45fd803d084e0d9437586e70dc619ec34f87350cb231042e985c3206a480460984d9161209fc60c44d9988a303c2e1921b04b20a0c65285a10206306460084d9066a1cf2901c45b160545f661d8c19240648348be921717f5486e26784cd01aa036406b8c2b181e162420a5217a41e310413f89fea2fb48646158c3b240613fc2678c41242e10741b2917d0dc5486626784cd2415485e906803f242b4444600520d9876306427f86230c62483401f8c010cf24842906cc3b241a484e311863124231754850520f885e3102906c2592406306427f84cf0cf230040ea869722fb19648be9034a40f05cc25d5203983213fc26784cd2402304c90182590cf2300401f81fb040e30145ea8059240e2fec1428c41181e15ec904841d1856482e071840ea413133c8be90d8a40f481c14f81eca40f03c460c82930cf30964144828317f63104607803d085e15ec06b83650dc21bac37386b50cf619e2901d20317aa081c8768c00a4071dac600803f0ed6300460c84ff099e13349018bfb04f642842df8c41085e43642bc857b1856303c902c35d20e5480e60c84ff099e01048488c0108ce16fc620811104fa038c6158579083a4362900c205041230045ea91ff808642428fec5bf2141307e60f90cb180944462849110a3f7133426891f98a6a0ed28fbc05b070d40d627f84cf09a246ac60f90cb206a30128fac5f702b20c2a2bec57d0bc6090a8f9c64f0bb5177632585dca3e344f429251ef8b9207fc29350e9831e43a28f6c4fd194947ae38386b8a08f09fc0b09046a3cf17ac24651bd8a6e154a8bec5bf08cd448e2db84f8987b14d41dc4c378426139c82d4c278a820eea605c46d15ae193c31c4bf7829e125256bc46d0b5e119233ac50d0ce92b5614f81f4955f143c8b14aad8a1a149a4b6c095012e0c2a3aac5bb22f91b761c2838d00b60e62349c03f03ad189606d8263048618940eb46798e6a090c38d83210b3d189635a8694847b0e3c03d41e98366448a027c04f1829079e6348728809f2ff43128195033a302c5fb8173007e141c13186dd03ae1a5434e869f0cf20a4c06b896d0eaa013c17c81e7180d013e0808343009d079e08081c106860d0411e8313155e07a40f386930caa14b404282168eab1c6c61e46dd84321a64603408b8dba1d52027caad03ca27d2005c1c10116013c005497581c604324b6c343068a0d0456a8ad7062625d2331c6630dd518966138bfd187a25b43128c11050646f24b6c343068a0a1c8ad4625832a067460a817305760d0c3128633068230dc2ea85c512d9309e0e791d5184e30da8e7c4e109de155a613cca102020d0c1a281fb007e479c8e7915b0aee096414287210d361cd461351e9883a1672613cc27187a304420e85c50b39479e5fb91e7007e04040fd87210d3a1ba46508c27083e0d928f3c281187919d60268674a3cb01bc33485248ceb0f5c1b841018202469c8348674a3c714342925039a0720e9a8f0c1d523bf43fc1b151dd89de085a8edc20900661bac371866b0cb201c41678a84a3b3139c2ab51d7801a07728eac4ff0a0e3242345c6bf0d15474e14a91cf0519474626e84e70aa5473e1a18345239b038412b51cb823245ec8e4c11302713dc62178f70a38f00fc0ea86970cb246aa8e2d12103a9470e026812d00e1470604380aaa37f0d0c10a51bba21a14925cacb95172146e629783a6972b2e5422d8930988b13f41368c448de71c14379510f8a02443c390465f8cbe074a634c4cb01720632622c57b1949300e5b883ef112d19d61a0822e820319d4634810104b23114283803f03ae1a743748c0306c546de02d807e98070f2c60151afa242075a1b6c50d06d932e621c8cb580b60e2a652c5c308521672622cc45194932861a18345193b03b42c48256993719b40554c458cea31a410c8c9a8ceb329465c8c03193a19d465086250c6632d42ea85c5188a238a64ec21d193531161a2834115060b1c537467582020a0c1448ca5197232746228c0302c215ec06b810104b21c6c33a86b504860be464dcc9b0d330d0c883466d8cda1a62387c70f231946b6286804d06e546ae2868a84a35310e484d47438afe036c20242ef81c60442080c101193a46a41774101a37246bc1a28341197246b462291b7007a10bc8dd8ad70af6090435c86b50cf21d0c080859d05c246aa8dec343068a094412784e1002207828ddd1a904da32728d6ccb906860d141a0915b05de46b464e51b989fe32d28d7c34506820bb48d751b786860d1406a80d7049e32728dac70f086d46be8d78341194246d416282cb11e546d646482c713ed46ce1a2834105d90bbe65c8345068232d48d88b0905de171465051b18c4a0d14319834105da17528d7d1a9193a0d141a08cb9235b09848d5c2ed194146a61a1834504a2093c8ad84e1002231140f08cb9050231a28d3c345234b01640f6518988b646228d1c3270e95468619d85e30e49467e35e86d4a33b2dec1f8cb7107e2225a8cdd0ff03a5444e2c39112a333178c3025197833212528cac1b902f1464e05d80bd005146460a185e305f5463e2dc82b8a31b16a408d829ca3170cd41069108a31304642d28434a30f12ac87951858a0e0d92879c32121e5460e819802904920ad28c0c4a3093a2ee28bfc2cf022e169c14e508788b611745d7410f8a42043a6f7c927210e))) (q (q (ReplayFast.packedGroup 6 0x1bac33888670152057426684d10a6a0ef4627c01f001e0432433c0c72122313a1d3d1fb077e002c1d380cb10cd334610e8167015d219e8fd81a9032e019c06984cd09a214d41de8085077e16848e080a9043a057463c800b0c56188c31884cd2222345c686860f0512175467385c510cd310e8488c42998f128c5d84ca5a27a0d8a5efd1df03a51c6637586712381042e108810b0436087c33b8cc2821708448fd83bf006e002c2808bdf099a08442688535077a007c042800f23f60efc2d08037001619c434f80af03ae09640ae810b0e3131ae10f827d03ad315e042820f18ad318e06d824288eb0f5c23a4c578112021c6634c53a27e02ba366c6cd0dc5314602090a302211f5e280904c8b3714040e943a78ce21bac122c4ff06c5084612282110072312c1d39219190a002c27f8c790fae3264373841d0af21cd4628859d0662166a628c5bf0b8642846454c4f80f22f621d3c21f001613fc90c87d71a2e002c27f86e30cb2486426784d11a0a107462781d1074e46ac67e90cb194e143c5424c4fa43234142bc86e70e6a16741d3c5bf0b8642846854211848a08446259219074d312e0229090842348641084bdf8dd60d8a108c037001614041088d3d01120f1c3eb86eb0ce21a7c05581d3018e07ec1038cbb216e2fd2108c0370016140410887d70dd61a7c0eb827d04d633523ebc7d706d634b420e8d3c8faf0f2c1b347d38a1e14343e6cc6b219631f2108d19b042222e41d3cc99190a107454e436b878e0d8a108c03700161404070919b04220dac14289e303f6081c65d8cad19562f6c1e3841d01120104609810b0dd6057433880ae86d700dc0058501233606943118631056e17541b58ced19d6328c67b83c703f610748be436b8c46065c10289d113ce0b241ab89d4842300dc28081bf01c2466c0e681a9099e067c26684d12196084404c89e3040a081c1d38ced19d633a45ef83c70112010402c836300521b843eb87cd06d61f4a1d3c2850c56067c14f830b22b5084626884cf2196188c0cb8537042245ac042801703da0a7c1238357045e031c6258205074e276c68083d719f9312e01b850119d60f1c8a14c47a27e0d8a1d3c20504de273a122c00b09a2315c631808918a613fc01c83c706c61b8481d86b5207a0f5c1b88475074e00240248c4709ae14b42978c4b042245ac0f682f7001e0a5c84882451886313414f8c51189e087c10289da992b065c0cf84cd240d314e62b8c5300160f1c27f803906c61b8c32c8c6309a2133c8658c47192a149c2df8c670b86428462d4c9583f6080462191ff17ad318e26784d10a1e143462390cb18a5100620085c50b8633c2200cd550b9233da1b5c40106d6195261dd14b026d24fe26784d1127d2f4603680a8926f133c2688cb121963472497c041117b016403f48bb899e134465d90cb1a5122e6284916e8e5f32cc8658d208e3b14dc2a8471998be059c62841d78a0200dc0eb46cd8cb2148a349c5070d2516861e891fa8afb2edc267908688eb014c2888370880b0efc8fd400b80160efc61d83c523f634da07dc4cf099a103c84f801909d241e2005cd61117a002c07d872f19e903ee07d8d510c4618c415d921081f7002c01f8c95007a318c6b085030c4618c422a85d306be1b9c39a872f19ea171c49b859d161215ec1438cdc8017358428183670dce1cd4005857908ea03ec2ce827f1a2503ee07d8d61001615e428183670dc21c0c23a80d9194a101223ac0fb099e11d42df90a1210e354223acd61001615e4497850306ce1b9c39a86eb0ce2166c2ce847518c617ec6ac88b904b215f40ae80828afb0f4461d8d37011202bc1988d1288eb13342688471094634dc33b8535077a334461d80850b4202ba005c92f1ac2140c1b386e70e6a1b8435a86eb01f62f4426784c5099a351c1ae907319ba22ec2bd867b0a0609b438d80d70b3e16740d781450afa090c12084a308ea0c8408b87190e3a1afc366868f22fe002c8844ca58b7e116c65251d980b641e245ec42f083a22f4631465b8cb61b9a615c4dd23b1304e1e38366926f09cc689492f899a2ec245fc36721fe1a4a45dd21918c519e600f840e8cef133426880970a820ef22d0c21d1a2503ee2d080fb117e351a07dcc3b099a133c207921918c635842088cdd04da035460986790bf612f40ae88bb077e00d407d86770dce412a45fcc2b07fe24ea45ed2191a8d22ee33c85fb182622e626684b88cf3304c33c88b9077e251c61d84b7007248640418d611a8e09642818579083a167c86a8366917313344a091fb1a6e19e42d084d1243222ec1ff8d468cf3318c33c91fb117234da45dc92f073a24da45ccd1318c6065c0cf84cd09a230ec0b98161117222fc1ce88ba8cf3304c61d8947096e19e468981611179466e26784cd240945f68cd8366a06b03840884c138c56188c3078c12994b42846a84c139ab2304c615c4cd1281304e4a3849b1275303e0cb819f02f108a605c8228927f0e3c8fb472f807e00f464a81d918c503f66ef80fc8e231c443714679885e35822d0c4cf127d136626c917d186230ec27f86230c6231042e984250b86168412c872f21b200fc600867918311cbe26784cd0aee15e461580e3082919e612c84ff0cf20a1c6098c0f240215ec81a859d0e6a1cba2d0cb09183209f490a44d9a2fa30c461d84ff0c46) (ReplayFast.packedGroup 6 0xbfc0d551c58b4e0b3c2e651c386ea15b28a5d14b027146ae07481aa826b418c09a4113822604f28cfc15902a2104a8c8c0310fae0134333517f824a0ada8b0c03f03a92f7e01f8bdea13f427c553514fa2ee104a0bfc03702fe4702336c037015a05fe33681d2827f05148a79160827704fc0bf813aa2fb060c0b5516f80c207d25e4c05708a5250e46780f312a9195e4a18bc880e7195c039515980963582833c645036e419a8a9c1b7069a022c2e64943928611745da514380c611041c5513b8c7a164c2e5510984264396007801700fd436602c80570571427e22d8aa0a0f31b64839c6bf2319419e8bf919f0699415e16782e313a141360708252a08f27444f382cf118d19a6334806ea06345dc20a40b181ee25a2056c0b1000602b276bc28502e535860198d60934326848254d6180de195c838473b8e9e1cea6acc1b902e5354601e842f0af61dba6a3c1b9097934f602d83889a6f15ec06b82429a5b47c41b1495394420cd44a946b781ae1ada694c0170425348604982128c4b15fc3124d1b88b6472a361c4c90d8533460438cd095ab00f456a4d0b89fe2bda1b5c03906d52f6e27f91c68ebf469c3af4b2181d22f6a505ca0b164122fe28388be89b71404685403b8076136a609c0391825344e27f90de8bbb0d0c2ee4c69867e31a223bc14708ed33f624e905683bf071c0ef4ced8a0e33b23ebc0310fad2abe1008aae99eb0c848c8473d896243920dfc1bf0e7933ce05f8770996f13348184433886632da676c03f06c533ae27f907099bb11e41dd4cd9837244ea66bc3ad01820f9265dc05b071e42325f1c4ff007e2f8a658c5bb22b10a6e2d3829a995b18bc314858b0ac532ae0318386995306640c88174994f144c1c44ca380be06aa64fc1b9017a06aa622c42b085e3b5a60fc2e703dd301608081fb03ee33ca5edc19f033a2efe8898254973b06dc09c497983920d6428d9064923713245df48b5916a25e457380f3123525e607c80f511e522d645a897901ee2672590c94508b22efa492c56909f1120604a8481077522fe01f88be917719242e947ef899a454a3e6c1b920e91c3e0dd83568d7334f433b8cd28d6f15ec120459d81b2035c66c457d82162f5226dc27503a910ce26d8cbb03c21adc27f83650dce1cd42be8cad086632c42bc859d04fe329a2bec1e1086632c41cb81a5099e18c426684d106ba0ff483982b9213e103c90984ef003e0aec1de8cab07ae2e7459085a902361c3c21a44338866136e0858c0488671adc27f84db072e133c0f083650dce1cd42be8cad08662dca2bec4cf099a15f235bc03d188515f61ae9073193e311465d44db872e11541b48390873f0fb451d41e183c200ec28081cf037e03c41d384cf099a134421790b119760d74839840f213e338406a801f003213a42bb84ef04d20ef469e839f04820a5c0fa439f8d721adc37484db06c60a4c1cf41e183c210bc64c41e181e2133c266857d085e109c8588cbb1aaa103c84f8011003213a42708d1303c115f621784272426355226ac02f23850e5e27f83968833007c1de43979886335c3e68c4308322f6c26a8937072e04bc49244d588322f6c26a857d188600bc31184cf0c62119c2df88bb0baa1fbc12c828321b215ec67a47ef8fde09fc66e47efa1b21fbc65147cd917603ec6758c43084203ec675841917b6310c0178c1f0eae1bac33d904719b915f626784d10f99135667e8cd709aa15f22ced1fd0b3915f620c8bdb040e00c428091c489ab0a0445d4419883213ac31186311176328c26a893f126e174c2e184250afa24f2651c4cf099a15e42bd8ceb20e633d226accfd1a3631f445d84fd0c4618c4078803b0502135465185d50b8a081458481d505221a6c8cd873519da33aa26acca900b222ec68d8c7d1a421ad414084d503d9348627e86e119fa00ec8334d1b883213743e9c04303b910663e98cf5233610646758ca3188622ec13c85c50af213fc01e841f21b133b6210859c95ab107c60947d3a3b232a402c81a50c6208e43e982b503e91f4e8ec8ca903e633f445d826d117613f4654857b09aa1ae4374803d20cd10668ec8418874f310c286850f117633b41d382590a160a0413687d319ea2b54006903695ab41e456a8ca899eb133c2688cf49a2707d417384669a17081c0ea43a78a1a143c62183a719af10bc45d43a78a1a143c1d388ba89ab0a5c14f8cd701ae09021d3cc43007a143428783a7126e134c26a9208885300f41b286e10d6a035c120917f16290e9e214850d0a1e22ec2e184550c62188c2e983a7127910a631884550c46174c1d3857c883332a402c8ad4874f143428788bb0a1a143c20c8429074e33aa676c50d0a1e33b467ec10b183d0e9e90c83a699eb335c8658c9e99db484c286850f126e328c09886310c46176c2e4894499d7133c2688cad2196346a5f1c20503a92f6e26784d117c6432c5ed4ce981e2310a673c5d508cd337667e84cf09a2432c6534ca3899e134467490cb1945307e26784d1183d31be142903495ef00fc8e247d3899e13443e943a1a40623f21cfc4cd09a20e841cf8af69887042c26c4bfba0763f62433c0e1050e095427081e0874f042c5fd4211808a0772085c4cd09a2084433b810b0a6a0ef40078c4300720e9c8488c6e874f0e9c26684d10a6a0ef400b8085001e47ec1df800b048a)) (q (ReplayFast.packedGroup 6 0x2cec18e8a889327264c59a52e9943a06cc4ae4f8fa47e3e3c946846ca373499c91b4f8f84620bac91f846c9dff02348dc48df8526237c7464e0d843e08647064ef79c9a3c8c10d8f8e8c4b0be43124ddd843235a26ecceff083a3bda6d5c6290c42183c1498dab097536a6215841b1bb136666d48d9903f63772973ce0903f2386a972c23125c706f484b52e185d608c296ed2dd1aca4b7e10e8d8ea5bb4b6c10d92bca5b7359c0fd8d76a5b338241008df4a5af3cfc1008ee8a47f08c40de9075247d4b561ac8394a2431a4c283803f22414b4e7648f3d1d924b4620b8f36a59f140c7a152cd91a228dc1708a1aa51f012c7464ea99d6210747544b1581b2107c58a4eeb8d2643fc6764dc7852a4a3c1464daba3ea46aa6d1c295053e0a4a6cdceeb1b46366c6c681ff1b25368e6d1820503ee36aa6d1cda31b8d3bae966820903fa080c77552cda59a3b841008f18a59b081c0fc8f5ea597145482d52c9a07611d26d1c1fb1b454b1e28781fb221d4b16019876ea47f14c491f856ca58715e43b752c1885e107c7ef4d85a582361420e8d8aa58310bc20f8dd8a57f107c79b52ab83f24aaa959d2b3243a12ea95ecdb703f6367a95dc735257315e42cf51b5949a234c50891b514894ade95b8dd31b2a07ec6d252b7a56e3c9c1008ee2a56f07e41038f68a56b043414952b38976125407180ed0525487e93f8406930f2ddc22c892692df269c4b7921f130d4a8e18992a2a5632d3c16e8920a55f3d6c7f182011b89408e8118b6c821f249c55f8b1916fa2dec0f28643021d2da658b8b69243e2af2956d2ad0402081c76e52ad9dfa07e47a652ab8096199a954c5010ccd421e8438bb68ccf00c433381d4a0bb0f7c82e4073a0e200cc0395283839a4a0a953c03d085e1dba940c58925014a96283817e9edf0f5c7b74b35966a267a934d2a5133229ec18e8b2e918323049344b35966a0c7454052a5a54a0ca41898a70a54b2594188898ea547050c0f44b3d828a050c59e52a18d921ac4114529f86260ca4539529d863a2cc231ac6370c6a4a6e8bb840ea047408c5bd4797836e1e5a8a7c6370c6a453a94cc6290c42183a94bc50102fd49fe93f8926a52b191c1a85087a10e24ea5efc50717bd4a4e2288deea523119c90d84baa51f03840864227841a089a360d2450d82073449246c1849a491214ec29d0d82089a944d0e9232946d62d28119236a47f239dc73b0ae1264e9448993062225aa097c12f1d494a36310862f0ba942f6287910e8e83191c2b8874121794a2e1068f7ea5130ca41898a7682ff086c0bf5245a176491484c4f3984363ce2943c1910342034a7f7c3c907823fba942c6370c6a46ac06e8292a3870d641c948c1836e06cc4604b4b96960c54196899296972d2c18989c682d705ac30251aba356095a89dc51323850bee14d818305f5022e045913aa2f71da43aa502b80a607aa089c119022645ea17ed02b05f91b0635886c0976712842538bb288ef126423b5283a35600a2940c0ed0825496612392590611197e32f8070a4ff2df422e8b74a4fb064415b4c638af6318a90dc6290c5e486a76bc14d1dae0c228d5c6370c6a03948d5527b88da101a921c359248549e64cf8b3506422d9a4e2c9c5179549de21c8394a4eb144c1c6527386ea119a921c35b248649c605f83e49fab00c47ea51538c8a454a937c06124b949b66588deea4cf1374933526b84ca3eba914cfd11d4a09b47d35227a452489a934c91d035e267a933c4df0ad9499625584a31725490e2759242a4bb18dc31486350c424972931c00d001e031202fc05f0711498629d8212a4bf024c0d5525da13a07d292dc4f7082549660cc82b4a4a30b3c928525785c21b6a92ac2e124a945f68be867ca05740ac8cc525588ba1d2a929c53b21c11b6e19480f5093a1b6a928c63d24a148ae22e922aa4a306bc22e80f50b222b1a927c0f513fd43e60d790f8a03f178480f524d8dba0e42925c4090b1549268fa84baa2fb0514330476789d213bc2b64477899611dc2f287668db706bc36d834c8e9703d40db832d09521d2c36dc6d90db61a04343917c958f045c2d38ac6a48f0b4c5844d21860e3484184524582aa084a912caa7244a2a72921c4f10ad949062988550a47f144c1ca523d829a091c184523b83920734159517da2fa04e291cc75b0c051d9e38b8766a29b18dc31a816f0212464c0d54cf5895233d41908143229948de2988552a46b00c433387d6924b15ac4925233849a0c22918c63d0b22172a917c6370c6a0374086445795162a4422b8a88a45b2a4446e845d151148ae07b8595158d48a61ae83590895237e0e6835d0b1213e23edc7d90fb613e2457c24b056902c605888d911be03e445752278ab21142912c45d11c1488e18a85e30b22180a910c5950b26290a90fc1e51d19487684a849497372e6c2ca8af4a43712540cc84528d1303dc4ac416b8d1205aa90bc599161148562c9859113fd1b1e363868ca3930b844fb50eb896a43aa563d1c90b952b0e56183ef158d484e04f8964a423007c00c80c4a41b049415c411b823610d2058d20d0162258a906c0f301ea2982904c6210c5e0bac2ea520785d21752901c247213148060cc82b8a3fb045c14d51fb892612340a99094a3bf418c5ce44378b4a10da8ecc03f06cd19a6026866923c5472e06e8126a38f) (ReplayFast.packedGroup 6 0x2e541e58c10985b0d141798751180a31ca33cc64b0ace06e42a485430a9a33cc1bb837506f20d6405f83e709a239fc27c90650cf2034c0dc80c723fe0e3c6a68639237e321c8ea8cc9185a3ba61e5817e9a9b409c31985810b6a06ac65b8127126b007c1dd467999e60d641bb85491cfe41942a184f90c96159c0dc854d017e0f9c813837506f2134433c8cb70776003c00f80d321220e3c49a81ab0c7216d409349358202321c0fd8d4c8cf333cc2a185670a9a0dd405f83e7126a19e41dd4e7f8ace33cc2a680bf07ce150c1ba8021077632dc27b8025212924d625a89348817102c24a4c45821205ea599c53507792bbe28b863894eb488453a4ae7883610ac80b4a7f988a4c0a53acb0914821664529430f89360ffc80a413f827e29fc530830f14e929fe191831115c104fe53f8b3315cd04160828ae306562bba082c32306622d5203ec4dd09ce154202ac07d00aa016c1f440ff83620cd404e813e800b041400280fe96972d2c93c4e7d96fe2d4419689a886d713fc1b548af8b6a22ba6d5c2cf23f9136e01884da97f717ac8754bc98b7645fa5adc05b17912cd62b3823085930b2459a82cd05be2c3a59dcfe31e2a07ec7ad4b35963a0b145a94a7d8a422dea505ca0b040a07fc7734a0b9e7607dc7b94971a13e238231ad2cd12e218d45ad497185be0b8c48c496f8dc23e045fd8f448e331c641b140a78ae6029a49ac14f2329029e05392e48db707fc1028ee88da33d840fd8f1a8d833d747f381fb1e2d18d616e8934866f004400c807e814f15cc053410f94fa4a7c4b340a7814e0cdc59d86350da2043c05f8231037a0b948ff86db0d811bd6009801b00fd1b0631788bb24fe2cec92186290c421b0493883d10c1d1b0612c83bf0d36153c33785310d82016c03f8013124a0a4c2c486f512de42e459a92d31d92237e0fd93028deb421c513466f94d64784791410f866e18d436880a70cde0b9431788bb24fe043a368c4b7253119be19b86350c5e029c45d8b3b0cde0bcc6588def05764a6425886d08cdf016c6534635866e029c2988b3b0c521884317923709c2138c2728509046206f4172926721ca033c8b58635218a3b5c1dd914f23561bd422782930212156231acb3b0db636aa19bc0a70a620aec59d85fb04b201dc11881bd05d60b94921869b2122033c73e856b25320e441b4837520da0efc2a784b1096e1b0436d863524a60cdc9128a0b25de4aec983866e866f0a4c11c8259236a29ac46f83371cfe38144b88ee691bf0a4c46f92d3218607ec80d5087a3c24b4a836cb3b014e01d403b8231037a0b9492180cf1cfa4a641c883df06ea4244314923709c213948368ed723564a141498127229941b691b84e1212214c4314906d248a4a0c0aa92b2a0db46ac94292b49cfb14c42b68513072138b650590869c4b0dd46584e0b9d92109c20b8ece961b3c9c55dce5104363e4a535cff91eca07ec7914989842a0f4a4b8c161068d25b653581e514ad1bd62b58cb524e1029e05392e108d91b6e020922e8da32dec4938b510c8e26a45ba8a8d0db62de2367c13d20c60d2234dc059259519be9848347063a2c340f28aba868f26240f28970866f4c1c45f40a7967608c40678077212201d4965924305d60d1c17281bd071e14c415d85fb04b2031c31b86290c42183c4b6815d1dae12dc25a846724a6154c21884fb09c213948a7906d010a029c51f8337153a19bc984869b007208741b292bf1de51a6e70192f71bfe4ae47ec86f50e8d19be98391ae866f4be495d9305079637f2053c2591cfa376419b89e30da21b3c337869b0d26382c01c80a69c17380c20e92f69bb338946ec821d1c0610747054e25843e0864712841d1c5939f673e92f9083a4bea73ec259137a39f4790841d1e5139f61e591e0937b392c20e8e5292db18a4310860f167601dc8489243071e01d429889bd07ca0f442a984e112da48bc149496d8c524a0c4b691aa937b18a4310860f167601dc84880752596490c1c785fb04b2156c31792670ece48dc91783bf07a212c41498467229e4a0c8d5843108a6055408a830b041639f451f92bb137a48fc97e8de11cf23a0c7428e7b1cde13f495f8c12a5fb00f40b083611bfe37d495fcbfb0dc148fe28391af19da087c37392f70e6a4ae470b81fb1cc526f64c48971247e26f295dd2f90a060d7c98286e725763c8273ece8d25fa4afc4ae91e11cfa382c0b08e84a3c3141c01f91e0a5fb4bf47fa52bfa6024c0c0fd92bea6170f047004b5796ae0ca44d953099bea087476e5307843e086470681fb1c554c1601f83650dce1cd495c8ff303f63d8a981d017083e3b6a8d7c03f235d4c0620e842f1cfa07ec76652ff9cfa4afe95f8e849cfb10742178e7ca5fb10742178eb6a5f73fcc7b181fb1e414be68008f6b03f63ca297bce1d1c1607ec736439f94960e7c51a52f585be251259dc57316754b5e14182b89b33366496b820703f23dd228ac51503dd4bce58982cb12390b2650c8a3105922832978c45914894bbe5058a3ea5db140402686669aef36dc0ff8d9e9acf35dc0ff8d66a5d70b741628908941f234450d82c7141d365e6ed8da703f6365a59dcb3b25c93e3e6e18f5504023f3a59dc62f1f1e22ec11881bd05ca2cea91fc5a703ca0a7259dcf8f247e18bc94380d320ea02f465384511bde043e0878a2c966b)))) (q (q (q (ReplayFast.packedGroup 6 0x3341d183cb07920f042964565884a10bc20e8c6c8a5b13146118bcf186614d42a985570c9617ec3058c170aca14b42c086258ae618e22c0c5770b02160c6148c0d083a099c201859f0e0e1d1a2b2c64b179e131426485650c72145c2db862507d2024466e8c29083a2eba312c4cb09922e8a296c35b166e13e46048021038e073466e8bff181a30a401f82190c490e8e06687130996132454b8c6b18f60fdc1fa80c70ade154c91b852d09de14d437783a3013a26944d8913313691bbe2638bfb17250e8e27e845f0996131c61183a30df240f437786e106da412c4ba835e98f713f422f86fd0dfe40ec371836d06c641c4825835f007210745e9cc290e7e30745e984e9185e0e3c65c4c6d89de14d46958d191a5e46a462a4c6b8e2613f422f80cd0996131c2ab85550a5a13bc29a856f07ea1bf437f903b207a1b8c1b683a320960d7c68c8d2f18aa10748d48d2a98c310fc1c64c498996131c2648bbb06ea2e92613c5530aae159c32585eb0c7216cc8914b8f808646da5c3c6ff0df12dae32787238b5e174a2fec0190219135e26384b316f10e6e0078078819b1c4c066872307360f2c1e48c328737142427d84cb098e2dac37086e3207640f437f836d07ea17f41cd8673074a0e8c0018085011a135c5c38c1d09f6325c22f8c2f1852138426f91a908721034871821719963124215828123c214843b74b878a12137c1098c6c96d733b41af842b191917f628484c716d631ec68f8ced08561b9c38f84ad0bfa33ea5b5c4fb08be14245c38b8f185e2dac613803f192e30a2613cf331906100c828835e96d70ff427d845f0a1213845b590710dd61a7c5ff873f0502136a5c7c4c718fe34c4676842b0dce1c7c25685fd19fd2e1e27d845f0a12132c2648039192e0d8c37586e30d3e1bfc1fb80cb17062e3c5b584391a620f4c2158b86971f320c6358d02970732246358d0896d710e427084dd0992103484a8019071a0e2c1d4838f170e10ac5f64723819a1c4c27084fb0e462dac1e5803908be325c1b186e1207640f41b686730a12320c63d8c7f191211e421c840c96d71c8c5b5471188722eba22fc4c9084a170c1af871108bd2dae2848bfe92eb107439f4723819a1c4c5b5872307820efc61184fb007e325c2708c29182e11e413e90ab184e2fe46048219085e46ba391c4fb007e325c26f83630dc21bac81d903d0d3e0db45c789750e46302404b8b82971f308c26584c7074a02140468b83842630225b5c4fb007e325c1e583630dc21bac81d903d0d3e0db4635867319fe25d61e884cb098e13246818cfb08f22dac5c18375171d19ce26584c724cd033638980cd0ce51cfe6148bf9183a46a4617467389f62fc43398d57079210ac63280cb187119ce27d8033192e351427084af21563184217818a895f132c26384791a6a0f0483886e1207a0e940448c38819b0334389418b898e2ec2066cc93187e488480d8c9319da1b8481d86eb0d3e019c26584c9019a31840c5804900b606fe1b78d22831713ec01f8c971a8a010467686e70e3e1b8481e84c71a16355c21584af02ba25d2066c6190302062c30a81bf0ae21cfc33980cd043e3442685c4e509c6138426584c70082038c855802908f202141d28d34992f107464b4c938a12324a64bc36520a2100e26384c90af2100a632c4cb07ee1b941af4c3f879630e25f9c0c701011c4e90b871286db132c264836c8e27484c63284cb09922fcc6a984270dbe1b9c37187130dfe117c1fa83f71abe14846ad8c971a2a342a5f9d21318ca00f49218c3f09961b8437586e320761a7c37f83f71abe132c2648d5b192e476c5f9838f1a4d476e9098c651a2a136a6add1ff23b62fca68ac27b1a2934ee102803a987f484c632803d098e34ec6ad842d06c21b9c38f84af02c630fa5b9c43916e534ee92986e1207a2db426584c707a248fc69d526781120e92929d21318ca00f4921c36309fe357a693c36d1a4d48fe1d28089187d48be0718028a35b40ec8d65221899647f2909cc4b192e484c5f984cb242e33b437186ff23b60fda909d213242f0f2c61f52138082312c64b84cb19da1b84371903b0dfe0fdc063807909961324024805b06de349a8fecced0dca0fda80dc4cb2035476e0658c3ea36b15fc12051ab805a01ba8b1c50f00961b848ed86a122c5240e2b3890322d5300e6018b6c842b494c10a83e6a3130d142d88638984f025c613514d80ca45328bfc5af0ba9453e0509212a29b146c1c450eb913601b449650b98b6e114284fd11304a1421e4aa806d116d41b650a806d121d418e2c89216a0a716142c08638a09f16cc31c858508a53cce2158b8d883a3cca5c5cb8d15e2164c5c5501b99da1b941fa4891924222440368a22a02f0fec372c7010dc905b60d88335013a05b27f3c5e1093617fa077c30901de17dc2f8840c99e302e48294cef99e233bc0d54fdd81ea116409c904f08693d762d685ab09f139fe32882eb0e1d353632790cd0b5617525cecfdd083a3f922e5c1190b4a19141a886d90d021c343a78b9d231210842e544378232116c21b4cc9a0c64a523e6c62708c222ea33cc54d017e33cc3e6805b0cf2159c1f38543204e42346ac4c878372034a33cccf306ee0dd41bc83590ace02fc1f384d10c9606e42a685430a9208b433c84551cfe13e48328d4d0c720d1445d82f30ea2) (ReplayFast.packedGroup 6 0x225c1c18b7b07e62db426b873d16fe16445be865116a239f43a04383898a17a43278b7f0b222df21b6c92507c60fa41d881a1217213e21a6c4c9069a000c389836d175d0d36034800107460d34317862907be465c227434d80d20d340d083e70766047c00083a307060d6400187131a8a0db420187050dce1c4c411850306ca00ac014434d80020e8c1c0835900d2033422786270b660d341f383b1104613e21a6c19b07c21252034c0010996131c264806917762e941a683a3889a112c0d0862f07d10d366248b78847b440c1a64069898e2de42638bb1098e132c5d28c49159e00042648bbb19622c9c066871300d22e4c11e8bc307e6229405f83e90c5e11449378a4903ca1094657423d9892132c2638ba50ace1dc41f18091024714d41dd4069898e132c5d28c49159e13245dd8cb1164e21041ae8cd700d206842ac812307d249741c98041149207947474069a1721db431785b307c60eac27c40018996131c264800100d22eec5d2823d08720f8c9388567046508f62ca800306da1c4a11ac3e307ca18bc0c5c1a108a501a600080030e2608f41d1806903160f8c1f2862903361252034c23d000212b41f18001047a12b430a927106ba03342b38069096208d42048925108e1e1c1f9882a846b132411a8bbc895b0e8c2ca80030e260e3c5f88503085612bc6ab4235899249c430a88a309620fcc5c84069874608f42ca80010006033438984c9095a2f042c885990b2e246c58182350a5a01a211ac56724e2482411a44ad86ba102423089251096164442743a3847a00041d184ad06ba03340c388230be512b626483e308722dda246c5eb09290e8e11e8001074612340018b7f096215945b643a388ca000430b80cd047a0e8c1ac8637104612b231bc001047a185c1d1843f06b216042ca80cd030218a45fb882313522cfc492858b124e08e407a8cf48c2f0334000823d06ba119421c840907c6208c492461587c60f943149146891b1234247862922a108f626584c917461c4c2ca823d175216445d3846116e116060ac90fa847b132c3898003047a12c42c08b848b2b0334000859516ea132c2638b9f106e2ec441c8375095a486c2f9c409124916562648bae8b030004001856598720f1469a452d80061c4c1c7818b095e2fc2256c3e307ce10e41c0819b06de12521d1d21b07c50dbe2f785f309f104de2b383e6800304dc00080030e26355c1e4842b171104de09b83a90002000c389823d9aae132c2158b9e837f02fc1f441378002000c38984c7176201a62158d568003000c3898069026e11e40c584cb0992348c6a28503083a325c20180010de60dba0c5c38f17e235140198503192d01a6034818789922dda09bc23d00d30e8c29a852d095a02541dd83bf0e26140c00184cb098e13244a0813700ce41c48748b790dc22294624903b00d206fa09bc4c70746250429684ad0332115400187130302061c30a818b01d62ec4209842f026e1a0c3a9856508c22f142ca8617238a2c1415d88af164d15962638b788a5b0e8c1ad80cd0e26132c26384c50322064c0ca8841174a14b42b283e9087e31241c08bb1085e107462c81710b01185e30b8181030e18543a64581897a41ec23645658c5e0f7c229452d8746132c2638ba5032610e41f4856717860f445c984bb07e606e445244ad8746132c2638ba5031610e425681a70c6e0fa2256c3a303164a0421e8535092e11540018713098e13140c081870356024466e8bb1085e2de42308941178a16445e384b7213227045a384ad02720aec1679059164d12b630b84c70c2a19fc34186850ea643042e68b630576425a0c5c3a300061c4c1b6818a87471c4c001847906da0e8c38980cd000614d4256835b098a2e2441b83cb179e309a1d1c713000612b461f83a2895b11e426583a906da2e7a22fc013004a04321d2c6f31fb10e8e2658b8486db10746a2423d898e13245dd400388be0e8c1df871309fa132c263823d07a6160429684ad06da1bc481d86fb0dc20d8c0018039074a308a296c71309fa0efc20e8673085e11542658369087214b42b783f50dfe1b8c1b1907100722f4a296c71309fa0efc20e8673085e03342b2852d17f21cfc07184ef081e12c42a845658e2610bc066856518aa154407184b1081d19ce614852d1a5516061d1823d08be0efc38984fd09920d7c370903b0e060db420184ad0b021c44614458186be1b8c37f86e1207a132429686731a560e3c5b944ad983a14b468c423d88be0e8c1df871309fa033426584c70a6a0f4411e835f0dc21b9c371903b0e3e1bfc1b683f50ade16042568d1e8b031c4c27e83bf06be1b8438184030dc61bfc1e887070b021c046a04707877e132c38984fd06be1b8c37f83f50ade1b9c38f8535019a131c256c70709591c061c784c7099210e48fb83a9175908f61e883bf09fa132c215842f1866317401c83630dc21b8c81d86ff06da16041fb8d1f0082016c063823c88bf0e8c1df871308be0f444ba87470856352a22fc3bf09fa117c380497587460efc38984fd12ea30bc1af8c650dd6032c34f8be923fe2e0a4bac3a3077e1c4c3a3c4fd08bd1c1e2fd85508e0330bc2968d2e8b0330cc2c08bec8ce716043398be48b03132c2c046f986ea2eba0b5c0f502d51bde1fb86ef8e021bc22c0c0cb07ed14b601c86730dee0d8a1d1c71309fa)) (q (ReplayFast.packedGroup 6 0x31b22aec54d074721242ae884317e20cec426835906ba131c2f28bf910723164394861b0da61ac46478c2310121d5441f83ff0745308e2638bf118b221345fc87250cfa20e46198c230f320b3c08b90f887470e8c611cc230f59046e1ff811a991f13d427184f109d6305c3f4878920fe08343ed455d8aba20b442483f30f1115764168c1710662fc42ae884308ef0cec4268bf908ee20e22aec55d10911af61ac841d1d8519861ac835b06ba3b141eb8ec085371e2463f84c718be1af43308c8f0536051c11c91691025323e3d68c5f0f12051463f86608fc30cec19f87e08ee706bc0da8772991b0b5c1718b0897cb30245f24c89903a320e329870e97f30d641ae85a50b4e2fe241ec4c9098e20f263fc0b50fd131ee0c7830a83cf15840f34c6d845a1e22635c64110a1319621284171fbd317e19f87e898bb16044094c598abe1fa2619c4551866209262acf1b1f12086c7224c498c820d2a609c5071825311e0cf86388e93141c8b046bb8a0615ec2f486bb0e9247a261fc6a10a2130e60a68304986b3eac1358fe498670d641c84713848e0acc15886270e2530be8e188248a2314448154c299daa107c8084c2784264462611cc1d004612dc2564c1d89622fa260bc35906b649c2246c35b06ba1232606c4551c15062618f818898130d641ad8bbc9047208c3bf470b854e07d20b4c70b25b102de0d8883310261e6441c84cb016e0cec0a18bff21ea05a25ffc35906ba045c08c8bf990121d5441f4bf7831e0d5a5f8c84d0c8621225f7c1bb212d2fb66b78ddd1ac92fa61ad835d23cd2f961f7883297a71eb42548838979f3fcc20d8ffc978b0c848cc4bc3a01e107480c4bc1829e455a422c4a5093221125dec56707c520d61ac835d022e046441a43df848e0f7a41ac8030eaa20d2238ceb51d7611c475b45e18bc233f431e85910e2a48e25ddc58508192b1e2c8845d158d2ebe2308b6a975b12a44db48c593960b8c4624ba9975209f43bf4ba997523a141338e729753099413f8f0a974f18e4242882a974b1834305863897470f441f34b9b86420bf25c8c24705e92e2e28b85bb19692e1604a83bc9707145c2d78cb496e714c4299863896e30b6c4fb4a998556471a08fc11f15312da631786210bb52d8e79d85c51e792d1e8988427084a3afa5a1c5af0b760bc259bc4051cc210747354b278426083c582c53f06112bde28b85af07192b3e1e5803906c52ab686b859e953316bc2274a7987de28ea53ac3cb1c8529ce27f850f1a5928de78c85c31e3526d61e089b48b2f165c72849b5879639624d8c50715ed25d62b39274928302fc09b41758af609840ba400594f2001248dc9d710fa01b446e48af8b764832451c375037d225e28791ee9097453c43e48378b7e148a2a0c0970a82084a415d0530825208e135827d05023a823bfc77f04d209ec7db477f9d7e098c751476d84b229d2345c1170d1636aa3a9d17b20b1085610780c104291d3610391908e8f087c1e588be815f311c0574741899e445a39fc2e503e91cf688982568e5f11241c6471f837205da38bc041245d1a3e19e81170d1d1c4e0cc83088d5b16d415b82b904960bd2352c6a50d591c460fe82010b991c2e10392e68e0f17c491947058ca21c060de83568df307bc0f684e71a510c6e328870e85f70c6c17d41878ca2061a379c14f096a05e2362c20f011e497a342c2e517911a0e23d840c8cff4b04754467396d2288a31bd2151411186630c8b0905c627ea30cc2d705b628da30bcb8b20c62e6a30ad2810ea917ce09d81b7225517a606d91b48b330f0470a4597878a3fc22cac62f0d360ada2c9ce17083a38722b2c1b70b9514b68e581aa89af0f2c1e08e3a898b0f2c01c8363015344fc05444ad96660f4a228c45115320c54539445186560c445a140eb81d6496c88e440989fe4b3a202c417084a39921efc5b105690d9e12482b0853344740b94241806a058405741eb81ba44920bac50f053207fc293872b0d421ad40f580090481026e1b38c8f013647fc5f7409b986a032c0cb80670352034c0cf8ce902ea310c01784ad07be002c26784d1081213fc6758d610dc21bac10086711966101486583950efe218404d865488130f2c61a44038386021c32a43678812100c1b3439b802e0e6a202c0ab2382022466686771a650d9e61a80370812141c0e9869d0dd2101460983671a6510166ae842f083a114462f4367880a0d9a257d14120e112b626784d1009601343974451a432350a222c41d1826435495c44099a1a087c61a43df81b2035c1ef4403801607ec6ae840303c20a048904403821630d21efccdb2336350a1d8c501040e1f5c8868aac85f70b0c11d85e30c7a164c17d875b0c010bee35e86c505f50eae24d8758874712748a443838e2e1c2a09cd17d02710db60ab8382869b11b423383750317062c1f4418785d21c3a0c0c1590bee0c22066cb6d112e0fcc5bd4069832205ca001c16f0219000600080030e26061c1a6818109921be4034834d000213241d14069869a01a400080cd09920d741b6834d0302132437c436d975e102441b836c87470e8c5d7438382a600a21a6c713000600042658b9f030f10946a7418189962dc40348001000603343898619098a06041a6835d030e10244118b75124a0db4222838106de13e41d883e70336069c05f84930c72) (ReplayFast.packedGroup 6 0x8c05b87f900d6005417582e7103a20240db8cc907b9005603580b7107208d43fc8799003a008c6198027002a0d7433f92c1021a39fc40e86470be501ae03588248537140c1b2423586e60a6c11a879885370d641ad9271106508d612c8027002a044441c80f7046a19841eb86bc846b0d6c1ae8ec5083a3b1a00ec3a30f82007411a8849104a0a6c636881c85370d6414d8cf310121fa40f283da87bb008c619911a87b7008c05b8c3306b20d744198cf10d5e1a0435f918d107e16bc2298799022a06dc09e43a3818e0dce85492d51049007603392d5003901ae03392d4803b0e8c00e823509d607d41ac87bb0f261ffc03587e303ca0dcc7b6820721923b921b9c2350ffe209c3f181e506b233cc410835b1ede13fc0f28023016e16fc28685230e5633c481d86af20e60dca1d1c3a30f250f6632785d2846b08d441243a38f0201b43dd4235816e08d4174881d05ce0d641ae87550f320d641ca81b7004630cc03383a30db21a0409d813d023220d407b87f28747008c27a84e309e213ac1a487db06461fe211ac849046a008c05b8c3306b60e8c96a90c700ce07a408a84d70f3220b40db813d0a9a1a0463591288747005400e807f2192431c6cd87ba846b02dc11a881c823716a408d429b86b242a41ca40238f320e8c14d8023185e0d641ae875508c90e8e40482cb0f810a6e96a8023804603441d1822d05350e8e27882bb016e138c2a8864906ae0a6a011d0a9004630ba18dc6490ba9008e15d802306360a6e14d881c863702dc11ac651046901ee0c8835680470aec05b807b103a0c6c011407b858e0b743db402380461f8403d80b708c230cc3b987c105961fec402877d10061f7c3d284c9023201b405a814301ea30ea03dc7bb2192431c00e801500f60aec6cd402380460a6e16e87c0846b0d5c0c890c703d1008e3e082bb103a02dc328870f00460d5c0c882cb218e200c0f4c5b1056d008e15d802306ba0d6c2c08027002a04341d184bd0f5a03d409ccecb083a42b2011c0b7103a194401184f10bda0d5c0c78213061502de3cc823503d202dc4268c33107220b44098c5f17fe307442183d90f1206d463f829b103a19341ed813905760b3c16d835710121fe40c7920287b702dc4098235004613c461387ac85370f643c48c7f0f3206d411a81e9105a307442180b7102617b45ff884d17f2317c41c8c330c8a0b8491587f902721eb491e88090536459a09cc4c702710f6611a81e9105a30744218799016e204c41c884d186613d427184f109d642243d683d90c8a495c3ed43d9846a07a44168c1d108602dc40990890f5a05143cc883901ea06bc60b8833098e2ffc62f8c33103a1fa432681bd01720d5c15d914a87471eb424e8842827303d409c418387fe10d40c19044861f163c2c689a0846b20e4187823507b90c3e11a8027002a0d7418783d908360e8a1ecc027002a0d7480a842d021a3b3a187c027002a0d74215841d085e0434765423583d211cc24685e517820f6c426835906b60d7462f884309360c3c80a883f07b208d2246c35b07a620ba239c84d09320f6c619835906b60d742399011200a0f5c2338235846a20ca239c60307b62134246835907ae349442183d987b211cc42880010c7a3f9c3ad8bf90e49180e0f480b706b60d74301448d90860ffc419835906b60d7411a883e87bb02dc1ad835d18ba12f21edc1e9016e0d6c1ae83dd0bca402420d848d07b6180e2598581101d0f6e1ad85e506b2400c69c8c3320160004426835906b60d74233823510a218f45fc884310660f6c80f8fe68bcb213424cc59110a10f76013801506b60d741ee841d085e043476243dd804e00541ad835d2012107c0868ec683d320e41ee81e9077e02dc1ad835d1026160425c83c109190f761df80b706b60d741ee88130b0212ec88c802309e2084a1f5c3cb083a397a1eec3dd18122fa424c883907d6123224cc839092e12645f48842891b0d6c1ae9007083a40321f5c843073a20ca1eec3bf0bc907a61df81e9094a0fac3da416d8c4e183a05bc16d016e0efc27184f10aad0e8e08690ac82db0e8c0b687ac87470e8c2468bc11072210c24d83dc891b20b441c849709660f761d1884d07ba178c19d8bf9108620242638147091a439c3018849181220cc1ec863d0bc60cec61987270e4a1d3c3ad923124460aec644460397f218f46198c590e4e1d3c91882cf0f3112362c8863d0bc613d427184f109d61c543ad8603063e1f6a1d5c11b07060eaa1eec83906b20d743aa883d109a0e8c31e85e306760d6c2c8883f17f2210c1d583ff0da64024802872907ba31644198c0910910fae24b8bc110890e8e05b885082db02dc428815d17a60e8c0b6879483cf132c0f3416d87461f3c3f28835035e050c8c586cb0d0e31a40b68831182e1e121d1c321109a0574013801506ba16440868ff483d307a425584a7107507a641784a9105102de42683a3183a12340a08be9092e02dc1f581e90bcb138c278855283d313d427184f109d608b440e8645062607a441680a50fb50fae1d1835d196e1eb205bc3a306ba32dc3d683a3183a20b41ae83a3196e2fa424b848d0336307417b835906b642a4617929107d61e2404f80b68abb06dc94a43a38746210a23bce0d26110e8e2ae83a3105a17944268645181220cc23b85610fd11796416881d17ca))) (q (q (ReplayFast.packedGroup 6 0x2ee211ac4cd046a1e3424d89c68f1b13343c5c23513811e2624d849d138e15344e147878f0226ec2668cc68f0b140c86e91d88b3b133c26680d5081e16723c1c00f003e04423c0c497181d1b1e19d80b90d8e44023b1c04b072d1b4e27784e10aa51b2e025804d072d1636602858c88ef040468781fb18ed0f7623b86ca83071d8c36987610e1a060a03dc2e507ba496415a861d00f518962ba86248efb15142a584f88ef7234c526845d147d1de61a0865320a51dde11687508eeb07c465847738a0e00fc20e8aac8eb347d412b415982b217dc8fa83090a8205f42c0472f85023a7a395c20d2542462a394ca9d11c21164550406380c6328a07fc4a301fd1c9e794826d1e0514ae32690c48a53030c01444d381ee0b4c22c811923be0d221c1c52b09a614a208dc51315dd03ae1c1811a81170b5404591a2802b00540754717802a1c5a1b7c01506dd0db600a836c8533005414c4725802a447238ac0151a991bee00a8f5c8de7005449246ed802a32b236bc01519b11b3e00a91928d8700548c146af802a44d2345c0152199158e00a85628d0f005483d4683802a4192330c0152065156600a85588053005401444f9802a13e21d0c3a11611191e1e891f888f7161423d84148c374ab495e8d8e8c2306dc3674603915e0bca2f2c03906c116360808c9103fe31ca27ac5af08c247ca271c21b1e8a07ec7c344c79c2207ec721445f833a311a205c32b1891102605f8ba287bf07f48b1439d85ce0f7a1b3c5170e5d0c662c28682862f141c20443138a0234ea14ec11d06cd054e0a9840a847700fc37641cb85c2454a0c3c207246902de19e86c2804b081c9764021858e419a00dc7e7003617943ec820d0625006e00d84e509e60094010822d0aa500863ec87bf004a0a7405b801b039a072c85d802109e60724118867907722fec408930709e600841dc87e7038e072c10683111dea0e7440c4025853a02dc25b81c90fb2072c0e384770fce1534118823b03ca061c14e801b016e12dc8ca814f0fb2072c27b8025038e104c6ec880084770a7400d80b7096e46540a787d9039613dc01281c7082637643de4187816e193414e817b004a004c2398110828f02fc1f3401b845e179405b82330c960a743f3801b038e07240e58013028e1dd43bb820d062e1de423980790ef6079476e861b0c8d051e3df829d016e08cc32581bb0de62fbc2f287e7038e07240e581870476079423b87dd0faa131c0a387e7016a0cfc00d801300f216343c6423b8fce02d415d833f039a072411d87dd0faa1f1c2638147115e1f4427a878c84770c5c3f3820d0036071c0e481cb002601e411d84730f2201b46cf8d8f03f6138a11dc7e7016a0aec19f81cd03920bc43fa8b090f1e22bc2638147036a01b43f8845b023245520c3c29d0bca006c009845f030e01e411d87c7062e1faa11dc7e7039a07240f283190f8a1e3411d806d1b410c663f3820d062e0c643c745e5839a072c05b90bb102116360da868b05f20c6227ac45b023206d4036915486331f9c0e481cb03ca01b46cf429d8fb20a740e681cb016e42ec3f3820d10210a763ec81cd039602dc85d8811053a0c74189c6af0f7d0a762c681cd039602dc85d87e706261ebc2af84f506220c643d4845f25c60b943c587b105761e743d181e5022e169c14e44f58d5e1e72189c1cd039602dc85d81c7039208b43d483131e8e3bc427a879c8b1b1eac05b81cb063a388404e80a50f06153411940b78c061f643f381c7039602dc1068ef11c4216343df434f9e4a086c72740b79022179434381cd03960c1418385df029a02dc3018641069e1b5c3a287ab0c0a128c42045e58c2219843fe86030fb218443f381c703921ee40f285e51dc5180e34387d90c2207340e5832b066a180c61c87a88d0f1f6430881cd0396207c34383110652205461c87b28d0f1f643f381c703961f0c37d81e51016198440a820d0d0d1bee3ec81c70392072c365cee31e8e086c70946bd8df63bfa2c7c58f1bf90d3e3cb834e8d5f071c0e481cb1e8e1a1e27a8ef08c2313942798611045a1542330c1cd0392072c18383050c4e4802323c1c70392072c6c682191b3d186e0e381c90396086495644e3839a072c2714611909e18443ec81cd03960cd418f881118721eaa308c7d90f7e1e1c0e39061108e194c30887ab013a17946fe46118fce07340e381c9039630e4408820d1e8e3bc40f281d1100e11cc3fb460994162cea22fce7f08bd181e457846688bf07340e382eb08be0a2a18cc60706321f2419787a686330c5c18c879e8c0f1f143f6831d0f410e7640d839d102d0c4e303879f06261f22303c31106521e9a301c7cb103e0c7c40645f384363e6a2d4c16925b635921c1c3830eb10eae2d483aa8bcb07242c68e130b1f07ec728458d8392072c10d8f4709eb07ec7c944f19ffe3c941358fb289d70acc158861f00f5138e6db82f91b7d132604e8dfc816f056405b449987b217642d882ec891b1824308860688e70b943874185841a157c0c2857087bb189c30f8bf706110f6e10082071dcd0e8e755836286e72dfc4d484a316f10d7631786210ba50d6e2d6851c81fb00f406c80fd06c90d667648c0d18510c361008e8c846b12742548bc6816f07340e585f7061901ae2368cb0804f08b41794023a1d205ca00ec45308c900563cc8235003a) (ReplayFast.packedGroup 6 0x1bbc1fc43f788460fdc37283608f5b049c03847ab9fa20a0475247a981c21c6a3d3c46d168d1e9637d81a88f470cd45aa47a189fe34b23cfc50f09fe47c4567479b8096143c8f247999c920f5c723479584f23ca21d1c3a308e91e1e13a89b08f030f048f04779838607d23b9c72500e11d8e07080288ebf1d7c3b1885701f2214a3b1c0f501ee217a3afc85b111203cc431474986de0ef239ec55908a51cd607281268e4f1564226471b86ca094a37fc48b077b14f41de44898912117a373c48b07791b2e2f5815a8d8b13a402c805700320bb41a2918f074e071418182548d730db41d78098891f0ebc24746af82aa05440144691812a0eea00ac14f00291a3636780d2844f157c1134687a3ea4a0233dc0cb1ba9181641187271ced01ee123807a891b0dec1c842fd8b2212a4246406189ce13741d78553185617ac2d0405d80c20174038424383360edc813856907d101461e58503007215ec06b842f209603ec13686470dc21b9c0d7876f02be1ad439a86b70486167c08b85e30c7a181417e874508060144346467781a201c2333c2ff00e119761f68a9a83af2b3c87f81d68cab140c86f4647885e1c6c6ef829a8c73010408541398272106c2158ece8c6317b43074625812601c2311c5b1240d17d60dd90da8bbb01c4392810a8bb716bc23085da801300243bc40638012018a2ebc0092259046e004811a8b430024312459d8012427a2bec00916e514b60048ba68a4b002441544d980122e9226ac00915311346004852c899f002489b44cd80121b12219c0090e7907ae00481ea8843002494d44018012413a1fac009177d0fc60049052874f00248c443978012327a1c9c0090bb90dc60048c0a86cb00248894265801245ca122c00922ed08d600486ae83c3002489741dd801244520e2c009114d070e004909c835700243af41a980121a1a0d2c0090be9042e004904281bb002406e409b801218e2038c009035500d600490532061002e46992f1147d0026621823501361684038810b23fe002401e800b03520914370903b00e2069423a8c7d127e322c64c803d001606a412286e70e6a00d43c391ec834b00f400581a9048a1b8c37f81a5006a0e5c1eb8c990f0e4a9c29083f4801300f400581a9048a1b8c37f86eb0d3e1b8481d83a7034a00d40fd8693072e07841eb83710012040c26c809d07ed042e00581a5021632040fd800b03c206a401a88bf09b2087c68041a987960f0461282350b42026a0d2c03d034a002c27f8acf241e0d920d2c1a9034a042c64c41a9834a1b8c32c84cf00160e9c54285bf0b86119c03891ff1915069601a87490d3a1ba42838acf241e26c20cbcc9b03ad042e8ff807081fb15e43b9407180e2065c6008bd9006a03f42df810b19321e1c21792c481fb428407e4197834a00c407e803500160e9c1038197214106962be8bd5006a06940d486eb0d3e1a4c10f8be0835308d404d8c130b422f9a0d2c42f17e9065e2df910e81fb03f40cb8beb00e2322c01a850707260da449b92ab019630c20cfc6970cb2478a0cbc07119162fac005803509a20e9c365820709b614043338697018e19641f8852481fb1d8c31186310ba503ee28184d480e301c426780fd032e33a42338e2d18b61e046aa8beb005e002c27e84010412423c49e8d1d084203ec69f419780e2188c31885d481fb01c431184cf0c62339c03881a9034a188c2678197033e18c42eb8e2d19dd01c66748c43046a026c26c8795032e067c0b9850909a21334323800b192a12f41df824503b6077437086eb05064264007867b0b3a315c10780710d962f845fa8bdd02c21c6a038c6550806071465e4035806a01c464c8d1704f6042c620407180e200d463c82810f3101c601a827d04fe1e7a01ac26500e200d48cd8ce0806b03f40388433188600d432e800b19d235246698bf5216203640e180870d9641f43ab465d84b21daa219c071188103f6219807119d2065c0cf81730016310c10582590d72310407e876b17e903f60b08ce90d9600d40448d4901b242c427f83c70eae1b8437580fd0caa19c45e8879a8867345c038cc4304fe306426684cf19d21e849028c4304fe341406c8579001613f41d38259006a01c466181c3010e19dc348865d0d9610ca33bc23501361334268852f0c8e3402038c4cd099e33a43d09205188609fc33b8d01011200d4682800b09fa096456a807108671dac5f0407180161b2c37084cd099e01c467487a1240a310c13f8d0501b2096432a81c10866077e14f81de8f43099466a827f18991e7600f821680e318c431185d500e2133c0d481a5032e067c716846719dd09963ce826518851e7e0858c008f3b1e641368d168f33042c60c4797801a416a038c79904b2002c6748c4304f21e740f08d130dd619ac3b582bb0f2e01c45fa479d8f32310c12f827919d2002c12c84cf099a338490290b10ed62fd41efc3df0ead1e663cc8c9904e631e23ccc27704de345a3b1c4cf1c5913561368f7080e30824017807109aa1d8a3cbccf718ce04b45fa4795807a00cc5eb479385822c4a3c8c79105ae0b4448b4791919e0b4c50c4781835206940cb819f0f011e3e142829f05e1001601e80048f1b0364081c03d0206377c1b047878af215ec642919b18e11e066778beb025a316a315c3df19d508d6311862b092e183c3c082350f0e)) (q (ReplayFast.packedGroup 6 0x5ca5fec34507ea17e486c814f211a05ca121c451185643c423b90e522d60f7419b91cf019e03442ba822d05da094c19b85d50f6e45fc3198b83060e1e2c12187ce88a315d440b84508f9f210c49b90930f9d114612c8c2b21e211dc872916b07ba0cdc8e780d1045a2f6c020807f00b633cc61e8451038a05bc3c0c9a31fde24da228ccf3187a45ac116834308a229fc610878117f92f6e14990db04ad11de61590f1019e0344116801b00ea01dc36b82990e4a11dc5ed8c01868a07aa5edc2ed09ea46c426844778aea11dc40bc5b1102d11de0838259239e16fc2ba8baf212a049c2688265204a1a642e9838f08a228fc6ec8c7719f22f6c687445188ee4c1c22883cb17f90e76943839c97ff0ddc6794bf98c9e006c41c471fa1d21c7a5fbc4ff194a148a5fac01b0fb12fc682a84bc97d7045c3084be98e1a43da5f3c8d3143a0b1c5084789947e1e249478d8495ab0f246cc4825a1d241a483a88248be70f142f948bf809e2b5445f4be591d607944844be181ba04325d8c8f70c222b925c9c9270c222d4253fc1010f5b0f2c49b478b838a1eb23c4ca3f1b0a3a049548a7e8947128c3c4878a89472ee42518bb094932e4c5c4849d136d291652284a1146929165088a3f149229140758a16948f05a46b848d78c8a4a8a250ca4909422572251c4a30f1226ea2b2ca5311ae28845218a4705c215925eec90322d6005c1c64bd986f6119a5ebc4ab12b92f565e88c550eda24845e991e10a1e3b8255ec3ad128124de511893715792f4e3d087e1007e37ea5e8cf871c86086c78c46cd89fe1b341af491f991a2f1c16882d9123d2f1e4798b08978302543f68cef00e230b49774bbf8b6e14725d3c5b70ffd2e961e48fa11e72399a5b7c8f32392213a5a7c1f71eed23ce17182df11e52c5e1e5930a92430f241e58e40898f131c6fd47eb8fd61d72010c22d05e61ddc26b8abd162e2dbc4908a2300422d3a5d1c4bd09592e461a18070970f2d845b982010f752de65b08b7304023a2c7a88d511ed52dce8008fb51aa23af25b0cdd51b0635446de4b5d92820e325aad2d7004d28ee51d8f54967743a48348b3b01a500860f280209677018c86984e707192ce615b8b9105712ab601f8aac966328ec6b44b2f8dd22b3a589cacf0796405a56ac50f15a92bbe01f850f15592b56291913d159d2ab60fd87a095331404334406b80d611aa51dc0330f35270e15282f293471e8c0a688428cd300c4334479b84021e6a4d0c3c507f126760e2807e8b1f163c7094121917a04821e7c845108601d414c4051879e01423cbc1db206e13743cb4669840e19a24ccc25923c1265e28381f922b10fe61eb83f9170e3bfa4c6cee71e56023479749619e3e023478e49539f323e5c3728f4a927f3bd477986e588ea0f5c372493d87820236297808d07ae40e423a493783ca2c5a492cdd9027d211e29f90e0908b2114423898d063e268a48ec5bb08cd245e97a891c905f0d0c17f882e919b083c3f684cc917f324410d8cce9157398c79a821b1f3d216e2dd812510b5229e1db8d5890b70adc14188ae90af0e141c3885389ba475a428cdef101e4534457484f9192233416a88d4909b282446b82db14a521266cd858d038607ba423c3110656265a228c45116620c7c5ae484586520cd418e8b389087210c5aa831f165d210e1958311168121061b28292907f0c8c1978331134520f62a185490d0620623fac7f1056904c609887f4900f28ec50b895d0996050c36389ee8b9b190c2e64427884e3b620d2c34301360694403483b98c647ac3a148398df6174a410c64b1042026a41ac3c11cb520ce2be85509063433c2ea85b103e920be038882d81ca1c6a415c57d0bf120a61cd916a86cf0d9c413c443072113ce2a785470fe1139627984e50aa11fb600b87ec904b018c1c6482182360e2c2d9868a903f0fc484a481d875a0f9a311c6510c45206e02e81ec90331fc404d481785ce175240ac8d112ae03cc4fd48139e363c041368e74902316c4173831a901f1154936480d8136070c3f881f4827310b409c480b827210bc856479395d21e4c48e48098a66201e2f884f8900b03dc09c48038e8216dc27c40ff8c7a03fa400c46d22fe11923ffc37b0a3904c64558d63026235ca3fec36f24951fee20f842f1cc91fe612290948fef37cc20e8dec8feb22ac6b647f382360e223f8c5b90b6a13e2249c36f06da124a29ec53d01351fb600f81268fd7110c04d47e98b9e174404d47e7887e16f23dfc3970f4504ce09987be8fcb029c92047e382361a2a3e5c7cb0fc640042e38ff88fc717142e48ffa8fc300e43d047b19ca21ec46f547dfa0423fdc2168eb88fbb156465547db8c9e1f6637d85d48fab029405088608fa3041c36747cf87823f223e5cfd11f9e170c7e541758b8a13f40ba47c9883a3d8a3e3c60f0c4e147434147bb9b4a3d4474587bb1ed51f162be84d90aad11061ca844107311ade6f58e531c621adc21790b305351c2e28c870a8f870f147c647c18f4a15423dfc12d1d7104be6e1812f1f950ab60f1810106ca0ab42be84f888e311c45c947bd8cfe2e223ddc0330c8d1ee639a82928f6f189c30e85d48f471edc3d189988f6f0cac19489ae8f6b0e4c82a84b88f671ecc1958329137d1ece5b0833513391ec601e87a08f5f254c194832b12c11bbe2b791e28dcb) (ReplayFast.packedGroup 6 0x11c42a0916b220e024c41784d700e2096c08a8ae512f60ca45d8447198aa11c412184d70c2d11c6000859d108a3e9c7528ce31c6e01447e343f9809e0e3c679807700ea4694116802105da015c06780d10aea15cc00d84f506b61c548e786fd09861edc03091fb006a1c4c09ac4c301060bb47f78471102a1ef497588b480c314d4416404f845a008417680cf01a215d42b9804f0eee01842a09107105e096c09a4061845a015c01082ed009e1ddc0688077019e18b4085880f17a20fe42a485750ae6006c03086830d16026c2d98e2c87f331542e18b09107e3a941408f0c809f08b401082ed0bb1008602b80cf01a215cc00d80210a86152402783450fe20e4c2d085eb07f2439419b815b00e208d414a82a105250fe6010804f068a150c2a4801b0fe216842f5857309b20e4c8838575107a204402b80cf01a208b403b8bff23f2054c1c7851d17c2368a1e1cb171bee37fc1fc8e0081fb394c72580fd1bf9054e1a2815303e232c41e1880f9dee203c71382191c09203e10e821f1df10f0e5ca8993079a1f0c72483c31c9d1f0e10d87c282a71ffc01a8e2d1dee2e946ec8b56809f015c453862d02a60cdc53f9175009d18b634c822d0eee0bcc6088ce5043a32fa0a9c07700ea229c34c81010c5a469401085490a86015c2ba8573003615bc2df8839101e183c1c7868b097647546798153189e22fa0a9c029187a054a453d1a5004215242a1805701a215d42b988a721ca0cdc8b588bd0f5b1ddc11682f3145a0f743d684c6926b3f2c71f821d1f0922f600d88390df61f643f483930bd6179c0ad82350525229e11680210f9e15242a185750ae6006c03a81ed101e01841c78bbf08cd20b661e8127091b1fb40384061845a0bcc3bb8bff00ea07b428580cf01a215bc030848d09ae2e547ad8fe309ae2e545568f1480c30bcc61e91f9178216dc030480f90720e3c1ad47cf8a92150c2ba857300361e94341868b05e6026c2c1828c8043015c06780d1045a1bf401080dd22e91ee64078ef68e271ebc38985998b2e1662389c71306520cac4dc471396ce0cd44cd445183f62aea121c54123ea47e2010c2950aea08b402b86fd0042205c121833721ca033c068829305420a8c12380710b4221140ad848309163fbc3d38b888043090c872916b066e473c02b822d08a21c4c3d180208e270a5415d8c2b0486473c872833722d6114487883dd045a015c37e80cf01a2019c2b982930eb2095c260871308aa1fa418180710f16045421e8b930f0337643d94713866e2dac3c0878a88a3048c3ac8292848708b402b80cf01a201d403b8243052a473c37e801b08a20a4a1e6cdfd079a3c922f9c1fb0be63942228c57505420a8c12380710afa16841b685f8848708b412182f30529090e03b8075045a015c37e80cf01a2130c121894108a20a5237ec3430d32211433ccc77182a086c66044518aea15cc00d83670b9e1fa4228857d052601c42ab836d06064202228c4610f710d9e1c88af70ba5090e8e7801b0a6a2ebc14987350822049c03883430c5a095c2488934824f0db4348405780ae19e42a485430486033c06885750ae608b42b7812708a20d9a36ec4d7126d114602082f5022207ac0708c2d0817096c5024367848608b42b785730aea034406780570a86152433c812705ea006c6ac88a703320534590825b0fea1ddc09ac4d715e5049e063812721ca45ac61e8135008222f403f927f08da016c77b8a2d136a4c1c4c68952826b35640bd819d052a136414982a305e5049e00d807500ee1b5c14c8725096a182c08391f90052026434c910709b201c49018803024d015e09a8057185643c412180d121ca0cdc8b583dd180a439411682f5185643c42ba857303320534590814f0562048c36e413580ae033c068801b00ea01dc14c8c010036034403a8077053203c402b8243045a0bd406780670aea15cc3bb83671612114426b8ae515b623dc57a840b022e06dc09a44518a6a15042ab8bd118aa170c203838f224a33cc00f8c3c86cf45b412d8343105a099202bcc2b21e2090c06780d106ce43948b583dd08a2010403f805b00ae33cc1328c3d00d61b7611682f30f9d11461b390e522d60cdc8e78c2b048603441168d5921b6053c2288123128234f4035c06b045a203c4218ef688a30bcc12b828a86cf006c61590f1239e090c06780d10aea15cc03a80770dae0a64392810700520d9c1a2807108a21c4c1469107055e02642be85a108fe17e2228c0d100ea006c03b8299239e15cc2ba80cf04861b5c392810706ce0d14038812518560aa42d0846708a1166658b821f0b311b165898e128b2f2c5c0fd821f0b170f0472e43fb88ee0fec58986fd1c8e4b247244477962e07ec2cb4451872212e436e847f12810d9e11682f3051a474c12b84d100e2228c1b387b4848703442ba8573045a006c12185430a921bec22884770baa0bb41a2883d0f8a1b14846817a88ef006c36b91b109b111462ba80d10486150c2b9801b0a921bec1c990e10cf222ec40890c523f2114419b846508ee13a43d28d3d020229fc6108c1b127a301a23bcbdb08262d6c84644518aea4314408801b0a92150c37d88bb063603442b9807500ee1b5c1c7846103da0a64305920b06b60a142c5868a848711dc8e780d10aea15cc19b845104860d142d883a70afa2ff40a68c05a24a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2db47f7919524d1022e010806b0ae6150c030801b0a921fc41c99107068a13642d085eb0aea20f42b780c7072a2ffc0f891f9079a0f7451a8fef162e087c10c8317166238aa035c249045a11c4205847100424a1c874806b049230ac0308345045a28cc50c8a23011607c482d8cf3002e0e5c5128c3d12aa02943cc408ba50e2f240f482b7145228c42d188cf036e0b8422d85cb1e1a022c4d8447180424a1c874806b049230ac0308345045a366c0f8905b19e6005c1cb916b187a1e8c12192b1162e080c3e18bec80d701ac1248a2c80d7008494390e9049230ac0308345045a01ac23887bf20b511c61248021079a15042cc8b6c80d700848748249185601842ba92b703e2416c14f8cf3002e30f48b5830500d6205c5b68b1703a22baa124c06100420e64124839503e22f2494381e908cd0926010839503e20e646158061045a4a1c12483cd220e2f7423085bb1671092601090e9072a07c40308575045a006c23882f504921ebc0dc81730212041c3464249845a006c2ba802100c20e540f8847105ea4a1c8748399068a247415c85a104920a142ef80471ab21b3c06981ad146a293c5eb9105143911c69438399072a30ac06385cf102e118415c8411104a06e426188d3010628fc4028788879b4adc0b4d2dd255a08740b4406189320f3403080210aea08b400d90e902b21ddc2c188490c4e11c22c1ca191446135c2a0908b04860c4450a4499845a0bcc1e685430036152437d847180420f342b98393220e15240308575045a41a487492870f8a28b423881ed205e005c1cb8cf3187a49a423bcfef16d911c61ee8ad5126d0f360108c2b03de0f346cd8061045a15bc5198a191446424c19584d70a821b12205ca33065628621e6c22d05e630ac1e685cf03de0184516802121d24adc2ba8573045a1e8c42181b90f6a05e21e6c021045a0bb41798c2b03de01848748575045a2dac2e98627079a0a141849107101e002c42192b6879b43a46ac829308220d643d992b7144d0186030802120d10d3e18180e904ad090e71b8f0d04363dfa09ac09b1006119a030c13500c20084116801b07320e540f88d9b02b21ddc5ec85490a8615d42b9801b0f9e1a0c345809b0b061d04922825b17ba27d44fb89eb06224a2a0acc5490a861f6a0a9c30b069d04d60108399072a018461581ef1b3615d42b9822d00360f340a988a3087210fc1a787b502b2090c36b87af02690f361e6877700420e541cc8061185607bc6cd91cf0aea15cc2b78153087e1684146829501c2095c3da830117a9054e0108c2b03de08b42b78152879b00841ca8061185607bc116856f09ea054e5ee8152869f167420541539b3620940dc87af17ce1b12093c34f1f21018601085750ae608b400d82f300c2150c2a486fb10722ebc1c985a109b211542f5839503e2006c36b8a451b322b545244061845a0bcc0108c2b00c22ebc5ee839480c308b417682f31856307c8e785bf00420e641ca846104b2031c1ee88250372130c03091a90f024adc51a8a3f079a2f3c01f90bc80c3096414984110f121e0495b40578ea2135c30b404f8a6e4422010c5750ae608b400d8021009e0d140308337024e0bd402b85430a9220f43f884e90726095412d8aea80af0084116812705ea0184872916b01a2015c067804f068a18e42b78c2b21e22f2465a8cf3187a1262093c061066e4394027834500ae033c06885750ae6006c2d883a70afa049c41e83930bd6056c2ea83bb00e225040928cab054a0d6a093c04f068a15d42d885bf00c243948b5802101a2015c0678639045a15bc61590f10ba611c40828a2d07ba114497c84771cee3c9c217850f0d99018601080d100ae033c02783450aea15cc116801b00c20bd409385430a9220f43f88bff0b421f141c985eb220e47e40a9838f0ea6119a093c04f004208b403082f5185643c45e48075024e25041c684670721126617a83dd093220fc3d78597178e185a24cc3dd05ea1b1431a8b170be61f0c4268deb1ca6418c3c34127985643c403091cf004208b417a807700ea013c1a28057019e034400d856f0a6a15040938071023a12641c78cf30486211412a825b16122dbc362c617079638da24cc04f0a820084116806105ea30ac8788bc907f738b440740618042034402b80cf009e0d1431c85750ae608b400d85b1074e018441e87cd072613642f58bff220e47e401a89251fde29244058b8880c3015c116804f0aea0d142d8857d0042034406786390ade031c615855721e213ec24c838f19e6130c03087131fde28d41fd86c48917055c0aa85f887f30d14330802900e203a415c4061a39e150461e824307ba007c42282550002018473b8f0318ea3ca478e80511bf9018641184511409013e010822d05da469402790e522d60f7403083f90eee18b424586dd0aea30f4091847119e617ac08d448ba34a45ac1ee8c2b0dba11c606780d1187a048c6798cb5228610fc038848b0b410fe68d2804f21ca45ac1ee822d00420bb41fc90930db90fe62ba8c3d19e62e0c2ea4061809e43948b591a5045a008417685d90f59013e8d2822d00420bb402b80cf01a2019c2ba8573003615bc03a8077009e11541c78cf307f21ddc316810b08e2018426b861722d6441c049882f2131185e1ee8bd10a1e2ab46fd8eef043a3c32030cc3d23f201842f587ea88e3) (ReplayFast.packedGroup 6 0x13c01a80210a9615142a685750ae6006c2b780c707a2092404581ad22d6441c869801701a607b40dc87f117e106b658681ad09fe0bb43348310849307c4045d2b71459013e24c8035004215142a683bf0aea08b42b780c701a2033c1248cf3009e0f4c2a08b0d09fe0f0c87891a50a16070c045800f0056010437383630f4201c437182a505561964121828b0a461e4447943c3961a0f742878aad1bfa11c43f043bd9eaa07ec7e7404f80420f441248035077e08b42b780c7009e2c340d683bd09fe00fc67690f1234a1b8c28586590f42148c10285bf04860a7c497829305e90ef658683dd15de06b2124c24903e200841e9854107ba2c34287805b006a0efc2b780c700fe00ac23887a0875f006c0bc817b00821c92124c1f100b6033c0688499006a00842a685750ae6102469e91f70fe6092409288af00e20c0c2419082849300842a68545006a034406783d10ae6102402d84990aea1fcc88483af03e20efc116856f0492120c25e4249961a34f4285801b00e202643ee802b04921e821d7cd3d09d2006c25985f9029a099404c8d5900821f721b3c37b06fa124a188ce4704363e2a176cd6f043636c20d6cef11bfa3c744d08f1e834b381c10e8efa82ab087c10c8e28806b00842a585450a9a0efc2ba8573045a006c2b7803520d24a1c1ca81f102aa1fc415c85a1056e0d943be850b0ffe08fc1e681ad0dae1ebc0d241ad847e0f3400d802120d215cc2ba83650efa43a42a6822d035a1ebc6ac8319050a37645028331148508fe1809106835b142c2ef83bf0ade4adc11f90830602069658687a10fc200cc5f64155806a0e540f880210a9615142a68575045a06941e9854102aa006c36b83cd0f5e049c1df8bf505da28fc12c842b23c23ca20d2c035072a07c41cc90e920d200842a685750ae608b420481a509d2145c3ff811b035a0d9c3d781b9096635642338b3b0622420a1b3c40903e20f348838b3b20aa351a0d6c575006a0e5483481a50236177c2b9851703e21ffc28584e9004215341df822d0ade4adc11f9083035a1ddc1798bd31f9d06b611685730a9a177c11f8409092e43a40ee84bd035a356459d8311860a40a43db423f892e12cc97481dd943a441452741a5806a0e540f8839921d241a4010854b0a8a15342ba8573003613e40ee910702aa16ac23085a1104a0dbc6a3415580420efc116856f0eee0bcc30b4035804215142a6857500360344067807500ee00d48d390f103da07c40e18bff0722022c1e9805700e2049415290cf08cd022e274801b0a82022c24583af00e2420c155830481171984373807080af13a4245848300520544841405383320264330403580ee01d406780d10042152c2a2854d0aea15cc116801b006a014c14b83450fe20fe42d0801f0b0601c409280570a82441c1e98301034a11ec159851d071e022c0aa92ef0aca0cac50e40a9807202a42f2415585ea0964716831701b63cbc7828f3d1e62381422286bb0b220cac5af40db843e39a40fd8e188117152c2a2801b0fe2174a02bc053068a033c06880210a9a15142a5801b0fe2168403a807707f2160c0388035077e15d42b9822d0ade02641e886d7108a20fc3d781a5060a14741508247071e185c2ec8bc680a700d403b8075019e0344010854d045a006c029819d06861a6431686fd079e1b5c1e880990052041c8d84053806a01dc03a80cf01a200842a585450a9a0efc2ba8573045a006c2b780530b42055406d83d10812022c02b87af06220a64392846109a1036e2a585450a9a08b400d83d30dae21142f891f5034a2ffc3ff83bd003e122c3c5408b803615cc2ba80210a960344067856f045a0efc2a2805302aa00d498383dd018e0f4402b85d3071e24fc10e83c280a7033c068801b0c4e200c37d875105e6185c8b58093091900d603b8075019e0344010854b0a8a15341df85750ae608b400d856f011612642d0836707f2007c2c18071024a00d42a0910707a60c040d2847b056614741c780530ba60bd497782590cdd014e159910705ee0a5c06385d305ea09642058ced0dc21ad402981fb1fe617a47da40539ea23d8c2bf823e806b12641b380cf01a200842a685450ade08b41df854b0116168400d807500ee0fe42c18071024a045455e80850bbe15d42b980c701320f441d786d7024e00d446085970a3a13e40d28587100e0f740e0845125f20c5c6fe8f1d1e423c0c215835f0072014c06d907c8b2f04941c7880f08e2002a2c1c1990916161c15c44998d3219e21b3c56f045a00841df85450a96022c06780d10aea15cc00d85a102aa0d9c1e98583093233cc1c8835b0e92118400f80950f151266116801b0ae615d4010854b01a2033c2b783bf0a8a022c0aa84990b071d44179824289330e3c1ec447187ba1144205cf271bfa0dae27f8b1286cf006c2b985750042152c06880cf0ade08b41df8545011605542d0807700ea15341e8840900ae0c44230838f06b60dbc25e829906531c9426843118aea01d41b3405785e6015a0aad16b220e007c0aa81a50ffe1e2a124c3dd08a23c9c78f8dfd0a1e13fc0ff836b1e1a1b8c1798659106d022e00d86fb0fe21d44179806b9eaa3c347e7850f03f62f4a030c31106522642010c02100d615cc2a18061003615243f88393220e0d1426c85a10bd608b4874808b145a0f340f88cf323f2)) (q (ReplayFast.packedGroup 6 0x4a1c11682f5050607c4179885b231e0e340069090825f07c41bb9287128208b4179834505ea006c5aa86ad0c4e0b243be85350a12155a00ac493002a009c2364015a3fe124c03b8075004e08b417a825905e60d1409780cf01a2008400d856f018e005487889c309d201c41b6846708ee1d5200ac3450932141c349803f0d3a119c37485bb024a1d541b18acf167201c400a83c9062112667718f271bfa3c7427f83cb159e00e437286eb1e3e19c42a091c11de1124e0108a8d072204be013812f071e11b223bc245082504be8ff802703e200849128a6a804f16fc15d812f004e0d2495b847f21d90d26116802103c607c46798a8711ba29ec1a48a56804f11dc0978021045a118401385bf08fe122e0f8839488ff096495b81d905062de223bc12f004211c2097c12f07b30084546412f87b204bc1738021045a118401343d987b204be22282bb045a0084033812f150111c61cc8a8c87b316c41ec444588aa00845b58728881700844f14349836e33c48358348832f00dc0cb43cf879e2a0c16e88e2879f0b7c17188da878720941ca41c38202070a188ca8112d62a9c46b8a768593192c3f18cf2851722bc0f88754825f23845f58a6c820b11fc25c408b955223845538a9d24aa25aa027c775115d00d60108970804f2a044708aa114ce2a740db84d2804300848488045001e47fc116916b21d2022c6ac908b1326022c2a68543006a00848ff90692122003c8b58575045a00342b98509038e041431387f1104233cc61e80270df61de41648fc71f923d5449e8f7e804f0084284808b0a86071c08287f1009e009a082c02123fe1424848800f0116153401a90690aea15cc2d087c50bd6048c23b404f804214240ed828323fe4244045854d006a0964022800d0b7e20440f6804e811700d401091ff250e43a41168105006a00848ff8575045a14248488045001a071c045905b09ce0a2c3ec846d025d0a2e0458021212200340f680350a12076c173846d0621022e01091ff006a08b428481db212200ac2b780c701160f0c1e7846910b61d4414543cf804242448ff83c3011600d41168045025f1f2c5188b5312560b7409743c3811600d41888469004214240ed885b004d0c460109091008a00d45a38b74811700848ff8035250e08b4848802b0ade031c04581e921260a2e7aa8fcf1b8613fc3cd408b85160efc2df802123fe41a42ba850903b609648488045005615cc2b7828316c22dcc188857707e2022c2878f6b1d1a4b12188c0210a1215d40e3828b0a8a076c41c9091001e45ac8ff90e905060c1483486fb0b420efc01a8045005615cc2b7877d0bf2142c1ad90a7011610e442b428b804247fc8749091001e45ac2ba850903b600448e78557102e14cc18582570b7e00848ff9091008a00d428481db04b2013e5b68a2d16e62d845c38201014a384a01ac0212122003c8b5804f23fe43a401a908b008a35641168992849313f43cd40358042424402291ff21d2013c6ac8395001e45ac116850903b600440e38035108a47d4182870706160a0c123877d0f6e0dec3a884150cfe1eca027c02123fe0e540f8906921d215d484880450056003c2b985090ade3564027854d0492142c5ff8517023630f43e285eb1fde29247b38dd103ba3ff2124c249009e00848ff90690aea14240ed9091008a15cc0e3868b107a0d94013828e8493013c2a685430042424402291ff072a07c41cc90690aea14240ed802b0022003c2b981c70ade1e9423085ad09d2142c5ff87c5049230f47f7404f804242448ff839503e200ac2b780c7006a0efc027850b05161e846e98f69009635842819000851715bc01091ff2122004401580450a12076c1ca81f1006a0efc02784e90a160dec1248517250e0a2c6e98f6903fa2d547e7428b8ade00848ff9091002200ac022850903b608b41ca81f1006a0efc02784e90a160dec1248517250e031c27f828b056e1d4451d8dc285170084848802b23fe0e540f88035077e15bc00880450a12076c02784e90a160dec1248517250e2d52124c5bf212a022c12487b111a61f846e98ebd025a3f3a124cbf71ba63da40fe8fce811716fc12c828316c22dcc04581dd84021e82045cf6b0f921b32027c0350a8a00848ff839503e20e6483485750a12076c8488045001a15cc0e384f906ca0a3c027838d10b61184013404f80424244022857523fe15cc83481c70a1200d42a284f903b60d941478399072a43a46ac81f1045a09642b780bf205a102493988c10b7e1fa42518b6116e6177c7b3820103b900d601091ff072a07c428481db212200346158557006a14d442d8b5c806b00848ff8395073241a42ba9091001a142461591cf0aae14d42be894115ee1f9a010c03500421534116804f011643a4943810580361e8c42181050372356413281090fa106b66ff821d1de5022e11680210a9a00d402780d113461e8c42181051ab20d0c084899c809f013c010808b07a615042a6803521d2465451683cd03e22c3494384990a9615141df85750ae608b400d856f035a1fc42d0824908ca10043aa877d090a4a041829082849300842a585450ade08b42b98575077e00d424c804f21d24a1c04583d3232a15045868a2d079a06b40f88bf90f7106b60f8854103da07bc849800d0032142c28c8243021a14b417984530b7e11943ef86cc8117) (ReplayFast.packedGroup 6 0x28b464682d9125503a6074830a8e23193c11b470d8f563c32384cf151f9609f47f246fd81ca0952373cd731b9e08746da42bf991a0b6415f41e783ce1b9c0b08e7b1cf224f473846e79c0237dc49e8dfe83cf37d40b08e6e81b306bc0f340d781ae03647de4487824a1d54038841308fb11f424383d28dcb181457e458389de160a361c6c325fd0cb649380f3135106ce19681b28dbb3bc44b08ee28d871b0c746434b869624c236bcac311091b562a682368baf01040b8816f0bad1b361f68b9e8d8b2bcc58383ed15f11b0e98088de8d7f3bac78e8ef11dc624f478f46bb9d2a3a2c759808d1d691ad60fd8ffc8d5701dc06784ce8c0b2ea4302458b8796162a351c0b902e515a61178230844702941114069833201a2240c3e5037e15a4240469986da1252349c7b315391a2e13d86928c632c243188b0913e60b3c464467d84aa1d9c1fa4679a0ae0b2c537439d80520396072839c8cdf111c21e83908cdb11bc1c787548cd300542f885548c8f2e9c34141398272202a30cc61911a118c617186308c8b275c5488521151d0b461688644876b14e41da448989120912322c8f705ba2b92320c0e901ca2e44128453d961227e42908aec877714e41dd42bf857e2432160cc8d0582284a16bc2d7154e0b6c16c88c685af2c2450282e311f90b4616b82d11231008632680208a7314e429e44358d3606fa207c479081d0f661ec8791086a2b8a170c91f109e190417092468c832dc450f41a9803606a231cc40f06b1116622c8b028c630b34477462d868a16c42be46178c921f62309c345103118461df85f989860d222f9ce6702c23b422f8c0a709b117a625a817a8bcb0b8c1658b248bc30bfc8ee82568b97106c80845a38a0219b2162c2c5141d16663248838832b06540b94597863601f22c1c4e10aa1014675c8fb11ff6341c72680511fd915fe4ee89e9118e279c4e892511291159637983e88ac300e438c4523a106070a28fc0112145060e24d818282a318f40a8429980360a6208cc1af023113d628b86a289ab00543f244d3807a191a25cc0bb01a5123e0228866872f17c41cb415782ae123a257c64d0c6112ae01f9184894f006c3be434f8b0e0d3a251c5490a86006c27c41c383c6070a117c015045d0fae01984ae867f0f041f541e7867e079a0a8c2cf158d03be0a880ee823304647ee449d893a178224cc34509a9124e91d86c288ff08f423bc4a5138d111611e89ba884f09ec13e8eb0879f031403843278846109421342c596220b12192c325079e0c9c1968982886f09f41338f06886b0b7447a442996ce2d642528b5e87fb0ad491d866087b70ff41ed42b18fea0724158434987920d22205c4e7002e416a1fec91705ba0b8c5b243db943a293417088d287b31e444fc43cf95d20ccc4cf4325938e2d9c1928b0a858f115494942bd8f260b1c47e82bd12110b1e16382d315bd0e760748070872f093418342c592320b14483435180361b3a11ec4a709562ee20d9c1b304790d2e5cb89b70e962e2211ec64104790c565dc8b45062a2d7a122c2450a490d261e5883485bf0c9c4f4422d8a92192c34586830e8108ae401809a829b07bc42981ec825f017482d40b9829e0532045ca6d03ca296200ac015081500d616882df161100862f5809a802b0f641168021150200540458021045a0f3c5538a5911c200d432281b722720d4454d86d50ac202e4355822b03c607945e48a6c802b00841168a810042005416e88e0802b022c00d8159088a022c27a8015004204bc4708aa115520d24193831514ce0e7453b412f811613d40108a5911c22a845548a6d036e19040f2907906a1022e116802115020f64097834b072e08b417985bb05ea005404580a70726264a045c12f06960e5c010808a872f08b41798125068a0bd400d81b9072e06e4067807500ee1dca1cbd28721d2034c0b9839701760ef6083810900510d2e09782bb006b00d40108aa714b22384550834b0c8a06dc2d283510db21b54386874f0d5610dc388836919e233cc54d41f99b2e0f6c7b981f91e750d2e55388e1154219140db811921f905360ce845f029a20aa097c3d90042111452c812f175e008447082bb15420d241ca82bb0696173c01088e1154208b454081b7002a0da41de8aa9002a006c11685730726136436b8992877b0aec193864114ce0d4417386d917d229b21a5c02111c22a841cc8349823208b40108a81036e005400d806700ea01dc09e8a9d0cfa1a0438486d906a2184c320843515520ff41ff8aa306da17ac24a8cb70a82422c4c941cb80361b5a097c34502020794536401588160054010822d025e0f3c71b80c71f9e0f2c01c84ff159e1bac33880ab238202247bf85411f9104be097834b002a08b4010856f018e29ec0e588dd05ba0d221a5c64f002a47fc0138059106104be00a856f018e04bc24581ca86230c441a58f270406374a1a5c20504123652188cfcf1e1a081c6e141cb83960b261648dd303fa3da2164c20903fe36920e5cfcf1b8613fc51d412f802a193c03a91ff1062009e0138f0d1dc607fc7934027877a08140fb8f68802b009c11682f504b20bcc0978015057600841a492b703b2216c1418035151611fc53d88dd0b4a046432281b70696072c30885cb0db2147c10086bf1ed63a2c7a8857b085104be00a8395002a009c0f892b7025e))) (q (q (ReplayFast.packedGroup 6 0x36741338d908c333c7c77f8ef08c233cb46ff8cd11de510de21b8f4104c63f0a2fcc6270c5e18cc11545ef8a6a1a422f2c64104a5175617285688b7b1a1c64e45ad9e4a39dc0b18dfc82a3293443b88d31422293c0da81508b570d7438d86048a5b40bc1c841e3824a16ec3738754820307bc0e185ed03c604040f781ed1036070c00b80190d95128618e8335168110ee981842f083a3b32180c53f06021e7421943df86de12521dcc76d0c6e2c221d5c7fb0fed0186030929d13350e9e065879a86c312a44ae418383063f9a191c19b06090b7e5d68b9685931d044eb4241848209e41308ea084833afc12f8fb6811f018c038808f0051085e10e91c083fb023c312415382a626920d0c43f0b79054e3ea884a826b10ec296413393a227a44e989dd13c20eac4ef406b80d6193c09a821703fa04cc035864f0036366c15e834106ae1c3c0c7857302b206843db81530a82184451a41fd80d6006c0ac81fd00d615a41df864f0e1e130c49041fd83fa085e09990ec83fb01ac00d8159026607f42b78d9b0f860c8c4e782df13a907f6035801b02b201ac327870f0ade366c3e1824103fa27641988a3883fb01ac0d0c64f0baa16ac2d684a6826704cc035864f026b16c42ea41338e2a15a4035801b02b24a343278e7f06ae063c8bf85d50f6e16ac2d684a70266366c160830b17ba15041ca8611144504ce3db90910a12312c00887d90c5a0a3a08dc965064229c2035c06b08da0e9a035c06b07321f7409981350ad214241df83950aea15cc1a0870f2122312c00787e10342150c251811b06ee0ee41a441a1877e06842ab413580d60f6c1cc87350e2a0e541cc857306c204cc6cd80150aea1c3c03590470f520efc1ca8399239e068408d8349052a0b042a091a923ea04d425087a902aa381a0d0c3bf0a6a17e2099c13300d615d4876801b1b36186417080b70a8a152c1ab87f124f9014e0d08052826b26f41ef41338ad201ac09a85092122003c8b585730aea1c5462587e1072a0d5c387819102661f7c51a8217073104ce2f282c903fa087409984a7152d04ce28b82b7026507f66bb820903fa3d3209ac06b073215d42b9871508ce366c5e48751052a1c3c51a854b02690f9e9398c3c86c3119c00d837b045904d62a68c4f02690a060488070842f119c09ac545072a006c1ba837b04562e8c2f784a680d701ac1df84d7124214d408dc715073215d42b9801b0236152430581348237130c641856880d70e5410b90ed1b361f7c2b490ed0e2a15d42b983570e1e06442b78d9b00d6090412d83650236129c4ab832f13b1046e6cd80150ade142c28b811b056e08fc140871b01c235ec3e487a1043a032c4344241939e1ee450442178e2a0e542ba857306c2150c3ef8d9b0fa242446258787001e1f8414784a306f6145c86184d90726085c12043618ad21c541ca83990aea15cc1ab870f031e064c38390910a1200341b08c2b0aae14d42be83e718c10d862b985750e2a1c3c1ab818f0e0e312c3f083950f7e0e62120cf8f0f021df410e808706c21bac3388cd104823ab23f0c365051d1e863d08e428e0f15bc6cd806b0fc21c1c4ab89d9066a28e23f0c56f220e278c1ee8bd10a1e2f4a383c39507321c1c3dfcbd9094d0c8e3df8a21064628223efc54d14691f7639a80b68fa33fac7b082011b911cd65e484668ccf1cd433347cf84ce09fc74f47cd8266278a3c9c79311a51f267c38f450f0e29ca3e1cfcf1b863d540198a728f7f0cc419589f68f7b0cd418f89508c630c745a642bf866a0c7c4ca40b7816e0afc31847a58f4a28d23dcc33512991ed63a4822a8f673c3c7778ee1011a3c423d8d1e11e2d0f7e7288e1307be35ba16acc6517390b0614691cd052902de1608630806b00d450c89f905aa28c205ac0b5016d1ebe4c38b748f5b0dbc25e47a594f221da3bacb0908ba23f23b9c773014a028443147739366027444e46b38d6608a23a0c86f013a25521c2d14d07091c2607282528cf315f42dd838c806b00d45a982d915c504c60988470874f1c248f985ad0c9e2da484283a70cf204c40f787a513c51c2633c801502620e6448d8dc513c623741718a908cf304c433c874123e51b9e24480708cf304c491241338cf21dcc47141318e1204cc1078775101e1b9c8488045126a1eb410481310732233a098c93502621b9a3d6ce691ff208747d1438597920e146558517056d1eae8b5880e82671dd43d28399145904c60988133025a087474c47a9814a028442e47a5a55e1ea43d28da68f5307fc0fe8dda8f4b08240fe8f728f231e4446747a385960b8c58e4799819621ba3c9ca11059e29323c8ca0d059e28c23bec77d0bcb359c10481fd1c35102e2f2893a841f1be42b4807b21c2102c107477385c61dca3c4c905059a24aa2dec09b023616f22fec00d0bf918b629b865106ae18b463d843285db087c1764787806600f46c047819f0e36bc1008f448efb390c6b682011c211dde072825686cf0d9c85547758bb20e6493f4773859a24223a9c2db14091d2e6468a4c85830b0446a82c311950b0616d82c08503364c6e4826b050236ec3d48d808e8316bc39446f38de6051a384c3990e111136237902f0896113428c916e8e3316bc8f94715868215a2388c6510e211c262ec87150e12487c0ed470995d61c542ec927f0e111c562ec871395d6) (ReplayFast.packedGroup 6 0x19e2032c0b900ca023c142865306820e641ca846706f6129c2b98840811f023c1cc839500361bb462281bb08ce0df412846ed8172023c03282930a9615141a08399072a006c1e98467189e0dec1ba85f90e921682047c0b907320e540478285008e1bb423381bb0fa11bb603280b9011e0a1402383d10a960e541cc801b09f7119c1bd837d08721d8a047c06501720c5c2a58545072a0b94817865306820e6400d829301e20d4c2b984fb02ba119c083810902de11041be8029011e02143f1815089f70d041ca8399003613ea0aac09d01fe37640aa4119823221c205cc0650a9615141ca82e5205e0e6400d9091050641dc006800f017245ac3d686ed02ba119c61c84390f6a1eec41a8a3e8f770c3454e8bb9168a0c7c3dd8b2303ca2b2a3dac8a1061a21da3d6c65306820e641ca83d308ce0dec1ba87b48ddb006c1ca83990a96003405c85450ca60d0427dc46706f61eb411540ff9482290c07f8a3c861b3614186843a81731bb421c897480cb0b94329834107320e5461591cf06a615cc0d085570a1213ec0328467087e02e40bc4065872a40bc1cc846706ea10e43d2806515aa1da46cc85a902ce26ca27dc39507320d0432982e5239e15cc0d083530986155c28484fb02ba473c1ca82e5205e0d041cc801b103a041c084816f08ce018c1ba84410052023c04287a50fc716a41e68706834314cc0d0857c8cf30d1461590910a12003433c85568fbb36642d492b704ce059c4bb8963063e261217dc9d313d2274417d89e686c30d84527449f810e1c1a23fc63d0bfd10a63ee89b7138e127c4e0434b888a10a423f834a8f5322841f78b9e86df026c28e836e894b2bf458584a515e51d8e3f184bc8e7f360c75e82071ced1ad67b386b51e491c1e56783cb1029162e34b865907062b9c38344ed8c8618fc4e54427a5d64bca139c4d7162e08142c5426f87a20f7c25e425d84ba109c139826f1e810d0e3b1873f04b60d0c1b2405789da015a3b1d16d04e9000e06f80028bc3024c2f046ff8ad61ea2010c341004114ee29d90d28d8f025437f44cb839a1d8a22dc4cb0d8d015e273805687ef0f241fb42ad839a0ab2089c45b0225215600d81588d0f1a1c4dd484f909e394a429c80f14cd213e7ca821b1e51213613a903504b51f1e2e485c71cda087c7a1473f84ea413412d464da60e079a188c67f087607fc74641a58c9a1f1a032c395256e0c44032873e82ab47846fe412782aa0694093484b9c8a3f4410e8f8890934b7c6ca48459fb220fe7558ace907b0cbc1998a9e906f0d0494c84af0c9a0fd241ac3ab019636123beca6112fa0cd458042518e4a05e2074c25301d209420a4c1770292053c20a45d781c241342c3824e821f175c220817080c3018408743e7989e0f9a3b4c62d0ed21df4573482f813e21fa416c42525a120ae29b9245220d208e9838450903b45e45ed43018602026a1f9c3f3152d0a0614087ed0245206621d92ff040e361240bc09d14b91e56050885e850317bc140812287e722041f98aa482ab055409347758eea2bf2386cbdf1e35109e79282771ffd09d621382750e1a1e5473b470d84e609c474244278e1a109c78d827f1ce917e630f85f8902b00e4629448b8916366a405c3910732016c85a425d84ba3f32404c809061509d613a826f04ee3afa403cda91bad09061209228900b039412740b5915a252c4ad894f036a02d208cc85d10ea21ac43c885510e60ffc2d3811881d721d4436886b01d621ca2e6c5210b991f7693287dc84cf099c95b48039b9a032c72547ff9c9e032c6e847fb86ee15ac1f147f78296026233dd1712491113e33d8e5283471f0c0d18ca1089d0f3e0f883ce8feb094c30247eb868620243f447e783760eba3f2c343049d1f8e1b683de8fc300a4060881c8fbf145c88f41a986b606a231cc011008218e23eecbb3172d1e763ce82f08fab06ec14c47c98f9222823e8c37d05311f26454849b114905460a88a3e8653042419447c38c8e08aa3cdc28503011e062f8860d0bf118ce0b885fc879f0f941f180c32595017602e82a5079d064e0cd819302e502460488c3c88bf0a84151830308be01c2133c6330f02099c3128edf04023c222b2c2631f7d0c8e00d83a90aca0c8c84145298f36026a060c0c10a511efe1f480c1024518463088f1c82db187c0b647b98f5e07e23d4c381177d18ce95b87810c65113e2fc844e87833cc420e8f3c867f0f2c1e0833e82e305c40b780708f430ba4236479d88ce22bc27887548f37070c2b6473b87960f0452345cd8c861cec2e646e78b864b1a301c2850c050cfe19f8e568d971b9c36545878b0e45c2181c07106061bf239ac5eb1775191e314864687db281c4fe83ed13f5148e291905a8c5b18b439a478184c609f46e082071f891df61038da88edb36646d48ae7040e18b23b4cdd70e6a081c383474187e2426a211d09524221fe220bc423082d1cd65c68f408e0f407420e90128b973bac79244238856108c2e546e7884610ac7fd46418c3e1902348d1f525021a4220bcbc3084a105c80a46cb9fee10947ff4691860e0c142c2919e8c0f181c1794687938e126c4e04445888a2e22320c6270c5e08aa31bc2850b7a04e2244c1f103de206c28a85190332066c244845289e34a048fa8768886f10dc27846339b3a3d0c1008eec8c5b10ac20d8f368c4b)) (q (ReplayFast.packedGroup 6 0x173c230800900ca46cc87680b510321cd42d08232816b0ba42e78649236643b411985a10ae617b42ce86e48013013c2b486510012018e23087228013013c00485690ca20ba40328c510a3e46cc87680b5046615cc38d8062816b013c00485690ca20ba40328c510a3e46cc87680b506ba16ac296881f01cd02d62b4865105d2314428f8067236643b415d84550b9e02d42b980c5103e1c6c09c860512762b7455a8afb111206d40f2918d22be43ba05acc510a3e43b42c1807d212a094c0f980b481cf1b0c57e40c58b4215cc8d283190e3602d636186e4801300242b440638c0a2812004c04f0732174403291b30b9e15f4230839521da0ba4817800901ce018c1198783010643b42df856f0ae645ac3a085d7016a10dc51f8ae70c5a0e0c39886e9079233b205ac0b513fd018e04181bb0f0615f40b7806309a2434c2eb823321da115424b8c39147e1684062831907c20cfc51a84b3026603ac6ec8803083a113a073c08303761e0c02b80ef0b06426c81480e681df15cc8b587410bae039e3b680b984ce2bf202bc15d062e05bc2d4806309a2434c30d83cd093d002602783990b9e11841ca80652366015c0738353046643b42b980ef06ee240c51f81390012104425380b881df28fc09c80090845039e174902f236608cc87683170ade168418c8a3f08763a346c28d7b074e0eaa02bc395009e0ba481783990ba201948d985cf0afa1184876835300ae08cc2d0857301ce04e408740e7801210440a490950fba039c077410fa56e2a7457e8267107a0cc41a78177137d015e11990ed072a40bc95b85a106321b0c54e804702d22f74869821306fe015c24640b5862e18b440380310b160752032c04f00bb0bac2b4404f846615cc08780b500ca15242a1864b0036017408c838f10161c5487685490a86006c2b4839b0a3e0bc48b587f1009e136441b41198ad20bc40d2860b0c25017638a810f016a01942a6854900b21c2c2d0839309b217ac4bc85690736147c17887e706a6048c0ad83e300b9043e032801b021e15cc2a185490bf2192c38a85a1072a25e43e140ff8e2a08aa05ac0b50732175429691ff101601942a485430c96006c14980ff0ae6068a07fc0b510160e648ff82930baa0e4402d80650c9625d43ef83930e2a147c21940b580ca15242a1864b00361c542b980ff0baa469405a411390460f7207fc0650c9615cc38a85430a92006c1ca81f1016b1f0c233408f9ade08047094065811e202c05a806505e902e630284a5024e299a032c06510520d4c047839100b615cc2ba8715101602d48ff839b0a3e0bc403c804f05460a842d080ff06ca1a8c82480b881ff473c12a86a323ea0c0c09184bf0852498c1a481271c4a18e454a404f8c0a013c1d08852816b1754179806523fe0a4c2ea808f0682194c1cd851f06a615cc8b5843306ca47d45ed80b9097e10a409380b481730e442538377174502d609184bf06922a5a047c0650a3e023c89280b500ca023c1cd916b071e1e7205ac065011e0bc414b8569073645ac2b9857506a61c5428f838f08aa47fc03382bb21e20a9c14f805909d230ac0e186a30c0a01e4584802b016a017406286c703c60f4c241847b017203fc08981191bb2240447d849d11f103fe584898512fe260407f897c8233181408992ff1bb20eac07a821b1d29044e3be8889013a1ada05ccb0914c229a443d8a6311b2258c831863d0362044a05ac4e909ba0c8c5de408f80ca15a41cd916b06a61c5428f91ff0baa469404780f1216a01040f08379000604340a784ad076e0d2454b83dd02a21b5c0f28b1e811f01942b485d5234a09641cd916b0ae615d41a987150a3e47fc1c782bb10820a4c3ac808f094e048c40e84c1069210a409385cb12ce3bac0f3408f8ae6147c38a857523fe0a4c21982391082469412c839b22d60c5c1c7856f09ce30ac5df851d077e10543139165061645c43b88141170a091c04786c30232055405a408f811e02e4438408f87ba09641a381830c9a07ec264808e848f15fc361912112d2079c35f418387ba22ac0c1864d260e1e34741418388a23c9a047d01706bd019603282f5011e06ec329834105e20e542b981f10306043c2dd837508820df44578783013603141b2830283070e5403282f50ca6023c0f8857303760d04178810f0b7622bc1b286a2821f119c1cc40ff8c7a418c2d28182811f0194041806505ea0bc48768399072a023c233837b087203fc3298341094e07c4457857306c903fe09c84450dca0a7c6cc8a3e811f01948768399072a006c02384c30a960f4427d406587320e54032808f050a07c4303408f811e05ec047806505e6006c07f81d9050a313c1cc839508ce16ec1bd82470a96043c253424787320e54233843907ce0d245c48769146903fe0328399072a03fc12382f308ce181c1bd824b094d091e00d806505e603fc2a585450fe2023c1ca839920de146c6d184a72122003c233810f86ea1ff425640ff811e01941798399072a0aec07f84550696119c1ba885b1b321e9207fc345054e368c28485570a661682047c06505e60e641ca808f08ce0dec22084a703e21ab205cc0ff12b1023e03282f307320e5461584c3011e02e41498da3048e0e641ca846706ea10e43d292b70d860c5205cc2f3068a119c30190d1021d023e28490770aae064c29a81370aea) (ReplayFast.packedGroup 6 0x6c01681bd0d1900b60ec83550036002c0be81bd0682007c00c80dd020e038c07080cf05161224178811f06be1184109826714b5002e016800b01b2037e7f4808281b30c64016c02d145900860b68020805b0d5406c802d00360a2414282eb05ca002c0be81bd068200542338c4f021a12242ac80dd01be02fc13e89e3024e0d7400d860f0c8e153c1cf40d985d61dec0168c4f078100b6144800b05d600b40e5846c805b06f40bc814b0ef61eac0e589d6801705f407881bd0576005424b800b05ca0bac1428289003600b408386cf01aa1dec09d89e3101e441c4158ed70bbe034c0338a4f149a28fc2c880d90ec217fa09dc02d068205f4005810702e20bac00d86cf08ce110c2ac816f01e217c4175877b05ca125c0de8341057619a464383d100ce02645268a3f220e293c2c880d91dae1d842ef847e81b31a043a7813b2462169c46540d585de292a016c02d00160a140be810d01be035406c42ef8c86293206cca4f2132257450b831d13c5035600582e505d606f41a0817d021a037405f802d0bf612f43cd87bd01b100b60be800b04b20b94175828905de006c14281bd0682031c001881b189e04342ac80d501ba033c1d3827d1b2a37f47718ef1005a012c17d43a7868206f4067827d074e0f24282884f13c50f2606392ab07ba278a1d3c2ed13c50bbe9778467037a0d040638ffb1e46141408685fd01ba07b47b292ab019e373a005c3a7023e1e0c00583c0823f05f4177846f05e2047c08843c183b21eac4f143a782fa0bbc63783a705e20a2c23343a7837a0d040be811101ba02fc0418015019e28b41cf8461096e01f41e1431982fa06f41a084ce82fb05f40098a2c834b06941c4417d874e004c4f1801306aa0104022802b001e00340de8341002a05f483a81a5071a10fc1c992610632026a1c9c1f1002a031c17683dd00960e7c03783bf0cd61bac18b8362834b0d0428b851323a201f426c81a482fb01041cc401380820114007817d03e20f9c009421383e2084c18c83cc84270d540de834120ea1fca009c04102fa07c41aa80450026003c00683410726150410992610a7e139c04d83b709de137c3798af707810ede0de843f10490e4e020817d03e201140158015018e0e4c1db83750b52186c07783bf238219c43758317159d0ede0be800d07920e2427384dd194e0d04022804103e200541db8393087210fc2a88a9d09b21db21e4c041037a41d21c9c3b7008205f40f880450b52186c0438467008205f40f880450b520e4c18b815d0e0d0f0691281f8876f0104238417d80824a1c0be424b8dc21bac81d86711fb218420bec041037a41d41d38041008a003c006817d076e092c1728cb107820f241f3d16b07990f26022800f001a1e3c61b8851101d0f0600a864508ae07e47fc8f3b0f1e159452d424b83da07e495b824b24590ede1d38041008a003c00682e903da4adc1258a8c82fb0e9c23283a700820114007800d08da0bac17485cf03da114c95b817d0496099c53343a780820e521c9c2eb01050b4e174856885a30b4450d88d105a627ea1c1cbc904ad02be01c80ae81eb25344ff88c91402280c07a83ff1d6d0dfe6088c73254a32fa1b0c25910990d7e2d7873c86bb0d8451f4351810204c21a7c0310cbd0d2e1f8822b082909b61368d36841f083c82f434796ea0c34516433f896e05ea19ec439177d0ce637f822c854f0cf419c8b0e83df0a9c0f7430185d611b2176cbed05da21220f0ca33144e126c5154117854a0a9c03886c703c103ae07584f50601036600a88c713ce274c4e889e9129227344f289db0c86169c2f18143022e036218cc53f04250c5604d82a70ef104260dc8179020e04240b84165862a05942f943159d7239340b18ff68607115447e877515fa22ec2d7845885ff154c29a86f285f701bc201866483c701f438e81e2804706e401142f59cc638cc41d8e6c857f144c82e41a38542068c03842a388ce49dc236417186a205c214fc82d078109f68698b050999092e8b5816882ab05544fc424792aa26b429089aa8473185482c41f3863a2b820f3cb2b164612a44c541e3803620220f0c5390a51075628491bc834b008425641a381260bfc8ee86fc82a303940a8410fa07e043a0c1c62504c609f46e0417785f6273a0aac9d7065e255208dc11b094226bc18f898e8237046c54941518e121d9c02b4149945a29f45be414194ba27ec5598adb027f07941ee41339ffa37441008f668233140c32d40e781ce1b02087c39709f103be54b865d154903ae03880e50bc1039e79f81f71ee9031615f86311395022e04589e2816b0274047c08f1ca1019627f835e80c7438c85540578fca1c6a027c7151065002602780090c92018c02780570ad20ba40328c510a3e002432491b321da02d41ae85ab103e02e61ac8afc816b013c02b856905d2019400491b3071e173c11985490ae646940d44057809e0024324806523660e641ca84610b9e015c05a80b9046d02d687682370daa15242d085730f8a17b42f5897917764adc3b6813e80af013c004864900ca46cc1cc85cf0afa0e5423082e9016a015c11980b9803615342a485a10d060ddc3d24057810614ac90581bb072a40bc8768057095e1db48ad80b8816b013c1cc85cf08c2002403291b321da031405a8a050c0a104409c84d90ae608ca062c04f0732)))) (q (q (q (ReplayFast.packedGroup 6 0x1dac01340d5859a006c2b4834105760344067807500ee005406a88ed11862454485820d23161cac08e86c912721a9c10a82231265035631e852101aa239c459855f0ae21ce43a282fd1221035600080d511d5061616c801505ae239447f814311e105d606288d28287000406ac6430abe0c7c2f181750b820612062c569018a0b8c16780d50286285c03d8a1081ab15a415d92e3018a0b8c52780d5018a0b8c31e801b13c6034403a8077002a257452589ef04a2125c0c440d5818a0b8c2b482bb002a057497180d506ba278c52589ef0312293a0a1c0c505c61d4a062c74b03de03142b482bb002a4b8c1108a5113ce294c18e863f02862902110c2bb0ad24b8c5e5801500ee01d406780d1057615a41a080c503de4b8c00d82cb04422a9c31f8321003606bc15d8143081608a417b8341023a089a114c63f02ba27140c490f3014a2b12113c2f7042a2e843958acc84430bdc5558ad3179a2cb418e918b041a047436486a70d62088c1148b99042a2eaa0f7c74b03de0b2c52641ef83de15a210ac2150441047600f829d023a1fbc249861f0a45088601487e1075a014c2ca40c58ad203145268c8d059607be594807b169103162b482bb00ea00540628a5113e2279c4af8bef14a618fc0c484970fcd031617b8569057601d403b81ef018a1f344b58bc90faa13ac3948220818b0aec97182cb002a03143ea870f0fce18ec24b8bcb063e009c45c84eb15720624596422188ce123c50541898abe0622062c2f7002a27244b980c5118a13b410685e3030a08140ff82210d4a089a0f7c2bb03bf15a4971801500fa43c2096c2bb00ee15a48d2807521e21464249801f09ba1f4c1a080d1025905ae3ae92808287178c0d78143095205aa0e4c48f004d05d62f1864323421cdc3ad85710b8a1802096c28d052a371c1558171075d01ce3f681fc80df189c30f81c303dd00be3df91f8802719042254005800a36cc00991ff1de9001606380051e92012c01780331f36143c10084ff00de199433586a10e662abc29382970b7e0bc405b8f82805f00147a480131dea00bc1448f83050e3dec7ce81751f3500be74b8f9d1f3600bc0028f490096031c100806f0cd61bac01dc42f0ca900167c68e2300263bd400281d91d2e05847ce84d31ef60a0c0ef40059c46004c77a8f8318963a5c0b082711f363a5c09684ff000a10bc7ce40139f36004c6d98e230a0e2b3c375869f0796031c10384db1ac201cc12c8007098a057407980831d2d004e7118507159e1bac34f83cb04fa3d240e48cc500b20344067803b1f0615a47c6821f0d1607b45ef8e97054a175400985dc8077388c2838acf0dd61a7c7cd80cf01a23314102803b17c63a5c12c81ea84fb3e6c0fd8e231f1a0f2c10f8bde83af14dc86980d3037a15a2012c2ef1e1600947a98fc503ae37040258e3501960c940c341d785de3c2c1618e3503ae3eec0128f531f8a0bbc78581fb07962f7c10d85411ef9075e7e281d71f5e0bbc785827d004a3d4c0fd850f0a022b3c37086e32076196423a8a85112e0acc7dc427d804a3d4c7e282ef1e1607ec280827d0e410b0e01b8e3485670b6c1618fc1071e24145c582b286bf0f2c065899685eb01348d5419f8a02081c0cf87d6804b009417a8dc1234a15a41af862305ae075c7d742f59f8a0bbc78581f11f720d7c3eb874d0d2e031c17a435f9c6a0bbc7858325843e3eda012c2ef052600946e0805921e242dc0f6856909ba139c00a85d525c61542012c2591f8a0bbc7858325018e0092192c2591f8a0bbc78584db0d2e0bd632c8324804b009417a43259f8a0bbc78582070a0207c47dc831b8dde08ca17dc5b106350bd60f88fb885df43b4142c28518960a3a142cfb71c6a0a1410e90911efa0a7e007916a850b43b47db82891d4638d40b081d7050a008c4b542859c6a0a14004887c850b075c0658dc083af0a140eb8080850b00240ebccdf1f8a47fc06780d11e1638d47db8501043e099c0eb427d965e1a72133c25903d61812120c0cf0ced084e1dd801f0a49068e12087cf24d63ac2060c0c1217d06760dc807700ea0a620cac19d032905e693f927a82df0e143aa416d86a601c20a7c82f1529037e40780de81cf1b0436d80e68297086c7c3413b946e17242e38f42823f425420b4111a56e16a41e68d9902ce25aa086c1a31055042e4fc83cd14b5041e1a0817d021503c619287ca81c3117c2f240df82f605944b540db802a0202054c17d037a0d0406f84ce805b0d5400d817d068200b406c80e105d602a40b787250296053c0e5805b08da489c393862f0a4902a606c80e105ca4694142817d003600b4367843103b2057400581bd0682031c11a8071010a02a421e8cbb062e036c083810d1bfe380c6fc80f11be9043625586e120761c0c0868e170e86383a086c1fb1fb23952083c0c7098903c61d2874281b70c5c26292f70b26107473181fb1c0502a606c8341005a006c0de823521ca02140bc817d0d9e01c407082e5234a0a1417581d906aa057400583910892111c18b80a9153a1c1c59b40a9810a0964218815d002a031c2be866922760efc1e8809b0fee211c17b80f114d6036c14f80a91c0903c600a8657018e03c42908107053e101422e821f17ca3da2083c0a905e903c65db8ad116520a7c20281e5043e10947b540e1805a05f408840d982fa) (ReplayFast.packedGroup 6 0x2ad40f28adc81331b0c1d592ff0876253405192c6811b005404285690682006c178807700ea033c06884cf033a00b48ff802900e607b42fd812d100a099c046838f0b9e02642a781a9253212c42108afd0d86281204cc6d302821fe44c180a5075607cc07e408d8606203a014c0850ad20d5401482f1168611842e94029810a01dc06780d10ad202340ce807503da00b48ff801b068203ac0c083dd0526039401486b9013212f4093863706ba1a1c8c081e703ca2b2204cc0850ad20bac8ff835506820344067807500ee026405380c081d702142b482eb00ee033c068808d23fe0d541a08075002a1b4c2aa80a70526030600d80e504ae179c357908b013601c40758826811b0d040b5402d810a006c2b4834101a2033c03a8077011a03042ea8be1005a065a060c56906820344355408da3fe02142b4835506820054060808d09d2160c87881450133029c420408d818247fc042801b0ad20d0406880cf00ea01dc04c812d011a17543bb8292811b47fc042856906820d5406780d100ea01dc060808c8133030400a80850ad247fc1aa834101a2033c03a80770aaa0264046c08d0393006c072825501c21abc88541458ad2278c1a080d1019e299c54e826709e21b0a04cc0c1010a15a48ff801b06820344067807500ee175414980e50eee00a4357807101321e2c1e8866f02722a72060c0d1010a15a41a0916b03fa007c8838541002a06744b5801b06aa033c03a8077028a0a8411f807301820544175824d030246e40758827013506062b491070a8203441a0916b03fa19bc2c0853700360f4c25e854f0f0105160688569068245ac0fe81150a6e441c2a0820b23fe033c00a829310560604690826711b229542aa8a650c5206bc1e98409028a297c63486b2832f0ca45f0418581ca10cc357878a82ff15a40bac34101a2033c0f540e186ca03820b5c02d17c101ce00d88cd00e61abc3338b26811b099c5334085a3fe0234062808514ea390c7d68f191f9e087c1318eea81bb00dc10d91c0810b05ac04291ff011a031406e8e2f1c7237ec1c7803f1c7e05d472240dd879602148ff808d018a0374787838f00723c548ff8f011e3604ec2bd842504b61dba06ec16b011a03140fd80dd17be087c7d340dd82d607ec04280c501ba47841358fd7071e3f920bac26b0dcd03760b581fb018a0344067807701ba478412c82690e2a133c758416b810a47fc04681df018a38447af8ee11e9e3d5c1c78f5b07963d8406ec57b04d6170c2128784810b077c06291ff010a3b8470880c701ba15047ac83c507ae47f206ece11018e025e7708f450436021c7af8501012b0f2c8a24085a3fe03140428dfb012a150471d847520761b8426b8cec812b031404691ff010a077c2638dfb01a2387c7178e3705f2086404b4085a3fe023406280851f5a3c040fd8095018e15040b58f78812b031c7d483c502e902168ff81df018a02142a0836909ae025467680370dc21bac81d869f08ea3f6c0fd859b043e3f2204ac03902fd02168ff80c501a2033c03a8077018e006c04a8eef197e3e1c7bf821f04c607ec1e581970b4602140b0802901ba3a4a04ad1ff03be031406380951f9e3c34013816b8a023ba204ac21d05f2025204bc16b060e274a04ac08d01a205ac1838a76811b47fc046838f039a077c06280d1019e01d403b80150e2a039404a86af00e215a484b83570e0a01f42aa81e30c42101c3f08361071a19bc16a877b098e009c01c87471e2604ec9618f1a812b073406780d101ca00542b490970b06155404a821504ad025603e858307060e32046c0c501a2033c03a8077011a025c26b809482eb11d41eb86f6812f07348df80970739025604681cd03be031406880cf00ea01dc8ff871501ca00a40428097012a131c01c817502ff3c647878ee11e2213fc1d14175898e00e40638ced0dd619c4055821f004d02561c8808d00ee073403a80cf01a21c540728029012a118403986230ad102561c880d1011a031438a8077039a01d406780e5005207f48ff81df08ce28fc4f184310cde05d404a8e111dc2087c7aa41759e1e3f4c8f0841f04b2133c7534095947e3f6481d86e10ad2425c18b8a4f149a16445678e44811b077c062807500ee072406780d123fe031c0ba80e5039a00a40468095010a00e40bf8f191dde13fc56786eb0ce202ac10e824282ff00e467686eb0ce2138c0554095839a039401480c7030a0a5c0bf84310f161abc04a880513321eca0bfc17f1e323c3c77084ff108905fe2838ced02fe25ba0c2c1851e323c3c77084ff0a22198c56741858a0e33b40bf86e11e8a30fc7c0408d898e37ec71c8e1f1c2202346768e3b0dc202540c241c9818a077c8ff81cd01a2033c03a80770796131c7218dfb1c723044708850d01ca00a426b80951c8a08ec0c2d03b0d423f642888431052e1e2a0bac58d06fd05ae30e83570ad104b6357908a823b0344092816b0cd903ce00a87050461031615d85690e0a031206ac0d50d12253206ac0f3249d03162b482bb01a2425c0628945018a251c06288e102ea0b34062890902ea035419a831f0ad2034416c801b018a0d04067807500ee0474357807b00e222c433087830be90476062891281ab05d400d80c50ad20aec06880cf00ea01dc08e818501aa0a6409681c909d504761ab861d0d5e0c2c03d83090932)) (q (ReplayFast.packedGroup 6 0x2ac409f8ad881df02a4380407381de0054039408d89ee02320a2c0290731050601484b8827b137419140519a12014209ac135103d0236274808c825b066c2404125802a03dc81f90bb0aa104763668bb4822f4adc0b48a8c822703dc11b40fd853e424207bc1d70a6e00a488440ed8bf21bec23540a7a5c615a2024c2d10c6a20441624017802e0efc03280bf07aa00a406390e500fe449c01580410092043427f83630dc240f40538ef11bfa186404383d10b5a1312053c065017e00a48729127002e012408680c700fe13fc02080ed1bee39c40b084c50112029c00240ed877e043403283d5005201fc01584ff06c61b8481e8041043a3bfc6f08e01014f0f44093842d16e9022e31f8188809301240f8811301ed012603280bf00520fa434d80a6802f0efc03280bf07aa00a4024801700b60164893808b014f044c516408b811603b410e8f1d014e3c9a076cef31dfa029e39684ff107d022e0638e091bfe1bdc39640658052005481183bf011610c4068871521ca47fc5468a2d22d6029c02d8059038a0f7408980ed01fa08747048dff1fb224f481d8e010dc20f445998065024e11f420d8e0281fb0efc36e8f271bfa0f4427f803904962b3a076c3bf1bee3bf401c84ff01fa0d8a053c5690052439400a902323fe2a348b5808b08620efc03f81a5005603b405390f101fa0d8c27f810d9c123bf410e8b0c81fb0f741df86e1049640ec1e88fd9035a1b7207ac5310ad9029e07680e5005201fc02080150ad2439481191ff151a06941aa8715019e034404585b700fa0cfc4d480fd177e029c575832d01e903f634d91a509b2045c1e940ed805201fc02090e523fe2a348b58a2d022607448d28da315d5039638a810d022a03b407e8029002a249c033870516a206dc2ec909308aa039409e410d81fa022c00a8029204609042d78029002a0cdc37a810d08a62d6c2cb8388821b11f420984e909de138494687c081db022c07e85af002a00a48118345024a0ad41c2816f0b1203b406880cf090d03f6045802901fa0e14658802908d903f6014801516fa249c06390e523fe46945468a2d05c6131c8b5809701d6148458d81e5158103ae0a58f188117022c01480fd124e03ac5a840fd8052249c04582bb01ee0b8c3828b7c81ef00a451640eb85ba28b2045c029002a022c5a88067124e06dc5bb87af21de039634086d90aba2dea045c029011647fc87287af08ca38fc78a8a8d043645ac7c2408b802a00a40728aeb05d60b94872846b1bde469404591ff0f55022e322808b1ee50396014892701ca03dc5ba40e584b205fc00a802921ca09643b580cf01d6039207ac32f1ced03ae3288259037a0d0400a870505a6054430240e588d637bc76987ab0c89024e38a90d322d61be42b48093054a05b2025c2df088900ce2b581470ff60202003c4ff000d00c66f98edb006247fc6c580cb009600cc67586eb0ce2424475f800f22d6085c74e404b8062142407a83bf078e154c29a8ec6806300c407280ea80633a146c580311d62080c02580df84ea4782025c3cb1be500c66c582bb1db637cc280804b03e23b0c06f8030800f358400383ea81eb03d46c5801501fa3b6c103820904023a147588e91041e37cc75f80091d3a032c10e887c81fb37cc76d856f01fa1e7c74840fd81ea362c06580fd1d0a005410788691d3a087475f40fd9db603d46c5856f0096032c54c81f11d8503d600a80e5010100c6103804d00620d3c0e98fd50762067c0da86950c86346c8d640eba3fe3a146f98ebf043e2a32072c0291db647fc742850100123ac410280e5071e3b0c18d8edb23fe3a1428087310dd22b3c6f940e5a3fe3a1476d802900123ac410285d91daa172452640e180120202025ce91009637cc065818701bf087c75f40c58ace0dc2060c01b0671028e065824881333e94736821b1e8502362d987fc810b193c41840778ad2320c11940758e2a08d2039ca9711020fbc54d405387c614ec1f2402d802a0bfa014c02d23fe021400d856906aa0d0406880cf00ea01dc00a80290baa0ba4267819d00a6160c03e855521e201cc07088af011a150423383fa811b03440428569068200540298583019e00a403e90f106aa175403b80750036133c0ce855500e6038445782e9028e119c9264073868218bc31485310ada0fe466b83ad06ea0f4c3fc86990979014e042856900520ba42ea802d23fe006c1aa834101a2033c03a8077002a04340968073011a18bc96583f9003e014c37e867d023a1b4c66b838f07f5014e01480cf010a006c03b8075005a01cc046862f01a24b2c1fc801f0ab615a42ea8341021a133c0ce82e923fe031400a8267057222bc584805307a2103c15f91b907220ecc22a809915f627fc57f85a50b9902663618dd901e9023630591ff01a215a406785d506820434267801b06aa005407084d9062a099c15485bb09e616d403887f906da17bc0a3808d0d860fb2046caf113fe044c58b407381a202142b480cf005217541a0810d00ee133c17491ff06aa183c94c85eb01c20914133866d0eea119c06f4029a3fe021400d856906aa0d0406880cf00ea01dc0148073032e0a4c00a80e5030a1e2c05386af0b061dda039d1ff005a02142b4807503da01dc06780d1068200a403983dd06aa005426782f1033a16fc046858303921fe4133809913fe) (ReplayFast.packedGroup 6 0x240388555026e300a038c05104660004144817b0c1a182c28480132122003c00e8bfb002200340ca80510012071c2a185a10ae61c2c3f886fb0bf20d2c2318def136a19ca00ec535024617a42ab401385120004028850900ba0a0c0e380fd21220034008817b0966065400482330a8a15cc2ba852500e2004c2b4808f05d61e9c513401380d20654004870b03e20074009407198720cfc1df800902ba01c4421891a80e30964175846d24fe0d6406b810280a300040338289004500060288009002a000428481c70da600b4010856880a3036411980fd0002142402e828304b2071c00a811102a60144085891b063a02ba028ce531c62394421784ff01f615ec26992c5025603bc31e80a3230e2242000c0fd024a0e5c08780150012153408d85450a12017414181cf038e15cc2ba871507e2000402884010bf208ac046891b015e028c08a818b0bbe2cf419d814b019204ac449845b110501460e38289050614240878545002a002407e8125072e153408d85750e2a15cc1f88001002613a4848800d00ba073c02882eb05ce173c3f481f5054e246c057836f0bbe2cf4064811880a300540048468802720e400980508003043c2b981250e2a15d41f880fd072e0054004854d023613a48488011001e0034033850900ba0a0c14481cf07160e24046815b00022d1c22680b480031c5400a80090a9a046c00091430ad20a2c1758353123602bc0518071167a0cec05983e101920f4c44d889910b2125c31e80bc824b04a408784a7002a00242a680fd05060a240928e7d02360bac18280bb015e066c37f813d07a204da092c10f002a04a4253800901fa019c14182890266146c1c0822f024a053209ecdef08d60592099c4a7038e14242b1854d002a019c5de83e9027a0f441d481a70b420dcc28c87ff026621da094c10f002a00242a68129123602bc19a90eb146504a6094810f002a00240338289028205365a380b5912a2a244d380b5144d05060949091001a043c00a800902820e1c25381c70a12158c144833d0299023e033830d011e032c44a414d80ce0d1a0a0c129021e071c284856305060a2400a8009094e0d6c5df846900a337bc0284129821e02ec11741198576218444d8119092e06cc447812585d611a208cc1391129045e08c829a821f08cc06cc06702bd03260008067013a06c42278e31044a03ec35480c902520632057d08710c1028e004810a80bb01748ff80a302be0022051d1ff0512028c01180a302ba0a248ff80fd006203646c18d891ac635fc27e80ae81b3028c0ae828901fa00c408780d91be23a6c28180af8796021c10e80ae81b30a2407e8283014605740878c39022e0a2407e80a302ba043c3cc80cb040221f410e80d8821f37ac74a8ebd010e13fc06584c481470a2414191ff0a1203f401881c7028204940b482e504660efc848802b0a12071c2b7854d029a028c6c18d891afa358c6bf8a73043a25b2051c91b0146046c087850b02d637c410e8e9a82d705ac0ee8de282d70b2410e82011d0d028e6f58ebd01463a2a0b4c2370daa15bc73e8d831bd63af4065836a824b0054092815124d2052475e4141822205040afc56902a30d4c83a80208283054c6b18deb022f379c6f282f90215044685d8c2b021d042e836888c81df167c86a875681b30a24743856901770b940a64091a4fe07e202fc2a51035008602f80211459017e032805e80e7005c533405f804206f40698015017601f486880730046024407b805f02a20f3495b810b15260ccc4b5405f812200840de80d3002a02ec03e805f21a202cc039802321d20efc07b90ed0506142417582e5060a154408d814b0a6a000404783d30d76125c5bf89a9151a2df431e815f167e02f60d78bc517361d94106868f156d02ee05e8091017601cc011802102a21cfc1968aea817b02ec039802121da0bac3d38b748177008454680f721d2422c0398023004226a418e8b3e81230054010902280e7008400d81bd0682002c0ec817d00e60244067833721ca08d403f8319033218cc0884091802a47440de80d30122434439d8b6c80e70764005802101ee0d5400a834102a203bc18c80cf017a045c868806f259605aa010c355037a005401480d3017a00840ec807302a203bc1ca808301b212dc03e838c80e700840ec81bd005243a407b8015068201ca010c1bd00520d5400a802123a246e40b4814106821b4c8768509072a0e6417281a10aa500860148023037a034c05d90e9003600541a0814121da14241ca82eb09aa07c40b683d3095a14d4010855082db13540148395028a0a8c2338ba7087e17c41374141805206f487480f7002a0d040a0807282d300a41cc8461078501ce8e8839f00e604bc1e64141805235ec0de8141077e03dc18b839503e205a41f3839282d300a4063816913c50546172815100ca03dc0de834121d2206c08b8a2c82d7136403e415182a209641df80f7018e00a41ca80231af607c40b5839313c505ae1e685a90c364adc4b5808702c23bac8a284ff1d0505461df80f7018e002c18b815100520e540f883cd02d316a42b0861a82a3002c088817d05ca006c0de834102a20cdc87280030469054607b81bd06820542088c2e501ee06f41a0811100ca0546874881b022d044601481cb21d2206c088414b91ba23a4491892d116e1cac487413f94b6))) (q (q (ReplayFast.packedGroup 6 0xb0428487d9005a14d41c680192439023602492e3087e018608c810a8093025411980610c1a01242a3801b0a9e1f6404a860b005205141ca846706f60dd407a80fe80c3183402485470036153c3ec846d24fe019a024c08d00c20124033408d80c2025406a823280c3029c0308bef012a08da030c08d1c8a390c09080950bf6018471e803d0af21074003823309fa00a40418d6d04b203ba030c095046612ec23c808d1c6e03dc971869109ae018201ece451c6e38f413f857900790236306808d22fe11b404a808d0466031c01483750729031e04a808d046600a41ca91b9087e03ea046c0c717de119c04a8113251a0bec07484b517de025488c80d7046e1424369840d003600b40468c4b0cfd03a625a80950c1a182c0748af314ce028444581b90256051c36240e98da60d0c88881d501d2068a090c60d1001031e04a80a707e6031c4db80a110c9031e04e80a5113d02c64db879512d5025604a85430a92006c30581030bf20564233409580ce150c2a4801b0c16040c2fc81591c59021e0588083000d019e03380870465019e71f808700ce37140408fe100ce371420387d31e2a3f8c2b78aef1eb604ec7c2821b1dd615d42b9852d0722146c1568c34810f3f8c0338dc5080e031c3e98f151c7e140407b8f850436021c04a410b82160b8208dc24f0b0e094a078c275052a03c458440cb80520542003cde91d4a3abc27f81351b02046c83886eb0ce204843c380cb000e0804744820f042e3a4a003c4ff000e456410e8e89041e3a4a090ce751bd204d46c08eaf040e0f2c0908bde826b47fc73a813b1d2637a410d811b026904ee07b8828826b09d47754121843e3a9208dc3cb1bd1045633a83d70d7a1bc2084c2bb02122154001410b85f60af2001c10905760bec5f7823700062f9a084c2bb17de0f6a072c48502690356014813081a71b447f540ab83fe3bb2002c0c7000a02aa038c0d500e1022609d813080eb070c82d404d89960ff2015c32700560134768404988aa176493f4043a56e0cac5a840038112010c15d8bef0052005406391ff00fa155487880e101ca0f5401c800314160fdc073840916d249fa021c0890052439419b801b03720aec02191ff009209cc29a902700ea3562024c01500921552021c3db01120aec01484270b620484020804302f60aec01485b102420034965840900c9010e01485b1024201040f48ca901ca0f440214089857602246cd8c4b0045022604481b901a5035e36982c081a743a4085403b821200ea044c1b90ad2034c15d8bef002a02246cd807d21a1022694382bb026202240f482b70c3e16e41db8473072a1c4a044c1f10f2e0e5473f846c800b021c044800481a3099408d40478052011a04dc09b0bd60452056c8130efe09ac3974003a3fe01cc02e802900061c4c38283d8800747fc039805d01ae00e401490e5066e03dc06880c7027a006c0138317052a0d8c02080750dd6000c33880e702ce02b410f83dd03fe043209ec07323fe0f2c070c4c701af035c0fb82051c35035e70481ff1be901ce070856900e600a41804073827a15a407080290042439405f912700a21dac06b801700e61e8430285bd0d862a7209ec56901c200a401090e5017e449c028876b066e005406b87a10da61fd409f405f8e2a017a062c7150189030638a80c082771c5412041358e2a084a084c715021104ce38a8170825f1c54097412b8e2a0a02094c7150f01049638a8134823b1c5440f411b8e2a1bf208cc7150be1045638a83b482231c54116410f8e2a2082085c7151035040e38a85a081fb1c5429240fb8e2a136207cc71507e9037e38a83f081bb1c541b840d98e2a0d9204dc7150135035e2b480d702ea314206bc56905d602cc23640c98e2a2032026c42d009902ee8118015180502d61498001051d014e2a0805280cf019c098404d885600c201bc0b5009a360c8ff8e77006e032405d80de819301346c1803723fe39dc75e820501763a9201bc04d1b0647fc73b8deb006e3af428080c903f63a2c02c807f001e45ac74a83630dd619c45f980dc819303246f5804d1b0647fc73b8ebd018e03dc94b8e94819301340408d82809b37ac75e804d1cee13fc0658acf07961bac33580af1d4a082431582f501923a2a026cebd040e1404065835f07963584745804d019307c475940bd814e08ca05dc0b5017602bc73b40bb801203dc74a80c719da1bac33880dd1bd502d61e58dea816700a400440af800243b2051c029250d025e3b9814f12d5023e09d8b631e29023608e8b8880e324ec45680f91191017606384c700720f2c038805d0dd619c407b809703f63bbc8e0821d004d01c626380c701ee3c6428383cb1f0e03ac2b0405d99da0d8c27f8f1880a307c421a4043966a051a01ec03d085e045a01dc1bb02e500ae2178327085a406200ec1631351004e021805b171e00a403c40018002017414191ff01fa057c004801d002600ac01d821d12d630e410e808714e20be41428dbf09fa1c1a01dcd6b09a635e2015cdb909a636b200ec2890506017400091ff01fa4244015815f0ad2002412c80bb1b0e42bc0e0850f003a05846b58d691af20be401d90b304d900766ba815d1baa35bc6de842f0796054c2bd83d11baa36c45b08dcb022e14bc18740139baa134c6de40018512142400080132122003c00e819300a2) (ReplayFast.packedGroup 6 0x153401b8b7f001e00f400881f1151a0d4c175804100de0b1c236880e802307c45468aeb00ae0cc4016400f8002003c51680af08da0042007c005001a15345bf8a2d151a00dc057800f05d6010a007c005001a15345bf8a2d151a00dc0578aeb06624ada006c0010465001600080cd0aea00040068c2b019a02ec51680af001e001404084650f7100160578001019a02ec516800d1856003c0028b6b002302040484005815e000406680bb145a00348e78c2b16ea003c2b3808108da2b5c0628011000a15a439d843912061e841758891061a0f3495b902903062972008c0e5020a1da2007c56721a207c41f4400d8002033400d85430a92003422a859924fd003600080cd0176159c51680af001a01540078011018211940fc4011879e07c4017400f8a92150c325801b0bd6040c30980dd0df601640fc852b06a60402006c001019a02ec2b3864b0a92150c51680af0036003400785eb020603fc06486fb08c602040fc400f8022003c0068b75019a192c05d8567145a006c09180fd000a0f3c09b810f0182009c3058768803f1884380400380e6005403480010052008c313861d009e007c1e880030bee125c24589e31496293c4f7808b142d000e30e80030e1e15a200fc01500e6008c313862900520004098807509ca01a4151834d0076007c1e9403b805201a400a807300460e54000813100ea1874233837d054618a4313834d009e139403e83bf01ee17dc0ab83d30d8e011c026803b0272122c51f404d80521c7c1de804d00d9011e01483bf008e4a2401d406d89160ee405b8c5502ed00ee014813108ce020c12c856900da1a14245835d0f261ec2011c029000204c403a8023007600a487482a3092100ee011802900d20e54000813100e6005403a84e507a6119c1ba801f9666007c2b44023805201a401183950a1200040988073002a01d403e83bf01ee0f4405190e908ce0a8c21f8495097a06e42b4812f0075008e0148001026201d400a807309ca01f403485510a6a01e403b8c4b07a6008c25e4079805243a415183de80ef00a40348395002a01cc2a88535000204c403a807d077e03dc1e980a321d2119c25e837d087e15a482d803b80760adc05b848b0772212c3864075800203ca039c0290ad206f483a808c80db06f40974069802a155405e8001800215a2024ce2d00cd00e6024860e803302c400c80388097012c1c84025815a009413b806c8097001c1ca401f803e003c0de80290d1900ce019804a809f1424027405f80f6050c50a40598ea20bcc0334057945a2bac0e88a8c8003032c00040418332017a01ec537012500de0398568800f15a403f800701021c142368007a3fe0e3c014851f00b2010414a8007006e187431487b70e1e015c05b91a500d100de1c780590082001c8ff829504ea00a428f80370e22176c94681ab023a2bf41888a04806f0e3c02c8041000e47fc14a80290a3e08cc05b86530ae6320c0d5805700d1001e8ff82950052147c1cd86230466194c2b98c8306ae45ac0c78191000e0c2c08180f90b7243c4275400784ea0a54584862722ba0ad411c920514ce00dc2e28983000e090c0b08335007901b613082791ce501a61488007010e02b43af842f12fa27fc04e80e0808300a4020405980520164020c04100f201dc2fe4059805208cc8ff808900d20164014839b22d6147c1c7856f0ca602140f690f100ea1374273850b04ea02540c882b1052a412411c920514ce3154646806c812b194c1ab4089a3fe09d414a8a0480db0c5c018809918aa01b458a8f3680d3034c034820501550096018802504be02b203fc569016601ce000808080db08148dd831280d32d3c7a14039902e221a00cc0b10032029443d403585c2019a019c23d08ee1112001c3d3000612f2013c0c307c200cc1c54021800215a200bc1bf00c9002e3d48b88800b03345de8c0280030014000876b02a100165468005004202fc89390e502a100160de8015004202fc002803502a20f74005801701121b4c58c817f0bca07943028ab080170544002800b066e02244fc80270236181201ac1f10a2a0fa2002c151002a0ba41728021017e439419b8035000a14f401bcb0d021a086410f8e2a800b0014586810d043209ec74d400580a202fc0de8015000a005c30286d300d20342002c015048e009c1978004806b0b9400d81bd02fa041c05486610265009e4fc8155128600da00ec1e100da249a002d1ff004e01cc0598a6b0b1e00e41e58b6d006a016c03f8041006e007436f83d10dd619c4040809f01ee001200ec0370b1e1ad40bd801c806b02cc01a83d10166036c04a9271010100d651691ff00e600d204fc0af002e020204ac065233901ce0398026811b008497140898102175400080290ad243948d280cf0042449c1ee8a2d1632079455f406180522a3201ac6cb16e9002600480cb0ad100b67938ef11e3a3c7c08a8d948033027c050896a80071534119860d000620042ec80190a6a000c2a384ef09be006c37980ba8033000c02492e3003213742a78509005a0464170402d8ea200d414685bb055e04c40448cb5025a02ea00cc04925c6006c00c92e300c2012200cc7f10ea1000e06a92e30092006c00185470a9e185c23381290215000e00a91d10da603dc305867b0092000c25d802925c6006c306839521d2023423382fb057a)) (q (ReplayFast.packedGroup 5 0xf6a005c0290ad2002c007806500a22f2400a800d00ba275c004c1490011003e009801f002d00363c887a30f11002e2b480650052005400e8def08d6002c5178b8105c624a2005c0290e2601448ff8a0b149a275c4f68a3300be1e42004ce4301ee03aa002c009000a012a004c027000215d44004005800a001c00081f100d5001600d8001000a0024005815900020424024400b8012003c0008c83000a47fc00585d9052a09d4006400b801e009c00a800b06f242d2007c399004d002e013802318560004002838d00b604c2004c001026247fc0138023000a00248e780010bb2002c2618033001e09743be8693005a0a52005c023002a00043e589c5098600c2004c027004600542b9801b000217ec2a4864b02b2002c1bb84a30d0615dc06f80d9007200248ff828d04b62c2400c87cb011e2cdc890803f022e1f1c735400b8ae6192c002802700460004098805b071a13a428b80fb0136003c0124005804e006c1bd80050ae60442002c02706ea000438c80230016130c0198011005603c414a81f101ce0012015d1cf002a000401580310d262d2c017841720821a42018c6cb012e393a017c6931696018c20b402b805a04c2008c0270046130c8e7801b0a12155c29a802f0056105c0228010805f14242ab8535004b0d245c4400b801647fc004400b804e00040058295002a202a005c00119061c6400582750eea00d2005c0011906009c011871906ea0df400a878300360e6400582e10e2e0b52011c04b03e215142a5801b005e008c2ba85730a9a012c000806b071e009406c84a7174e076c71680670c120014170402580960004035838f0a8a152c00a801b005e15d42b981db00620dec07f84f90b0a202c01280b88063012c000806b071e15142a5801b005e008c0ed83bf006e00941d08030806f0054000804b00d60e3c405402f802a152c017800100d6012c1c787d310160a52018c609149a4784047402f809615d42b9854b0002146c81782ad051a084405a402d802a320c8524027802a00041a8402380021f6a006c2e1001900766f7846b00cd001664180048023038c1b39094800b020c002400f823e105c071802a801b0e840334009800204c2002c3b900e200c2000c009151a0014007800d004600441d48567000202041e8854b0a9a02bc2368465004e00742a08126803b00743e44027815e009c02982ec804f02bc00d83810fd62624176402380020204002800f07a200342a58545015e006c516802308da03b432785730206009c3b48b74804f0494242841880470014006800f151a00462a58545003615d441c80af24fe1504407400f8ad202bc00283bf001a) (ReplayFast.packedGroup 1 0xa08cc00080f3000e04c4001846c800f00a40108009000e1762004c00b005200240bc87d2801300a4005801500120182005c00b25c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29021 : (runProg 6 (evenMask 217) (s29021,get4 s29021 0) p29021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h34 h36 h40 h48 h70 h76 h84 h86 h87 h88 h94 h98 h104 h106 h112 h116 h118 h122
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s29021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4442 u106 106),(R (R (R Z7731 u94 94) u116 116) u122 122),(R u1 Z3 1)⟩,⟨Z980,(R Z5229 u84 84),Z980,Z980⟩,⟨Z2096,(R Z6036 u70 70),Z2096,Z2096⟩,⟨(R Z3199 u54 54),(R Z6909 u70 70),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4795 u48 48) u86 86) u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1308,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1308,Z1308⟩,⟨Z2330,Z6204,Z2330,Z2330⟩,⟨Z3434,Z7049,Z3434,Z3434⟩⟩,⟨⟨Z483,(R Z4978 u76 76),Z483,Z483⟩,⟨Z1491,(R Z5571 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2545 49),(R Z6504 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3691,Z7215,Z3691,Z3691⟩⟩,⟨⟨(R u15 Z730 15),Z5110,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,(R Z5786 u36 36),Z1808,Z1808⟩,⟨(R u113 Z2952 113),Z6736,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z4012 u36 36),Z7425,(R Z4012 u36 36),(R Z4012 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4560 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5267 u84 84),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2146,(R Z6070 u70 70),Z2146,Z2146⟩,⟨(R u127 Z3250 127),(R (R Z6935 u70 70) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z263,(R (R (R Z4885 u48 48) u106 106) u112 112),Z263,Z263⟩,⟨Z1370,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1370,Z1370⟩,⟨Z2357,Z6246,Z2357,Z2357⟩,⟨Z3498,(R Z7096 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5012 u36 36) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,(R Z5625 u106 106),Z1510,Z1510⟩,⟨Z2665,Z6588,Z2665,Z2665⟩,⟨Z3756,(R Z7242 u94 94),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z751 79),Z5146,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1879,(R Z5821 u106 106),Z1879,Z1879⟩,⟨Z2991,Z6766,Z2991,Z2991⟩,⟨Z4134,Z7479,Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4694 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1259,(R (R Z5296 u84 84) u106 106),Z1259,Z1259⟩,⟨Z2224,(R (R Z6100 u70 70) u122 122),Z2224,Z2224⟩,⟨(R u63 Z3268 63),(R Z6978 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1397,(R (R Z5470 u36 36) u87 87),Z1397,Z1397⟩,⟨(R Z2399 u106 106),(R Z6306 u94 94),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3577,Z7139,Z3577,Z3577⟩⟩,⟨⟨Z618,(R (R (R Z5047 u48 48) u76 76) u112 112),Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5671 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2745 113),Z6659,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3832,(R Z7289 u122 122),Z3832,Z3832⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5183 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u34 Z1925 34) 40),(R (R Z5859 u48 48) u112 112),(R u40 (R u34 Z1925 34) 40),(R u40 (R u34 Z1925 34) 40)⟩,⟨Z3080,(R Z6817 u122 122),Z3080,Z3080⟩,⟨(R (R (R Z4240 u48 48) u84 84) u112 112),(R Z7626 u122 122),(R (R (R Z4240 u48 48) u84 84) u112 112),(R (R (R Z4240 u48 48) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4758 u36 36),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1292,(R (R Z5333 u86 86) u106 106),Z1292,Z1292⟩,⟨Z2276,(R Z6159 u116 116),Z2276,Z2276⟩,⟨Z3327,(R Z7022 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R Z5525 u106 106),Z1413,Z1413⟩,⟨(R u113 Z2527 113),(R Z6448 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3632,Z7176,Z3632,Z3632⟩⟩,⟨⟨Z688,(R Z5072 u84 84),Z688,Z688⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u36 36),(R Z5737 u106 106),(R (R u34 (R Z1734 u33 33) 34) u36 36),(R (R u34 (R Z1734 u33 33) 34) u36 36)⟩,⟨(R u63 Z2826 63),(R (R Z6708 u116 116) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3876,(R Z7342 u122 122),Z3876,Z3876⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5203 u84 84) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2016,(R Z5988 u94 94),Z2016,Z2016⟩,⟨(R u63 Z3127 63),(R Z6884 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4324 u87 87),Z7678,(R Z4324 u87 87),(R Z4324 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4456 u48 48) u112 112),(R Z7807 u122 122),(R u1 Z9 1)⟩,⟨Z990,(R Z5234 u84 84),Z990,Z990⟩,⟨Z2121,(R Z6043 u70 70),Z2121,Z2121⟩,⟨(R Z3203 u54 54),(R (R Z6914 u70 70) u116 116),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4819 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1328,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1328,Z1328⟩,⟨Z2340,Z6215,Z2340,Z2340⟩,⟨Z3458,Z7056,Z3458,Z3458⟩⟩,⟨⟨Z502,(R (R (R Z4987 u48 48) u76 76) u112 112),Z502,Z502⟩,⟨(R Z1496 u94 94),(R (R Z5582 u48 48) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6515 u94 94),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3716,(R Z7224 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z738 15),(R Z5120 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1814,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1814,Z1814⟩,⟨(R u113 Z2958 113),(R Z6745 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R (R Z4036 u48 48) u112 112),(R Z7433 u122 122),(R (R Z4036 u48 48) u112 112),(R (R Z4036 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4596 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1153 u24 24),(R (R Z5271 u36 36) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2152,(R Z6079 u70 70),Z2152,Z2152⟩,⟨(R u127 Z3254 127),(R Z6942 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z269,(R (R Z4900 u48 48) u112 112),Z269,Z269⟩,⟨Z1377,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1377,Z1377⟩,⟨Z2367,Z6260,Z2367,Z2367⟩,⟨Z3533,Z7112,Z3533,Z3533⟩⟩,⟨⟨Z567,(R (R Z5018 u36 36) u76 76),Z567,Z567⟩,⟨Z1514,(R (R Z5648 u48 48) u112 112),Z1514,Z1514⟩,⟨(R Z2672 u36 36),(R Z6600 u122 122),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3774,(R (R Z7247 u94 94) u122 122),Z3774,Z3774⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5153 u36 36) u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1899,(R (R Z5834 u48 48) u112 112),Z1899,Z1899⟩,⟨(R u63 Z3037 63),Z6775,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4146,Z7570,Z4146,Z4146⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4712 u48 48) u112 112),Z88,Z88⟩,⟨Z1264,(R (R (R Z5303 u48 48) u84 84) u112 112),Z1264,Z1264⟩,⟨Z2235,Z6111,Z2235,Z2235⟩,⟨(R u127 Z3291 127),(R (R Z6984 u70 70) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4923 u76 76) u84 84),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1401,(R (R Z5489 u87 87) u106 106),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6330,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3594,Z7158,Z3594,Z3594⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5057 u84 84) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1627 u24 24),(R (R Z5703 u48 48) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u118 Z2790 118),(R Z6672 u122 122),(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3849,Z7299,Z3849,Z3849⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5190,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R u34 Z1935 34) 40),(R (R Z5869 u48 48) u112 112),(R u40 (R u34 Z1935 34) 40),(R u40 (R u34 Z1935 34) 40)⟩,⟨Z3091,(R Z6828 u122 122),Z3091,Z3091⟩,⟨(R Z4266 u86 86),(R Z7635 u94 94),(R Z4266 u86 86),(R Z4266 u86 86)⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4768 u84 84) u86 86),Z146,Z146⟩,⟨Z1296,(R Z5339 u86 86),Z1296,Z1296⟩,⟨(R (R Z2292 u76 76) u106 106),Z6170,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3357,(R (R Z7028 u70 70) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4956 u36 36) u76 76) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,(R (R Z5538 u48 48) u112 112),Z1427,Z1427⟩,⟨(R u113 Z2531 113),Z6460,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3639,Z7184,Z3639,Z3639⟩⟩,⟨⟨Z693,(R (R Z5081 u86 86) u106 106),Z693,Z693⟩,⟨Z1765,(R (R Z5754 u36 36) u106 106),Z1765,Z1765⟩,⟨(R u127 Z2846 127),(R Z6716 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3881,(R (R Z7350 u94 94) u116 116),Z3881,Z3881⟩⟩,⟨⟨Z935,(R (R Z5207 u84 84) u86 86),Z935,Z935⟩,⟨(R Z2028 u104 104),Z6011,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3152 127),(R Z6889 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R (R (R Z4356 u48 48) u87 87) u112 112),(R Z7684 u122 122),(R (R (R Z4356 u48 48) u87 87) u112 112),(R (R (R Z4356 u48 48) u87 87) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4498 u48 48) u112 112),(R Z7836 u122 122),(R u65 Z21 65)⟩,⟨(R (R Z1071 u86 86) u87 87),(R (R (R Z5243 u48 48) u84 84) u112 112),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R Z2133 u106 106),(R Z6054 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3232 63),(R Z6920 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4859 u36 36),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1338 u122 122),(R (R Z5380 u36 36) u86 86),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2344,(R Z6222 u116 116),Z2344,Z2344⟩,⟨Z3465,(R Z7067 u122 122),Z3465,Z3465⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4995 u76 76) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1502,Z5599,Z1502,Z1502⟩,⟨(R u49 Z2610 49),(R (R Z6523 u94 94) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3726,Z7230,Z3726,Z3726⟩⟩,⟨⟨(R u79 Z743 79),Z5129,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R Z5803 u48 48) u112 112),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2977,Z6751,Z2977,Z2977⟩,⟨(R Z4070 u76 76),(R Z7440 u94 94),(R Z4070 u76 76),(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4624 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R (R (R Z1230 u84 84) u86 86) u87 87) 88),(R (R Z5275 u36 36) u84 84),(R u88 (R (R (R Z1230 u84 84) u86 86) u87 87) 88),(R u88 (R (R (R Z1230 u84 84) u86 86) u87 87) 88)⟩,⟨Z2189,(R Z6084 u70 70),Z2189,Z2189⟩,⟨(R u127 Z3258 127),(R (R Z6960 u70 70) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z273,(R Z4907 u76 76),Z273,Z273⟩,⟨Z1388,(R (R Z5421 u36 36) u87 87),Z1388,Z1388⟩,⟨Z2382,Z6276,Z2382,Z2382⟩,⟨Z3540,(R Z7117 u122 122),Z3540,Z3540⟩⟩,⟨⟨Z581,(R (R (R Z5025 u48 48) u76 76) u112 112),Z581,Z581⟩,⟨Z1518,Z5654,Z1518,Z1518⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6615,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3799,Z7278,Z3799,Z3799⟩⟩,⟨⟨(R u15 Z760 15),Z5157,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1911,Z1911⟩,⟨(R u127 Z3051 127),(R Z6782 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z4182,(R Z7583 u94 94),Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4720 u48 48) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1283,(R Z5310 u84 84),Z1283,Z1283⟩,⟨Z2240,(R Z6128 u94 94),Z2240,Z2240⟩,⟨(R u127 Z3297 127),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4928 u76 76) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1405,(R (R (R Z5504 u48 48) u87 87) u112 112),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6340 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3603,Z7163,Z3603,Z3603⟩⟩,⟨⟨(R u79 Z656 79),(R Z5061 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5713 u36 36) u48 48) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 (R Z2801 u86 86) 118),(R Z6680 u116 116),(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩,⟨Z3861,(R Z7321 u94 94),Z3861,Z3861⟩⟩,⟨⟨Z875,(R (R Z5195 u84 84) u86 86),Z875,Z875⟩,⟨(R u118 Z1958 118),(R Z5942 u116 116),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z3116,(R Z6835 u94 94),Z3116,Z3116⟩,⟨(R Z4290 u86 86),(R (R Z7642 u94 94) u122 122),(R Z4290 u86 86),(R Z4290 u86 86)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4777 u84 84) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1300,(R (R Z5353 u36 36) u86 86),Z1300,Z1300⟩,⟨Z2300,Z6184,Z2300,Z2300⟩,⟨Z3380,Z7038,Z3380,Z3380⟩⟩,⟨⟨Z459,(R Z4967 u76 76),Z459,Z459⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5552 u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2535 113),Z6476,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3645,(R Z7191 u94 94),Z3645,Z3645⟩⟩,⟨⟨Z710,(R (R Z5095 u87 87) u106 106),Z710,Z710⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R (R Z5764 u36 36) u48 48) u112 112),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6723 u70 70),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3885,(R Z7387 u122 122),Z3885,Z3885⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5220 u84 84) u87 87),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u40 Z2040 40),(R Z6019 u116 116),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3163 127),(R (R Z6898 u70 70) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4398,(R (R Z7709 u94 94) u116 116),Z4398,Z4398⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4522,(R Z7845 u122 122),(R u65 Z25 65)⟩,⟨Z1081,(R (R Z5258 u36 36) u84 84),Z1081,Z1081⟩,⟨Z2139,(R (R Z6060 u70 70) u94 94),Z2139,Z2139⟩,⟨(R u63 Z3244 63),(R Z6927 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4866 u36 36),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1343,(R Z5389 u86 86),Z1343,Z1343⟩,⟨Z2353,(R Z6232 u122 122),Z2353,Z2353⟩,⟨Z3491,Z7077,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z519 15),(R Z5003 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1506,(R (R (R Z5613 u36 36) u48 48) u112 112),Z1506,Z1506⟩,⟨(R u113 Z2635 113),Z6571,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3737,(R Z7235 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u79 Z747 79),(R Z5138 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z5814,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨Z2984,Z6760,Z2984,Z2984⟩,⟨(R (R (R Z4108 u48 48) u76 76) u112 112),Z7463,(R (R (R Z4108 u48 48) u76 76) u112 112),(R (R (R Z4108 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1235,(R Z5284 u84 84),Z1235,Z1235⟩,⟨Z2217,(R (R Z6091 u70 70) u116 116),Z2217,Z2217⟩,⟨(R u127 Z3263 127),(R Z6973 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4912 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1393,(R Z5441 u87 87),Z1393,Z1393⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6290 u122 122),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3560,(R Z7123 u94 94),Z3560,Z3560⟩⟩,⟨⟨Z588,(R Z5033 u76 76),Z588,Z588⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5662,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6625 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3827,Z7283,Z3827,Z3827⟩⟩,⟨⟨(R u79 Z786 79),Z5164,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1920,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1920,Z1920⟩,⟨(R u127 Z3062 127),(R Z6792 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4210 u84 84),(R Z7604 u122 122),(R Z4210 u84 84),(R Z4210 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4741 u36 36) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1288,(R (R (R (R Z5323 u48 48) u86 86) u87 87) u112 112),Z1288,Z1288⟩,⟨Z2246,Z6147,Z2246,Z2246⟩,⟨Z3320,(R Z7011 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4938 u76 76) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1409,(R Z5511 u36 36),Z1409,Z1409⟩,⟨(R u49 Z2522 49),Z6428,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3616,(R Z7169 u122 122),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5066 u84 84) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5721 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R Z2805 u86 86) 118),(R Z6692 u116 116),(R u118 (R Z2805 u86 86) 118),(R u118 (R Z2805 u86 86) 118)⟩,⟨Z3868,Z7335,Z3868,Z3868⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z5199 u84 84) u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u40 Z1980 40),Z5964,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6873 u122 122),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,⟨(R (R (R Z4298 u48 48) u86 86) u112 112),Z7662,(R (R (R Z4298 u48 48) u86 86) u112 112),(R (R (R Z4298 u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4782 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1304,(R Z5361 u86 86),Z1304,Z1304⟩,⟨Z2326,(R Z6192 u94 94),Z2326,Z2326⟩,⟨Z3418,Z7044,Z3418,Z3418⟩⟩,⟨⟨Z478,(R Z4973 u76 76),Z478,Z478⟩,⟨Z1452,(R (R Z5562 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2540 113),(R Z6498 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3663,Z7197,Z3663,Z3663⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5104,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1798,(R (R (R Z5779 u36 36) u48 48) u112 112),Z1798,Z1798⟩,⟨(R u49 Z2920 49),(R (R Z6730 u70 70) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3994,Z7411,Z3994,Z3994⟩⟩,⟨⟨Z973,(R (R Z5225 u36 36) u84 84),Z973,Z973⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z6031 u70 70),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3175,(R Z6904 u70 70),Z3175,Z3175⟩,⟨(R (R Z4408 u48 48) u112 112),(R (R Z7724 u94 94) u116 116),(R (R Z4408 u48 48) u112 112),(R (R Z4408 u48 48) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4444 u106 106),(R Z7775 u122 122),(R u1 Z4 1)⟩,⟨Z984,(R Z5230 u84 84),Z984,Z984⟩,⟨(R Z2104 u33 33),(R Z6038 u70 70),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3200,(R Z6911 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4803 u36 36) u87 87),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1316,(R Z5371 u86 86),Z1316,Z1316⟩,⟨Z2331,Z6211,Z2331,Z2331⟩,⟨Z3437,(R Z7050 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z484,(R Z4980 u76 76),Z484,Z484⟩,⟨Z1492,(R (R Z5573 u48 48) u112 112),Z1492,Z1492⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6511 u94 94),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3697,(R Z7216 u94 94),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5111 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1809,Z5791,Z1809,Z1809⟩,⟨(R u113 Z2953 113),(R Z6737 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4014,Z7426,Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4574 u36 36) u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z5268 u36 36) u84 84),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u34 Z2147 34),(R Z6071 u70 70),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u127 Z3251 127),(R Z6938 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z264,(R (R Z4890 u48 48) u112 112),Z264,Z264⟩,⟨Z1371,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1371,Z1371⟩,⟨Z2358,Z6248,Z2358,Z2358⟩,⟨Z3506,(R Z7106 u122 122),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5013 u36 36) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1511,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1511,Z1511⟩,⟨(R Z2668 u36 36),(R Z6591 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3763,(R Z7243 u94 94),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z752 79),Z5147,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1892 u33 33),(R (R Z5824 u48 48) u112 112),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z3018,Z6767,Z3018,Z3018⟩,⟨Z4138,(R Z7480 u116 116),Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4696 u48 48) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1260,(R (R Z5297 u84 84) u106 106),Z1260,Z1260⟩,⟨Z2225,Z6104,Z2225,Z2225⟩,⟨(R u63 Z3269 63),(R (R Z6979 u70 70) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4918 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1398,(R (R (R Z5477 u48 48) u87 87) u112 112),Z1398,Z1398⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6308 u94 94),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3578,(R Z7144 u122 122),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5679,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 Z2781 118),Z6660,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3842,(R (R Z7291 u116 116) u122 122),Z3842,Z3842⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5187 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1926 40),(R (R Z5863 u48 48) u112 112),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z3085,(R Z6818 u94 94),Z3085,Z3085⟩,⟨(R Z4250 u84 84),(R Z7629 u122 122),(R Z4250 u84 84),(R Z4250 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4761 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1293,(R Z5334 u86 86),Z1293,Z1293⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6160 u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3328,(R (R Z7024 u70 70) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4950 u76 76) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,(R Z5532 u36 36),Z1414,Z1414⟩,⟨(R u113 Z2528 113),(R Z6449 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3633,(R Z7177 u94 94),Z3633,Z3633⟩⟩,⟨⟨Z689,(R Z5074 u86 86),Z689,Z689⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R Z5743 u48 48) u112 112),(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36)⟩,⟨(R u127 Z2834 127),(R Z6713 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3878,(R Z7347 u94 94),Z3878,Z3878⟩⟩,⟨⟨Z917,(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),Z917,Z917⟩,⟨(R Z2024 u104 104),Z5996,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3128 63),(R Z6885 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R (R Z4332 u36 36) u87 87),(R Z7679 u116 116),(R (R Z4332 u36 36) u87 87),(R (R Z4332 u36 36) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4466,(R Z7811 u122 122),(R (R u1 Z18 1) u33 33)⟩,⟨Z1023,(R Z5236 u84 84),Z1023,Z1023⟩,⟨Z2128,(R Z6050 u70 70),Z2128,Z2128⟩,⟨(R u118 Z3211 118),(R (R Z6916 u70 70) u122 122),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4822 u48 48) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1335 u94 94),(R (R Z5376 u36 36) u86 86),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2341,Z6216,Z2341,Z2341⟩,⟨Z3460,(R Z7057 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z506 u76 76),(R Z4988 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1497 u94 94),(R (R Z5583 u48 48) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2594,(R Z6516 u94 94),Z2594,Z2594⟩,⟨Z3718,(R Z7226 u122 122),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5123 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1815,(R Z5800 u106 106),Z1815,Z1815⟩,⟨(R Z2961 u122 122),(R Z6747 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨(R Z4050 u76 76),(R Z7435 u94 94),(R Z4050 u76 76),(R Z4050 u76 76)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4606 u48 48) u112 112),Z35,Z35⟩,⟨(R Z1154 u24 24),(R (R Z5272 u36 36) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u34 Z2153 34),(R Z6080 u70 70),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u127 Z3255 127),(R (R Z6943 u70 70) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z270,Z4903,Z270,Z270⟩,⟨Z1381,(R Z5415 u86 86),Z1381,Z1381⟩,⟨Z2368,Z6264,Z2368,Z2368⟩,⟨Z3536,Z7113,Z3536,Z3536⟩⟩,⟨⟨Z576,(R (R Z5019 u36 36) u76 76),Z576,Z576⟩,⟨Z1515,(R (R Z5649 u48 48) u112 112),Z1515,Z1515⟩,⟨(R Z2673 u36 36),Z6607,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3793,Z7260,Z3793,Z3793⟩⟩,⟨⟨(R u79 Z757 79),(R Z5154 u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1900,Z5835,Z1900,Z1900⟩,⟨(R u127 Z3045 127),(R Z6776 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R (R Z4174 u48 48) u112 112),Z7573,(R (R Z4174 u48 48) u112 112),(R (R Z4174 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4714 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1265,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1265,Z1265⟩,⟨Z2236,Z6112,Z2236,Z2236⟩,⟨(R u127 Z3292 127),(R (R Z6986 u70 70) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4924 u76 76) u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1402,(R (R (R (R Z5490 u48 48) u87 87) u106 106) u112 112),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6335,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3595,Z7159,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5058 u84 84) u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1628 u24 24),(R (R Z5704 u48 48) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u118 Z2791 118),Z6675,(R u118 Z2791 118),(R u118 Z2791 118)⟩,⟨Z3854,Z7302,Z3854,Z3854⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5192,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 (R u34 Z1937 34) 40),(R (R Z5871 u48 48) u112 112),(R u40 (R u34 Z1937 34) 40),(R u40 (R u34 Z1937 34) 40)⟩,⟨Z3094,(R Z6831 u94 94),Z3094,Z3094⟩,⟨(R Z4270 u86 86),(R Z7638 u94 94),(R Z4270 u86 86),(R Z4270 u86 86)⟩⟩⟩,⟨⟨⟨Z149,(R Z4771 u84 84),Z149,Z149⟩,⟨Z1297,(R (R Z5342 u36 36) u86 86),Z1297,Z1297⟩,⟨(R (R Z2293 u76 76) u112 112),Z6172,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3359,(R (R Z7030 u70 70) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z4962 u48 48) u76 76) u87 87) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1433,(R (R (R Z5547 u36 36) u48 48) u112 112),Z1433,Z1433⟩,⟨(R u113 Z2532 113),Z6464,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3641,(R Z7185 u116 116),Z3641,Z3641⟩⟩,⟨⟨Z694,(R (R (R Z5084 u48 48) u86 86) u112 112),Z694,Z694⟩,⟨Z1783,(R Z5756 u36 36),Z1783,Z1783⟩,⟨(R u127 Z2849 127),(R Z6718 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3882,(R (R Z7352 u94 94) u122 122),Z3882,Z3882⟩⟩,⟨⟨Z941,(R (R Z5208 u84 84) u87 87),Z941,Z941⟩,⟨Z2029,Z6012,Z2029,Z2029⟩,⟨(R u127 Z3153 127),(R (R Z6890 u70 70) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4370,(R (R Z7686 u116 116) u122 122),Z4370,Z4370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4500 u48 48) u112 112),(R Z7837 u116 116),(R u65 Z22 65)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z5245 u84 84),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R Z2134 u106 106),(R Z6056 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3233 63),(R (R Z6921 u70 70) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4860 u36 36),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5381 u36 36) u86 86),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2345,(R Z6223 u116 116),Z2345,Z2345⟩,⟨Z3467,Z7070,Z3467,Z3467⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4998 u48 48) u76 76) u112 112),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1503,(R (R Z5604 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u113 Z2632 113),(R (R Z6524 u94 94) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3729,Z7232,Z3729,Z3729⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5134 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5807 u48 48) u112 112),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2978,Z6752,Z2978,Z2978⟩,⟨(R (R Z4084 u36 36) u76 76),(R (R Z7441 u94 94) u116 116),(R (R Z4084 u36 36) u76 76),(R (R Z4084 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z4636 u48 48) u112 112),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u88 (R (R (R Z1231 u84 84) u86 86) u87 87) 88),(R (R Z5276 u36 36) u84 84),(R u88 (R (R (R Z1231 u84 84) u86 86) u87 87) 88),(R u88 (R (R (R Z1231 u84 84) u86 86) u87 87) 88)⟩,⟨Z2191,(R Z6087 u70 70),Z2191,Z2191⟩,⟨(R u127 Z3259 127),(R (R Z6968 u70 70) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z300,(R Z4909 u76 76),Z300,Z300⟩,⟨Z1389,(R Z5422 u87 87),Z1389,Z1389⟩,⟨Z2383,Z6280,Z2383,Z2383⟩,⟨Z3542,(R Z7119 u94 94),Z3542,Z3542⟩⟩,⟨⟨Z585,(R Z5026 u76 76),Z585,Z585⟩,⟨Z1519,(R Z5656 u106 106),Z1519,Z1519⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6616,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3800,Z7279,Z3800,Z3800⟩⟩,⟨⟨(R u15 Z761 15),(R Z5158 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1912,(R Z5846 u106 106),Z1912,Z1912⟩,⟨(R u127 Z3056 127),Z6785,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4186,(R Z7584 u94 94),Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4733 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1285,(R Z5312 u84 84),Z1285,Z1285⟩,⟨Z2241,Z6136,Z2241,Z2241⟩,⟨(R u127 Z3299 127),(R (R (R Z6991 u70 70) u94 94) u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1406,(R Z5506 u87 87),Z1406,Z1406⟩,⟨(R u49 Z2509 49),(R Z6348 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3613,(R Z7164 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z657 79),(R Z5062 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1649 88),(R Z5715 u36 36),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6687 u122 122),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,⟨Z3863,(R Z7331 u122 122),Z3863,Z3863⟩⟩,⟨⟨Z887,(R (R Z5196 u84 84) u86 86),Z887,Z887⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R Z5955 u70 70),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z6836 u94 94) u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩,⟨(R Z4292 u86 86),Z7654,(R Z4292 u86 86),(R Z4292 u86 86)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4778 u84 84),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1301,(R Z5354 u86 86),Z1301,Z1301⟩,⟨Z2312,Z6186,Z2312,Z2312⟩,⟨Z3397,Z7040,Z3397,Z3397⟩⟩,⟨⟨Z471,(R Z4968 u76 76),Z471,Z471⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5555 u48 48) u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2536 113),(R Z6482 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3647,Z7193,Z3647,Z3647⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5100 u87 87),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z5768 u36 36) u106 106),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6726 u70 70),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,⟨Z3980,(R Z7389 u116 116),Z3980,Z3980⟩⟩,⟨⟨(R Z967 u84 84),(R Z5222 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z2046 40),(R Z6027 u122 122),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3164 127),(R (R Z6900 u70 70) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨Z4400,(R (R Z7720 u94 94) u116 116),Z4400,Z4400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4534,(R (R Z7847 u116 116) u122 122),(R u65 Z26 65)⟩,⟨Z1082,(R Z5259 u84 84),Z1082,Z1082⟩,⟨(R u34 Z2141 34),(R Z6066 u70 70),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u63 Z3247 63),(R (R Z6929 u70 70) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z255,(R Z4867 u36 36),Z255,Z255⟩,⟨Z1364,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1364,Z1364⟩,⟨Z2354,Z6234,Z2354,Z2354⟩,⟨Z3493,(R Z7079 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5005 u76 76) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,(R Z5614 u36 36),Z1507,Z1507⟩,⟨(R u113 Z2636 113),Z6580,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3739,(R Z7237 u122 122),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z748 79),Z5139,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z5816,Z1871,Z1871⟩,⟨Z2986,(R Z6761 u116 116),Z2986,Z2986⟩,⟨(R Z4121 u84 84),(R Z7465 u116 116),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4672 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1236,(R (R (R Z5288 u48 48) u84 84) u112 112),Z1236,Z1236⟩,⟨Z2218,(R (R Z6092 u70 70) u116 116),Z2218,Z2218⟩,⟨Z3264,(R Z6974 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z328 79),(R Z4913 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1394,(R (R Z5447 u87 87) u106 106),Z1394,Z1394⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6292 u122 122),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3561,(R Z7124 u94 94),Z3561,Z3561⟩⟩,⟨⟨Z589,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z589,Z589⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5665 u36 36) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2739 113),(R Z6627 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3828,(R Z7284 u116 116),Z3828,Z3828⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1922,(R (R Z5853 u48 48) u112 112),Z1922,Z1922⟩,⟨(R u127 Z3063 127),Z6806,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R (R Z4216 u36 36) u84 84),(R Z7611 u122 122),(R (R Z4216 u36 36) u84 84),(R (R Z4216 u36 36) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4744 u76 76) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1289,(R (R Z5330 u36 36) u86 86),Z1289,Z1289⟩,⟨Z2252,Z6152,Z2252,Z2252⟩,⟨Z3324,(R Z7012 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4941 u76 76) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1410,Z5512,Z1410,Z1410⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6436,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3618,(R (R Z7171 u116 116) u122 122),Z3618,Z3618⟩⟩,⟨⟨Z669,(R Z5067 u84 84),Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5723,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,(R Z6699 u122 122),Z2806,Z2806⟩,⟨Z3873,Z7338,Z3873,Z3873⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R (R Z5200 u84 84) u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u40 Z1983 40),Z5968,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z3122 u116 116),(R Z6875 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩,⟨(R (R (R Z4300 u48 48) u86 86) u112 112),(R Z7664 u116 116),(R (R (R Z4300 u48 48) u86 86) u112 112),(R (R (R Z4300 u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4785 u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1305,(R (R Z5363 u36 36) u86 86),Z1305,Z1305⟩,⟨Z2327,Z6199,Z2327,Z2327⟩,⟨Z3420,Z7045,Z3420,Z3420⟩⟩,⟨⟨Z480,(R Z4974 u76 76),Z480,Z480⟩,⟨Z1470,(R Z5566 u106 106),Z1470,Z1470⟩,⟨Z2541,(R Z6499 u94 94),Z2541,Z2541⟩,⟨Z3665,Z7198,Z3665,Z3665⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5106,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1799,(R (R (R Z5783 u36 36) u48 48) u112 112),Z1799,Z1799⟩,⟨(R u49 Z2921 49),Z6731,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3998,Z7415,Z3998,Z3998⟩⟩,⟨⟨Z974,(R Z5226 u84 84),Z974,Z974⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),(R Z6032 u70 70),(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,⟨Z3177,(R Z6905 u70 70),Z3177,Z3177⟩,⟨Z4424,(R (R Z7726 u94 94) u122 122),Z4424,Z4424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4448,(R Z7786 u122 122),(R u1 Z5 1)⟩,⟨Z985,(R (R (R Z5231 u48 48) u84 84) u112 112),Z985,Z985⟩,⟨(R Z2107 u33 33),(R Z6040 u70 70),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z3201 u54 54),(R Z6912 u70 70),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z194,(R Z4804 u87 87),Z194,Z194⟩,⟨Z1317,(R (R Z5373 u36 36) u86 86),Z1317,Z1317⟩,⟨Z2338,Z6212,Z2338,Z2338⟩,⟨Z3452,(R Z7052 u122 122),Z3452,Z3452⟩⟩,⟨⟨Z485,(R (R Z4981 u36 36) u76 76),Z485,Z485⟩,⟨(R Z1494 u94 94),(R (R Z5577 u48 48) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2550 49),(R Z6512 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3703,Z7222,Z3703,Z3703⟩⟩,⟨⟨(R u15 Z732 15),Z5114,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1812,(R (R Z5792 u48 48) u112 112),Z1812,Z1812⟩,⟨(R u113 Z2955 113),Z6742,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4024 u106 106),Z7429,(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4576 u36 36) u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5269 u36 36) u84 84),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u34 Z2150 34),(R Z6072 u70 70),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u127 Z3252 127),(R Z6940 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z267,(R (R Z4894 u48 48) u112 112),Z267,Z267⟩,⟨Z1375,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1375,Z1375⟩,⟨Z2365,(R Z6250 u94 94),Z2365,Z2365⟩,⟨Z3528,(R Z7107 u94 94),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1512,(R Z5636 u106 106),Z1512,Z1512⟩,⟨(R Z2670 u36 36),(R Z6597 u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3771,(R Z7244 u94 94),Z3771,Z3771⟩⟩,⟨⟨(R u79 Z753 79),(R Z5148 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1893 u33 33),(R (R Z5828 u48 48) u112 112),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u63 Z3024 63),(R Z6768 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4140,(R (R Z7487 u116 116) u122 122),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4708,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1261,(R (R (R Z5299 u48 48) u84 84) u112 112),Z1261,Z1261⟩,⟨Z2229,Z6106,Z2229,Z2229⟩,⟨(R u63 Z3271 63),(R (R Z6981 u70 70) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4920 u76 76),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1399,(R Z5479 u87 87),Z1399,Z1399⟩,⟨Z2401,Z6318,Z2401,Z2401⟩,⟨Z3589,Z7146,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 Z2782 118),(R Z6663 u116 116),(R u118 Z2782 118),(R u118 Z2782 118)⟩,⟨Z3847,Z7295,Z3847,Z3847⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5188 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1928 40),(R (R Z5864 u48 48) u112 112),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3086,Z6824,Z3086,Z3086⟩,⟨(R Z4258 u86 86),(R (R Z7631 u116 116) u122 122),(R Z4258 u86 86),(R Z4258 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4764 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1294,(R Z5335 u86 86),Z1294,Z1294⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6167 u122 122),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3351,(R (R Z7026 u70 70) u122 122),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4952 u76 76) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1421,Z5533,Z1421,Z1421⟩,⟨(R u113 Z2529 113),(R Z6450 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3635,Z7179,Z3635,Z3635⟩⟩,⟨⟨Z690,(R (R Z5078 u36 36) u86 86),Z690,Z690⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R Z5748 u48 48) u112 112),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u127 Z2837 127),(R Z6714 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3879,(R Z7348 u94 94),Z3879,Z3879⟩⟩,⟨⟨Z922,(R (R Z5205 u84 84) u86 86),Z922,Z922⟩,⟨(R Z2025 u104 104),Z5999,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3140 63),(R Z6886 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R (R Z4344 u87 87) u106 106),(R Z7681 u122 122),(R (R Z4344 u87 87) u106 106),(R (R Z4344 u87 87) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4470,(R Z7814 u122 122),(R u65 Z19 65)⟩,⟨Z1025,(R (R Z5237 u36 36) u84 84),Z1025,Z1025⟩,⟨(R Z2130 u106 106),(R Z6051 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u118 Z3217 118),(R Z6917 u70 70),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4839 u36 36),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R (R (R Z5378 u36 36) u48 48) u86 86) u112 112),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2342,Z6219,Z2342,Z2342⟩,⟨Z3462,Z7062,Z3462,Z3462⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4989 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1499,(R Z5591 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2597 49),(R Z6520 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3719,(R Z7227 u94 94),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z741 15),Z5127,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,(R Z5801 u106 106),Z1817,Z1817⟩,⟨Z2966,Z6748,Z2966,Z2966⟩,⟨(R (R Z4058 u76 76) u86 86),(R Z7436 u94 94),(R (R Z4058 u76 76) u86 86),(R (R Z4058 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4608 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1228 88),(R (R (R (R Z5273 u36 36) u48 48) u84 84) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u34 Z2154 34),(R Z6082 u70 70),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u127 Z3256 127),(R (R Z6945 u70 70) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z271,(R (R Z4904 u76 76) u84 84),Z271,Z271⟩,⟨Z1382,(R Z5419 u87 87),Z1382,Z1382⟩,⟨(R Z2369 u48 48),Z6272,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3538,Z7114,Z3538,Z3538⟩⟩,⟨⟨Z579,(R (R Z5020 u36 36) u76 76),Z579,Z579⟩,⟨Z1516,Z5650,Z1516,Z1516⟩,⟨Z2700,Z6608,Z2700,Z2700⟩,⟨Z3794,Z7261,Z3794,Z3794⟩⟩,⟨⟨Z758,(R Z5155 u36 36),Z758,Z758⟩,⟨Z1901,(R Z5838 u106 106),Z1901,Z1901⟩,⟨(R u127 Z3049 127),Z6780,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R (R Z4176 u48 48) u112 112),(R Z7575 u116 116),(R (R Z4176 u48 48) u112 112),(R (R Z4176 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4716 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1268,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1268,Z1268⟩,⟨Z2237,Z6120,Z2237,Z2237⟩,⟨(R u127 Z3294 127),(R (R Z6987 u70 70) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4926 u76 76) u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1403,(R (R Z5492 u87 87) u106 106),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6336,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3596,(R Z7160 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z647 79),(R Z5059 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,Z5707,Z1629,Z1629⟩,⟨(R u118 Z2793 118),(R Z6678 u116 116),(R u118 Z2793 118),(R u118 Z2793 118)⟩,⟨Z3858,(R Z7304 u116 116),Z3858,Z3858⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5193 u84 84) u86 86) u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1939 40),Z5872,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z3096,(R Z6833 u94 94),Z3096,Z3096⟩,⟨(R Z4284 u86 86),(R Z7639 u94 94),(R Z4284 u86 86),(R Z4284 u86 86)⟩⟩⟩,⟨⟨⟨Z158,(R Z4772 u84 84),Z158,Z158⟩,⟨Z1298,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1298,Z1298⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6175,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3375,(R (R (R Z7035 u70 70) u116 116) u122 122),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4963 u76 76) u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5548 u36 36),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2533 113),Z6472,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3642,(R Z7187 u122 122),Z3642,Z3642⟩⟩,⟨⟨Z695,(R Z5086 u86 86),Z695,Z695⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R (R Z5757 u36 36) u48 48) u112 112),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R Z2855 u87 87),(R Z6719 u70 70),(R Z2855 u87 87),(R Z2855 u87 87)⟩,⟨Z3883,(R Z7367 u116 116),Z3883,Z3883⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5212 u36 36) u84 84) u87 87),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u40 Z2033 40),Z6015,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3154 127),(R Z6895 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4374,(R Z7700 u94 94),Z4374,Z4374⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4510,(R Z7839 u122 122),(R u65 Z23 65)⟩,⟨(R Z1074 u86 86),(R (R Z5248 u36 36) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2135,(R (R Z6058 u70 70) u94 94),Z2135,Z2135⟩,⟨(R u63 Z3235 63),(R Z6924 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4861 u36 36) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5383 u86 86) u106 106),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2347,(R Z6224 u116 116),Z2347,Z2347⟩,⟨Z3488,(R Z7071 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z512,(R Z4999 u76 76),Z512,Z512⟩,⟨Z1504,Z5606,Z1504,Z1504⟩,⟨(R u113 Z2633 113),(R (R Z6531 u94 94) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3733,Z7233,Z3733,Z3733⟩⟩,⟨⟨(R u79 Z745 79),Z5136,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z5812 u48 48) u112 112),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2981,(R Z6753 u94 94),Z2981,Z2981⟩,⟨(R (R Z4096 u76 76) u106 106),(R (R Z7443 u94 94) u122 122),(R (R Z4096 u76 76) u106 106),(R (R Z4096 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4652 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R (R Z1233 u84 84) u87 87) 88),(R (R (R Z5281 u48 48) u84 84) u112 112),(R u88 (R (R Z1233 u84 84) u87 87) 88),(R u88 (R (R Z1233 u84 84) u87 87) 88)⟩,⟨Z2212,(R Z6088 u70 70),Z2212,Z2212⟩,⟨(R u127 Z3260 127),(R (R Z6970 u70 70) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4910 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1390,(R (R Z5424 u87 87) u106 106),Z1390,Z1390⟩,⟨Z2384,(R Z6282 u116 116),Z2384,Z2384⟩,⟨Z3553,(R Z7120 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z586,(R Z5027 u76 76),Z586,Z586⟩,⟨Z1520,(R (R Z5659 u48 48) u112 112),Z1520,Z1520⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6619 u116 116),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3823,(R Z7280 u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u15 Z763 15),Z5159,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1918,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1918,Z1918⟩,⟨(R u127 Z3057 127),Z6788,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4188,(R (R Z7585 u94 94) u116 116),Z4188,Z4188⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4734 u76 76) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1286,(R (R Z5313 u86 86) u87 87),Z1286,Z1286⟩,⟨Z2242,Z6139,Z2242,Z2242⟩,⟨Z3317,(R (R Z7006 u70 70) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z406,(R (R Z4935 u76 76) u84 84),Z406,Z406⟩,⟨Z1407,Z5509,Z1407,Z1407⟩,⟨(R u49 Z2515 49),(R Z6408 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3614,(R Z7166 u122 122),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5063 u36 36) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1650 88),(R Z5716 u36 36),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u118 (R Z2803 u86 86) 118),(R Z6688 u122 122),(R u118 (R Z2803 u86 86) 118),(R u118 (R Z2803 u86 86) 118)⟩,⟨Z3864,(R Z7332 u94 94),Z3864,Z3864⟩⟩,⟨⟨Z888,(R (R Z5197 u84 84) u86 86),Z888,Z888⟩,⟨Z1977,(R Z5956 u70 70),Z1977,Z1977⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z6838 u94 94) u122 122),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,⟨(R Z4294 u86 86),Z7655,(R Z4294 u86 86),(R Z4294 u86 86)⟩⟩⟩,⟨⟨⟨Z174,(R Z4779 u84 84),Z174,Z174⟩,⟨Z1302,(R (R Z5356 u86 86) u106 106),Z1302,Z1302⟩,⟨Z2318,(R Z6189 u94 94),Z2318,Z2318⟩,⟨Z3412,Z7041,Z3412,Z3412⟩⟩,⟨⟨Z472,(R (R Z4969 u36 36) u76 76),Z472,Z472⟩,⟨(R (R Z1446 u76 76) u84 84),Z5558,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2537 113),(R Z6484 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3649,Z7194,Z3649,Z3649⟩⟩,⟨⟨(R Z719 u70 70),Z5102,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1796,(R (R (R (R Z5770 u36 36) u48 48) u106 106) u112 112),Z1796,Z1796⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6727 u70 70),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,⟨(R Z3982 u84 84),(R Z7392 u116 116),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩,⟨⟨(R Z969 u87 87),(R Z5223 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),(R Z6028 u122 122),(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨(R u127 Z3165 127),(R Z6901 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨Z4402,(R (R Z7722 u94 94) u122 122),Z4402,Z4402⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4540 u48 48) u112 112),(R (R Z7850 u116 116) u122 122),(R u65 Z27 65)⟩,⟨Z1084,(R (R (R Z5264 u48 48) u84 84) u112 112),Z1084,Z1084⟩,⟨(R u34 Z2144 34),(R Z6067 u70 70),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u127 Z3248 127),(R (R Z6931 u70 70) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z261,(R Z4869 u106 106),Z261,Z261⟩,⟨Z1366,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1366,Z1366⟩,⟨Z2355,Z6242,Z2355,Z2355⟩,⟨Z3495,(R Z7081 u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1508,(R Z5615 u36 36),Z1508,Z1508⟩,⟨(R Z2645 u116 116),Z6584,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3741,(R Z7239 u94 94),Z3741,Z3741⟩⟩,⟨⟨(R u79 Z749 79),(R Z5141 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1873,(R Z5817 u106 106),Z1873,Z1873⟩,⟨Z2989,(R Z6763 u122 122),Z2989,Z2989⟩,⟨(R Z4122 u84 84),(R Z7467 u122 122),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4676,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1248,(R (R Z5293 u84 84) u106 106),Z1248,Z1248⟩,⟨Z2219,(R (R Z6098 u70 70) u122 122),Z2219,Z2219⟩,⟨(R u63 Z3265 63),(R Z6976 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4914 u76 76) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1395,(R (R Z5464 u36 36) u87 87),Z1395,Z1395⟩,⟨(R (R Z2397 u106 106) u112 112),Z6300,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3572,(R (R Z7125 u94 94) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z590,(R (R Z5040 u76 76) u106 106),Z590,Z590⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5667 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2743 113),(R Z6628 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3830,(R Z7286 u122 122),Z3830,Z3830⟩⟩,⟨⟨(R u79 Z792 79),(R Z5176 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,(R (R Z5857 u48 48) u112 112),Z1923,Z1923⟩,⟨Z3068,(R Z6807 u94 94),Z3068,Z3068⟩,⟨(R (R Z4226 u84 84) u106 106),Z7618,(R (R Z4226 u84 84) u106 106),(R (R Z4226 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4751 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1290,(R Z5331 u86 86),Z1290,Z1290⟩,⟨Z2258,Z6155,Z2258,Z2258⟩,⟨Z3325,(R (R Z7013 u70 70) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4942 u36 36) u76 76) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R Z5514 u106 106),Z1411,Z1411⟩,⟨(R u113 Z2525 113),(R Z6440 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3619,Z7173,Z3619,Z3619⟩⟩,⟨⟨Z671,(R (R (R Z5069 u48 48) u84 84) u112 112),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5724,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),(R Z6700 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3874,Z7339,Z3874,Z3874⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5201 u84 84) u86 86) u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1989,Z5980,Z1989,Z1989⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6878 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩,⟨(R Z4306 u86 86),Z7673,(R Z4306 u86 86),(R Z4306 u86 86)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4789 u36 36) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1306,(R Z5364 u86 86),Z1306,Z1306⟩,⟨Z2328,Z6200,Z2328,Z2328⟩,⟨Z3432,Z7047,Z3432,Z3432⟩⟩,⟨⟨Z481,(R (R (R Z4975 u48 48) u76 76) u112 112),Z481,Z481⟩,⟨Z1471,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2543 49),(R Z6500 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3689,(R Z7199 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5108 u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1800,(R (R (R Z5784 u36 36) u48 48) u112 112),Z1800,Z1800⟩,⟨(R u49 Z2930 49),Z6732,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z4000,(R Z7422 u122 122),Z4000,Z4000⟩⟩,⟨⟨Z978,(R Z5227 u84 84),Z978,Z978⟩,⟨Z2083,(R Z6034 u70 70),Z2083,Z2083⟩,⟨Z3196,(R (R Z6906 u70 70) u94 94),Z3196,Z3196⟩,⟨Z4426,(R (R Z7727 u94 94) u116 116),Z4426,Z4426⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4454 u48 48) u112 112),Z7804,(R u1 Z8 1)⟩,⟨Z986,(R Z5232 u84 84),Z986,Z986⟩,⟨(R Z2108 u33 33),(R Z6042 u70 70),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z3202 u54 54),(R Z6913 u70 70),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u1 Z200 1),Z4817,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1322,(R (R Z5374 u36 36) u86 86),Z1322,Z1322⟩,⟨Z2339,Z6214,Z2339,Z2339⟩,⟨Z3456,Z7053,Z3456,Z3456⟩⟩,⟨⟨Z491,(R Z4982 u76 76),Z491,Z491⟩,⟨(R Z1495 u94 94),(R (R Z5581 u48 48) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6513 u94 94),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3704,Z7223,Z3704,Z3704⟩⟩,⟨⟨(R u15 Z737 15),(R Z5117 u36 36),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1813,(R Z5796 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2956 113),Z6744,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R (R Z4034 u48 48) u112 112),(R Z7431 u116 116),(R (R Z4034 u48 48) u112 112),(R (R Z4034 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4580 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1151 u24 24),(R (R (R Z5270 u36 36) u84 84) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u34 Z2151 34),(R Z6078 u70 70),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u127 Z3253 127),(R Z6941 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z268,Z4896,Z268,Z268⟩,⟨Z1376,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1376,Z1376⟩,⟨Z2366,(R Z6252 u94 94),Z2366,Z2366⟩,⟨Z3531,Z7109,Z3531,Z3531⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z5017 u36 36) u48 48) u76 76) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1513,(R (R Z5643 u48 48) u112 112),Z1513,Z1513⟩,⟨(R Z2671 u36 36),(R Z6599 u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3773,(R (R Z7245 u94 94) u116 116),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5150 u36 36) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1894 u33 33),(R (R Z5833 u48 48) u112 112),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u63 Z3025 63),Z6774,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4142,(R Z7567 u94 94),Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R (R Z4710 u48 48) u112 112),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1262,(R Z5302 u84 84),Z1262,Z1262⟩,⟨Z2230,Z6108,Z2230,Z2230⟩,⟨(R u63 Z3273 63),(R (R Z6983 u70 70) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z353,(R (R (R Z4921 u76 76) u84 84) u86 86),Z353,Z353⟩,⟨Z1400,(R (R (R Z5484 u48 48) u87 87) u112 112),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6320,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3591,(R Z7151 u122 122),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,(R (R Z5698 u48 48) u112 112),Z1606,Z1606⟩,⟨(R u118 Z2787 118),(R Z6664 u116 116),(R u118 Z2787 118),(R u118 Z2787 118)⟩,⟨Z3848,(R Z7296 u94 94),Z3848,Z3848⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5189 u48 48) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u34 Z1931 34),(R (R Z5865 u48 48) u112 112),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z3087,(R Z6826 u116 116),Z3087,Z3087⟩,⟨(R Z4262 u86 86),(R Z7634 u94 94),(R Z4262 u86 86),(R Z4262 u86 86)⟩⟩⟩,⟨⟨⟨Z141,Z4766,Z141,Z141⟩,⟨Z1295,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1295,Z1295⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6168 u122 122),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3352,(R Z7027 u70 70),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4954 u76 76) u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,(R Z5535 u106 106),Z1424,Z1424⟩,⟨(R u113 Z2530 113),(R Z6452 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3637,Z7183,Z3637,Z3637⟩⟩,⟨⟨Z691,(R Z5079 u86 86),Z691,Z691⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z5749 u48 48) u112 112),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u127 Z2840 127),(R Z6715 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3880,(R Z7349 u94 94),Z3880,Z3880⟩⟩,⟨⟨Z934,(R (R Z5206 u84 84) u86 86),Z934,Z934⟩,⟨(R Z2027 u104 104),Z6000,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3151 127),(R Z6888 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R (R (R Z4354 u48 48) u87 87) u112 112),(R Z7682 u116 116),(R (R (R Z4354 u48 48) u87 87) u112 112),(R (R (R Z4354 u48 48) u87 87) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4480,Z7833,(R u65 Z20 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5238 u84 84),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2131 u106 106),(R Z6052 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6919 u70 70),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4849 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5379 u36 36) u86 86),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2343,Z6220,Z2343,Z2343⟩,⟨Z3463,Z7063,Z3463,Z3463⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4992 u36 36) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1501,(R Z5598 u36 36),Z1501,Z1501⟩,⟨(R u49 Z2598 49),(R (R Z6522 u94 94) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3722,Z7229,Z3722,Z3722⟩⟩,⟨⟨(R u79 Z742 79),(R Z5128 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1853,Z5802,Z1853,Z1853⟩,⟨Z2976,Z6749,Z2976,Z2976⟩,⟨(R Z4066 u76 76),(R Z7439 u94 94),(R Z4066 u76 76),(R Z4066 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R (R (R Z1229 u84 84) u86 86) u87 87) 88),(R (R Z5274 u36 36) u84 84),(R u88 (R (R (R Z1229 u84 84) u86 86) u87 87) 88),(R u88 (R (R (R Z1229 u84 84) u86 86) u87 87) 88)⟩,⟨(R u34 Z2156 34),(R Z6083 u70 70),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u127 Z3257 127),(R Z6959 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z272,(R (R Z4905 u76 76) u86 86),Z272,Z272⟩,⟨Z1383,(R Z5420 u87 87),Z1383,Z1383⟩,⟨(R Z2370 u48 48),Z6275,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3539,(R Z7115 u116 116),Z3539,Z3539⟩⟩,⟨⟨Z580,(R (R Z5022 u76 76) u106 106),Z580,Z580⟩,⟨Z1517,(R Z5653 u36 36),Z1517,Z1517⟩,⟨(R u49 Z2719 49),Z6611,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3797,Z7267,Z3797,Z3797⟩⟩,⟨⟨(R u15 Z759 15),(R Z5156 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1906,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1906,Z1906⟩,⟨(R u127 Z3050 127),Z6781,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z4178,(R Z7577 u122 122),Z4178,Z4178⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4718 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1282,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1282,Z1282⟩,⟨Z2238,Z6124,Z2238,Z2238⟩,⟨(R u127 Z3295 127),(R (R Z6988 u70 70) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1404,(R (R (R Z5499 u48 48) u87 87) u112 112),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6338 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3602,(R Z7162 u122 122),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z648 79),(R Z5060 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1630 u24 24),(R Z5708 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u118 Z2796 118),(R Z6679 u116 116),(R u118 Z2796 118),(R u118 Z2796 118)⟩,⟨Z3860,Z7320,Z3860,Z3860⟩⟩,⟨⟨Z864,(R (R Z5194 u84 84) u86 86),Z864,Z864⟩,⟨(R u34 Z1942 34),(R Z5879 u70 70),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z3107,(R Z6834 u94 94),Z3107,Z3107⟩,⟨(R (R Z4288 u86 86) u106 106),(R (R Z7640 u94 94) u116 116),(R (R Z4288 u86 86) u106 106),(R (R Z4288 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4774 u36 36) u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1299,(R Z5350 u86 86),Z1299,Z1299⟩,⟨Z2295,Z6176,Z2295,Z2295⟩,⟨Z3378,Z7037,Z3378,Z3378⟩⟩,⟨⟨Z455,(R Z4966 u76 76),Z455,Z455⟩,⟨(R Z1442 u84 84),(R Z5550 u36 36),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2534 113),Z6474,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3644,Z7190,Z3644,Z3644⟩⟩,⟨⟨Z704,(R (R Z5092 u36 36) u87 87),Z704,Z704⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z5759 u36 36),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2859,(R (R Z6720 u70 70) u94 94),Z2859,Z2859⟩,⟨Z3884,(R Z7374 u116 116),Z3884,Z3884⟩⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R (R (R (R Z5218 u48 48) u84 84) u87 87) u112 112),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨(R u40 Z2034 40),Z6016,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3162 127),(R Z6896 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z4396 u106 106),(R Z7708 u94 94),(R Z4396 u106 106),(R Z4396 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4518,(R (R Z7841 u116 116) u122 122),(R u65 Z24 65)⟩,⟨(R Z1075 u87 87),(R (R (R Z5254 u48 48) u84 84) u112 112),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u34 Z2138 34),(R (R Z6059 u70 70) u94 94),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u63 Z3242 63),(R Z6926 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4864 u36 36) u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1341,Z1341⟩,⟨Z2348,(R Z6231 u122 122),Z2348,Z2348⟩,⟨Z3489,Z7074,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5002 u36 36) u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1505,(R Z5608 u36 36),Z1505,Z1505⟩,⟨(R u113 Z2634 113),(R (R Z6532 u94 94) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3735,Z7234,Z3735,Z3735⟩⟩,⟨⟨(R u79 Z746 79),Z5137,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z5813 u48 48) u112 112),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2982,Z6759,Z2982,Z2982⟩,⟨(R (R (R Z4106 u48 48) u76 76) u112 112),Z7456,(R (R (R Z4106 u48 48) u76 76) u112 112),(R (R (R Z4106 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5283 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2214,(R (R Z6090 u70 70) u116 116),Z2214,Z2214⟩,⟨(R u127 Z3261 127),(R (R Z6971 u70 70) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4911 u36 36) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1392,(R (R Z5433 u36 36) u87 87),Z1392,Z1392⟩,⟨Z2394,(R Z6284 u116 116),Z2394,Z2394⟩,⟨Z3559,(R Z7122 u94 94),Z3559,Z3559⟩⟩,⟨⟨Z587,(R (R Z5029 u76 76) u106 106),Z587,Z587⟩,⟨Z1526,Z5661,Z1526,Z1526⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6620 u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3826,(R Z7282 u122 122),Z3826,Z3826⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5161 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1919,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1919,Z1919⟩,⟨(R u127 Z3061 127),(R Z6790 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4204 u84 84),(R (R Z7587 u94 94) u122 122),(R Z4204 u84 84),(R Z4204 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4737 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1287,(R (R (R Z5317 u36 36) u86 86) u87 87),Z1287,Z1287⟩,⟨Z2245,Z6140,Z2245,Z2245⟩,⟨Z3318,(R Z7010 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4936 u76 76) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,Z5510,Z1408,Z1408⟩,⟨(R u49 Z2518 49),Z6416,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3615,(R Z7167 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z659 79),(R Z5064 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1655 u94 94),(R Z5718 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u118 (R Z2804 u86 86) 118),(R Z6691 u116 116),(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩,⟨Z3866,Z7334,Z3866,Z3866⟩⟩,⟨⟨Z889,(R (R (R Z5198 u36 36) u84 84) u86 86),Z889,Z889⟩,⟨(R u40 Z1978 40),Z5960,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z3120 u122 122),Z6870,(R Z3120 u122 122),(R Z3120 u122 122)⟩,⟨(R Z4296 u86 86),(R Z7659 u122 122),(R Z4296 u86 86),(R Z4296 u86 86)⟩⟩⟩,⟨⟨⟨Z180,(R (R (R Z4780 u48 48) u84 84) u112 112),Z180,Z180⟩,⟨Z1303,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1303,Z1303⟩,⟨Z2319,(R Z6190 u94 94),Z2319,Z2319⟩,⟨Z3417,(R Z7042 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z475,(R Z4970 u76 76),Z475,Z475⟩,⟨Z1447,Z5561,Z1447,Z1447⟩,⟨(R u113 Z2538 113),(R Z6492 u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3661,Z7196,Z3661,Z3661⟩⟩,⟨⟨(R Z720 u94 94),Z5103,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1797,(R (R (R Z5775 u36 36) u48 48) u112 112),Z1797,Z1797⟩,⟨Z2912,(R (R Z6728 u70 70) u116 116),Z2912,Z2912⟩,⟨(R Z3986 u86 86),(R (R Z7396 u116 116) u122 122),(R Z3986 u86 86),(R Z3986 u86 86)⟩⟩,⟨⟨Z972,(R Z5224 u84 84),Z972,Z972⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),(R Z6030 u70 70),(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨(R u127 Z3166 127),(R Z6902 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R (R Z4406 u48 48) u112 112),(R Z7723 u94 94),(R (R Z4406 u48 48) u112 112),(R (R Z4406 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,(R Z5266 u84 84),Z1093,Z1093⟩,⟨(R u34 Z2145 34),(R Z6068 u70 70),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3249 127),(R Z6934 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z262,(R (R Z4872 u48 48) u112 112),Z262,Z262⟩,⟨Z1369,(R (R Z5402 u86 86) u106 106),Z1369,Z1369⟩,⟨Z2356,Z6244,Z2356,Z2356⟩,⟨Z3496,Z7095,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z551 79),(R Z5010 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1509,(R (R Z5621 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2662,Z6587,Z2662,Z2662⟩,⟨Z3746,(R Z7240 u94 94),Z3746,Z3746⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5144 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1874,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1874,Z1874⟩,⟨Z2990,Z6764,Z2990,Z2990⟩,⟨(R Z4126 u86 86),(R Z7476 u116 116),(R Z4126 u86 86),(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4680 u48 48) u112 112),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1257,(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),Z1257,Z1257⟩,⟨Z2223,(R (R Z6099 u70 70) u122 122),Z2223,Z2223⟩,⟨(R u63 Z3266 63),(R Z6977 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4916 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1396,(R (R (R (R Z5469 u36 36) u48 48) u87 87) u112 112),Z1396,Z1396⟩,⟨(R Z2398 u112 112),Z6302,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3575,(R (R Z7127 u94 94) u122 122),Z3575,Z3575⟩⟩,⟨⟨Z591,(R (R (R Z5043 u48 48) u76 76) u112 112),Z591,Z591⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5668 u36 36) u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2744 113),Z6656,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3831,(R Z7287 u116 116),Z3831,Z3831⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5177 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1924,(R (R Z5858 u48 48) u112 112),Z1924,Z1924⟩,⟨Z3071,(R Z6815 u116 116),Z3071,Z3071⟩,⟨(R (R (R Z4238 u48 48) u84 84) u112 112),(R Z7624 u116 116),(R (R (R Z4238 u48 48) u84 84) u112 112),(R (R (R Z4238 u48 48) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4754,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1291,(R Z5332 u86 86),Z1291,Z1291⟩,⟨(R (R Z2263 u36 36) u48 48),Z6156,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3326,(R (R Z7015 u70 70) u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1412,(R (R Z5517 u48 48) u112 112),Z1412,Z1412⟩,⟨(R u113 Z2526 113),(R Z6446 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3620,Z7175,Z3620,Z3620⟩⟩,⟨⟨Z676,(R Z5071 u84 84),Z676,Z676⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R (R Z5734 u48 48) u106 106) u112 112),(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R u34 (R Z1733 u33 33) 34) u36 36)⟩,⟨(R u63 Z2815 63),(R (R Z6707 u116 116) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3875,(R Z7340 u116 116),Z3875,Z3875⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z5202 u84 84) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2015,Z5984,Z2015,Z2015⟩,⟨Z3124,(R Z6880 u122 122),Z3124,Z3124⟩,⟨(R Z4320 u87 87),(R Z7677 u122 122),(R Z4320 u87 87),(R Z4320 u87 87)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4792 u86 86) u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1307,(R (R Z5366 u86 86) u106 106),Z1307,Z1307⟩,⟨Z2329,Z6203,Z2329,Z2329⟩,⟨Z3433,Z7048,Z3433,Z3433⟩⟩,⟨⟨Z482,(R Z4976 u76 76),Z482,Z482⟩,⟨Z1490,(R Z5569 u106 106),Z1490,Z1490⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6503 u94 94),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3690,(R Z7201 u122 122),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z727 15),Z5109,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1801,(R (R (R Z5785 u36 36) u48 48) u112 112),Z1801,Z1801⟩,⟨(R u49 Z2932 49),Z6733,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z4009 u36 36),(R Z7423 u94 94),(R Z4009 u36 36),(R Z4009 u36 36)⟩⟩,⟨⟨Z979,(R (R Z5228 u84 84) u106 106),Z979,Z979⟩,⟨Z2084,(R Z6035 u70 70),Z2084,Z2084⟩,⟨(R Z3198 u54 54),(R Z6908 u70 70),(R Z3198 u54 54),(R Z3198 u54 54)⟩,⟨(R Z4432 u36 36),(R (R Z7729 u94 94) u122 122),(R Z4432 u36 36),(R Z4432 u36 36)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29021 ok29021)
