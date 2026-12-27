import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s32867 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 828760191998033970) (lf 57349)) (node (lf 129205167055019) (lf 9150512881256066826256) (lf 129205167055019) (lf 129205167055019)) (node (lf 5167947789) (lf 8855355988668131672116) (lf 5167947789) (lf 5167947789)) (node (lf 139104396091627) (lf 134155384815686) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885787659) (lf 3375481) (lf 990902974870536252) (lf 2885787659)) (node (lf 4094074901) (lf 1117002666804314136) (lf 4094074901) (lf 4094074901)) (node (lf 46734814781461) (lf 9298086864632337252424) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434528969722038816768052) (lf 945830694041911304) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840614172431630340) (lf 548928) (lf 9003002018643323879512) (lf 83418980840614172431630340)) (node (lf 67623924949035) (lf 8855337961075482624028) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439179) (lf 1004421473286946824) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 134148203790348) (lf 16980598971) (lf 16980598971))) (node (node (lf 990879889489084564) (lf 131954482479188) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1646665) (lf 14630469696) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 1098983323579875366) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 9002920916466635718676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3211601) (lf 882806686598266936) (lf 1597575)) (node (lf 11745419407) (lf 1134992876326060056) (lf 11745419407) (lf 11745419407)) (node (lf 1062970472097464516) (lf 1135007169977516086) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449960527) (lf 990910678095855704) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887797112474236461060) (lf 107212047581200) (lf 990899676335620164) (lf 9887797112474236461060)) (node (lf 30239992635415) (lf 131948912214040) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 9150512914241415659596) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147507) (lf 909801898499457032) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282159251) (lf 16912769148) (lf 12282159251) (lf 12282159251)) (node (lf 35738221977629) (lf 1134992876326518812) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241869909) (lf 122610042732556) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672121417788) (lf 6789149498030877360148) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237135) (lf 6862891436130552741904) (lf 1237135) (lf 1237135)) (node (lf 7047159881) (lf 131955086458956) (lf 7047159881) (lf 7047159881)) (node (lf 893029) (lf 122607492448306) (lf 893029) (lf 893029)) (node (lf 3178773) (lf 801731997163995174) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 909828284765225016) (lf 10000343173)) (node (lf 11289920815357227335731) (lf 98960341893144) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 647185) (lf 9298276008120105762874) (lf 647185) (lf 647185)) (node (lf 13577380161132323242088) (lf 74770817318920) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 1597464) (lf 8707836088069808390212) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 10469670940) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 1117005965339295822) (lf 5973401673) (lf 5973401673)) (node (lf 70926621122665) (lf 91263491948556) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 84628054252200188107210760) (lf 981891933365026870) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 70922862567481) (lf 112162266251316) (lf 70922862567481) (lf 70922862567481)) (node (lf 68725718556701) (lf 1004418175557320724) (lf 68725718556701) (lf 68725718556701)) (node (lf 14093889000144529899582) (lf 801722104512135188) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10805813393) (lf 810727102059282448) (lf 10805813393) (lf 10805813393)) (node (lf 50033081278475) (lf 131956025983066) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121032807) (lf 1004421476508172344) (lf 8121032807) (lf 8121032807)) (node (lf 3178789) (lf 1098969576328626214) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3211625) (lf 9002983986652628320312) (lf 1122313)) (node (lf 8929061901273685835922) (lf 1116994970222805016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020455122562727954) (lf 119852807913536) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 6789203534629336137736) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 138551552344088) (lf 9002956974950468698186) (lf 14161191059)) (node (lf 66524816023605) (lf 837755296893321244) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564376776) (lf 122605479125012) (lf 14564376776) (lf 14564376776)) (node (lf 141303956054201) (lf 101162049536012) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8043618171440365453450) (lf 1117002671837872200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681115941660810297348) (lf 136351656640566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1056861) (lf 882810541465698342) (lf 1056861) (lf 1056861)) (node (lf 2105473) (lf 972858889278554132) (lf 2105473) (lf 2105473))) (node (node (lf 1035923583015338118) (lf 7527172381168909221904) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 8855274923874838855732) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 122608700407876) (lf 16846266603) (lf 16846266603)) (node (lf 3227955) (lf 1062940778773151782) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 90119) (lf 3342661) (lf 9002839868166017318962) (lf 90119)) (node (lf 1053937981793255562) (lf 1134986279256752144) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625468997) (lf 8855364995867386429492) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057823949) (lf 1004423676739420234) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476787339) (lf 3506553) (lf 1098993765584617532) (lf 11476787339)) (node (lf 101716973740181) (lf 963882476215304216) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133264076821) (lf 1117002666804412488) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104664576181) (lf 1062924286098374664) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810733704834072708) (lf 13691543628) (lf 1099008059235991656) (lf 810733704834072708)) (node (lf 138001260109979) (lf 8043699236229295472668) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733373595) (lf 1099000913752653832) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 111057654333452) (lf 16846250171) (lf 16846250171))) (node (node (lf 270359) (lf 1080981571400237142) (lf 270359) (lf 270359)) (node (lf 40136939708425) (lf 112163608428616) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 860288695306485802) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 8707809040083765051412) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3277139) (lf 990893079265771576) (lf 1597587)) (node (lf 16174669969) (lf 12482723864) (lf 16174669969) (lf 16174669969)) (node (lf 7449731147) (lf 927841584434233398) (lf 7449731147) (lf 7449731147)) (node (lf 16175194319) (lf 1062972122102333528) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723147) (lf 878304191582781456) (lf 7969903274725300846660) (lf 5301723147)) (node (lf 101717107957927) (lf 1117010363385823256) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 1117004865827668044) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130803) (lf 972852293282758664) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 107214061338670) (lf 14429905047) (lf 14429905047)) (node (lf 11658630518499585720348) (lf 9298239962830412316700) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 51133398294605) (lf 129757338238988) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224719085) (lf 7969741118750436147220) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826959) (lf 7895909104260166680592) (lf 1826959) (lf 1826959)) (node (lf 119310502109321) (lf 117661569302606) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 1004421476105519154) (lf 16443613413) (lf 16443613413)) (node (lf 3375385) (lf 7453313359374526644262) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1098979471933358136) (lf 1105927)) (node (lf 102816619602099) (lf 98961684070424) (lf 102816619602099) (lf 102816619602099)) (node (lf 630801) (lf 1080973869248479296) (lf 630801) (lf 630801)) (node (lf 1990771) (lf 666607515668217864) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 107214866432024) (lf 9003002007648207601732) (lf 9731956873)) (node (lf 35737953558581) (lf 136349911810076) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882073) (lf 9298140911126400680014) (lf 66526426882073) (lf 66526426882073)) (node (lf 66527500640313) (lf 972868784883023884) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3959660571) (lf 918841538850160698) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 119858847760436) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 121510733389981) (lf 122605479460884) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105567) (lf 828743699994705940) (lf 2105567) (lf 2105567))) (node (node (lf 1466531) (lf 810727103401459728) (lf 1466531) (lf 1466531)) (node (lf 99740291233316286277107722) (lf 138555109113976) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807751488355205487820872) (lf 122608700391484) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309861) (lf 9002893904764476096550) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899151881) (lf 3195245) (lf 1062950674377801784) (lf 4899151881)) (node (lf 31339638579221) (lf 113254932676632) (lf 31339638579221) (lf 31339638579221)) (node (lf 981902380672499858) (lf 7600977402648716738632) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056519836713138) (lf 7231952413996934955016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 878304192388087836) (lf 9002983996548232970314) (lf 14161240211)) (node (lf 4362543129) (lf 9297996768450533867548) (lf 4362543129) (lf 4362543129)) (node (lf 16644776136) (lf 122609640030271) (lf 16644776136) (lf 16644776136)) (node (lf 1121531563521802424) (lf 111055640952844) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 33537319477261) (lf 981896882039767116) (lf 33537319477261) (lf 33537319477261)) (node (lf 1026932878649893058) (lf 112162668904506) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 843877) (lf 909832139229970470) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 882786895523250196) (lf 8658034801) (lf 8658034801))) (node (node (lf 319497) (lf 8855337954478412857360) (lf 319497) (lf 319497)) (node (lf 5167996997) (lf 927840484519837748) (lf 5167996997) (lf 5167996997)) (node (lf 16040943787) (lf 1004423676336767044) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 7453313361573549899818) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 1098976173398392882) (lf 1106053)) (node (lf 25841409253391) (lf 900805692213133336) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849541) (lf 1080962874132299828) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135039063399416036) (lf 1099000918181838922) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624500363) (lf 3391869) (lf 1098997064119550012) (lf 13624500363)) (node (lf 101167217918100) (lf 113255335444504) (lf 101167217918100) (lf 101167217918100)) (node (lf 64327672045637) (lf 9150548940839411433544) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461493) (lf 7969876220142187741192) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 810733704834072708) (lf 1597524) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998013082) (lf 7896134290838605381660) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 138003407855771) (lf 122607492284428) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558077) (lf 115455700910092) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1319063) (lf 1117024662070427760) (lf 1319063) (lf 1319063)) (node (lf 57730333745223) (lf 119860189937736) (lf 57730333745223) (lf 57730333745223)) (node (lf 8929278100447367282850) (lf 972882534281707562) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 8707836061681529323540) (lf 3293449) (lf 3293449)))) (node (node (node (lf 73733) (lf 3408215) (lf 882806686732550200) (lf 73733)) (node (lf 16107552912) (lf 13825064984) (lf 16107552912) (lf 16107552912)) (node (lf 122059683872910) (lf 8855401025763917086774) (lf 122059683872910) (lf 122059683872910)) (node (lf 16040911055) (lf 1062972122370768988) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 927848735286345744) (lf 9002920942854914785348) (lf 9731956871)) (node (lf 135802102669479) (lf 1135039055815114776) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917878962176150) (lf 8855419052257054507084) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16577880279) (lf 1098953083654569992) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143619751945) (lf 1135006070465912884) (lf 18143619751945) (lf 18143619751945)) (node (lf 532543) (lf 109962840309806) (lf 532543) (lf 532543)) (node (lf 6241820749) (lf 1004396185324437524) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131228) (lf 6789167512429386874900) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 2214830097) (lf 9664200720) (lf 2214830097) (lf 2214830097)) (node (lf 118760746287240) (lf 138552290541646) (lf 118760746287240) (lf 118760746287240)) (node (lf 1892455) (lf 1099000916571226162) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 828753597881057318) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 9002920936257845018680) (lf 4764917767)) (node (lf 133603213615283) (lf 100059853537304) (lf 133603213615283) (lf 133603213615283)) (node (lf 12396716463577138528272) (lf 981896874993221696) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 8255332435) (lf 747672308961034248) (lf 8255332435) (lf 8255332435))) (node (node (lf 3422724115) (lf 112163272884248) (lf 1098989367538040902) (lf 3422724115)) (node (lf 4362543159) (lf 6862999529118679597084) (lf 4362543159) (lf 4362543159)) (node (lf 66526426865737) (lf 1080981565829988436) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643749955258445145505848) (lf 1098969576328445964) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537361547) (lf 981891933633462330) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 102266795671606) (lf 614467) (lf 614467)) (node (lf 121510666272924) (lf 1004396186532397094) (lf 121510666272924) (lf 121510666272924)) (node (lf 2056415) (lf 8117396136133673811988) (lf 2056415) (lf 2056415))) (node (node (lf 30239724199943) (lf 819734302656217104) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314784459) (lf 963865983540953134) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742795) (lf 118760074313788) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 945847188192903206) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79174032212100) (lf 3285391) (lf 945863679390810172) (lf 79174032212100)) (node (lf 64325524299827) (lf 131948912050200) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133264076883) (lf 8855355999663247949896) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867093) (lf 7969822176946659196936) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46730922074131) (lf 963877533110681628) (lf 972892975212986450) (lf 46730922074131)) (node (lf 136901614297269) (lf 981870486714056732) (lf 136901614297269) (lf 136901614297269)) (node (lf 51133398278171) (lf 860278797419986952) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615707) (lf 134148203708428) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569869) (lf 113262784577614) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026932878448541828) (lf 131953878499386) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942187) (lf 972882534013272102) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 882786897804951572) (lf 8657969217) (lf 8657969217))) (node (node (lf 860217) (lf 8043699229632225706000) (lf 860217) (lf 860217)) (node (lf 51132458688581) (lf 7527172400960118521908) (lf 51132458688581) (lf 51132458688581)) (node (lf 9224444023324234301610) (lf 1099000917779185732) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 8707691958588081111082) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 8117513246216660074546) (lf 1597573)) (node (lf 11142328850567594819598) (lf 963856087935844376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062970472097464516) (lf 918834384642506806) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135039063399366860) (lf 122609640210514) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 134148204068924) (lf 81000833945388945089052676)) (node (lf 134152566751380) (lf 1117005965339246616) (lf 134152566751380) (lf 134152566751380)) (node (lf 102762974726248130400518164) (lf 927853679062138956) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1117027414004498612) (lf 972852292208869384) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3691192343) (lf 14631329882) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 963856087936303132) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029675162) (lf 14965850124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 120953259130892) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269911) (lf 79169132363792) (lf 1269911) (lf 1269911)) (node (lf 4899512329) (lf 113263388508236) (lf 4899512329) (lf 4899512329)) (node (lf 7047258181) (lf 1062972119015325738) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 9003074038853966594068) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 8117450199120411656248) (lf 4630618117)) (node (lf 32439284441139) (lf 16107044888) (lf 32439284441139) (lf 32439284441139)) (node (lf 647245) (lf 1080966172667019322) (lf 647245) (lf 647245)) (node (lf 1974385) (lf 1099008066416705644) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 1080971122617221136) (lf 8707809066472044118084) (lf 13892706443)) (node (lf 135801968418967) (lf 10469507100) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777753) (lf 9298276018015710412876) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 972858889278226444) (lf 16577650871) (lf 16577650871))) (node (node (lf 84626873552489231146975240) (lf 918841538581725238) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564859) (lf 100067638165556) (lf 1564859) (lf 1564859)) (node (lf 6241755165) (lf 122605479100436) (lf 6241755165) (lf 6241755165)) (node (lf 1139548161054703836) (lf 801722101559345172) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 270361) (lf 9664364560) (lf 270361) (lf 270361)) (node (lf 50033081294923) (lf 16643981396) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 909832140437930040) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 972868784883204134) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3260771) (lf 9002956965054864048184) (lf 11208302727)) (node (lf 6863008549520194945170) (lf 1080963973643681816) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 63228026216531) (lf 113255335444544) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846332147) (lf 8707610875103090622472) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 117660831105048) (lf 1098999263142838342) (lf 5570453523)) (node (lf 8120639543) (lf 810733700471226396) (lf 8120639543) (lf 8120639543)) (node (lf 8120901657) (lf 1135026961187029076) (lf 8120901657) (lf 8120901657)) (node (lf 136905775325369) (lf 882806686598234124) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698111123) (lf 131954482479168) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 113261912113206) (lf 1728707) (lf 1728707)) (node (lf 1827035) (lf 860288695038050342) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 882786895388966932) (lf 2023615) (lf 2023615))) (node (node (lf 127005338427527) (lf 918813493921579024) (lf 127005338427527) (lf 127005338427527)) (node (lf 129206509461643) (lf 9150404814656219037748) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255266891) (lf 12818645052) (lf 8255266891) (lf 8255266891)) (node (lf 3440943) (lf 8707836071577133973542) (lf 3440943) (lf 3440943)))) (node (node (node (lf 109960827576452) (lf 3277173) (lf 1098986069003108412) (lf 109960827576452)) (node (lf 4094107701) (lf 927851479636181016) (lf 4094107701) (lf 4094107701)) (node (lf 51132995625029) (lf 7896134315027861192776) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329169461) (lf 9002839845076273135624) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801155093) (lf 11678277678) (lf 9003002015344788996178) (lf 46732801155093)) (node (lf 16644513972) (lf 7527172387765978988572) (lf 16644513972) (lf 16644513972)) (node (lf 50033349713947) (lf 1004410478170505224) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255135803) (lf 107759119400972) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 1135020368882270286) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687883271) (lf 13690830912) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990885) (lf 105014501376038) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 1098959680724058132) (lf 17249018097) (lf 17249018097))) (node (node (lf 1342104577880973322) (lf 927820693713305616) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 51132458688525) (lf 7600977391653600460852) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429734148749317144652) (lf 122610311200838) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3506497) (lf 909820590197129258) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 7231952437086679138354) (lf 90117)) (node (lf 129205167022219) (lf 9298086833846011674640) (lf 129205167022219) (lf 129205167022219)) (node (lf 7315628109) (lf 9298077846437966217268) (lf 7315628109) (lf 7315628109)) (node (lf 132507057873101) (lf 1004418179181199434) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5033271307) (lf 3424633) (lf 111057654333500) (lf 5033271307)) (node (lf 7852236853) (lf 1135017065582231576) (lf 7852236853) (lf 7852236853)) (node (lf 64327135158293) (lf 963880277192114248) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676543674628493180980) (lf 972852292208787464) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371454885892) (lf 1597504) (lf 1062968266563846232) (lf 83418980840616371454885892)) (node (lf 94905178124558541550600218) (lf 7600977378459460927516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139091) (lf 1004423672310235144) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 945866977925742604) (lf 16846315739) (lf 16846315739))) (node (node (lf 120957017759898) (lf 136350381572180) (lf 120957017759898) (lf 120957017759898)) (node (lf 4899528773) (lf 16107044928) (lf 4899528773) (lf 4899528773)) (node (lf 1892547) (lf 1099000915765919782) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 7969939277134040809492) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3244369) (lf 909828284765143096) (lf 1204363)) (node (lf 16040452263) (lf 11677319192) (lf 16040452263) (lf 16040452263)) (node (lf 129757137707204) (lf 7600959378354602573878) (lf 129757137707204) (lf 129757137707204)) (node (lf 7449731119) (lf 1004423677678944344) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 878287698908119056) (lf 107759119417412) (lf 1171471)) (node (lf 65424633258023) (lf 136347495596056) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104419557713788998) (lf 963882476215369804) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147479) (lf 9002920909869565952008) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 16913031292) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 8043744272225569259548) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241869901) (lf 122610311200780) (lf 6241869901) (lf 6241869901)) (node (lf 139105067245805) (lf 747678906030800916) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564823) (lf 702640711002193936) (lf 1564823) (lf 1564823)) (node (lf 5973286921) (lf 136353133035596) (lf 5973286921) (lf 5973286921)) (node (lf 7852564549) (lf 1004413779524010034) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 828753594928267302) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 972878680487936056) (lf 13221568645)) (node (lf 11289920813158069854226) (lf 900818886352863256) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 7583948817) (lf 918844280247222336) (lf 7583948817) (lf 7583948817)) (node (lf 16175194349) (lf 990866690986311688) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187857) (lf 107214061027352) (lf 9002983993249698086980) (lf 1187857)) (node (lf 9076653869361651826838) (lf 117658213859356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 1135020364117213262) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077785) (lf 882796790993436684) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107194376) (lf 1080971125167358006) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11806208975238779568160) (lf 113261777895476) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68725718491165) (lf 972882532805312532) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105595) (lf 9002812830075578630164) (lf 2105595) (lf 2105595))) (node (node (lf 10805805200) (lf 7379508356586416799760) (lf 10805805200) (lf 10805805200)) (node (lf 58829979607051) (lf 138553095848026) (lf 58829979607051) (lf 58829979607051)) (node (lf 7047274569) (lf 105015709335608) (lf 7047274569) (lf 7047274569)) (node (lf 3195173) (lf 7453367402570055188518) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1677795335) (lf 3228009) (lf 990893080071340088) (lf 1677795335)) (node (lf 1482805) (lf 1135009369000722456) (lf 1482805) (lf 1482805)) (node (lf 133605361377491) (lf 1117024657037197376) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 801715504489578504) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 10940022812) (lf 8117540281008563880010) (lf 12013723795)) (node (lf 3825639449) (lf 7527109337371195686940) (lf 3825639449) (lf 3825639449)) (node (lf 16644776150) (lf 122607492390962) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410315284696) (lf 1062950674377408524) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1286173) (lf 927853686511222860) (lf 1286173) (lf 1286173)) (node (lf 97926681115943859833552900) (lf 138550679928886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 761889) (lf 1004410480183771174) (lf 761889) (lf 761889)) (node (lf 8658067577) (lf 81370840268820) (lf 8658067577) (lf 8658067577))) (node (node (lf 1035927981061849222) (lf 7600959357463881646096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058123378647646346) (lf 9297996781644673400884) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726091) (lf 1004413780731969604) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 1098969576328986662) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 972875381952970802) (lf 155655)) (node (lf 1053944578863022218) (lf 10469212184) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458639373) (lf 9298086853637220974644) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091597) (lf 122609103339594) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624270987) (lf 3539321) (lf 990910671452045372) (lf 13624270987)) (node (lf 134702591025331) (lf 981896874993221656) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610181) (lf 1135017065582329928) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028069) (lf 1098953083654209544) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85771907383428) (lf 13691805772) (lf 85771907383428) (lf 85771907383428)) (node (lf 855786745484361882) (lf 8855355975473992138780) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 138003542139035) (lf 122605478772748) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846119099) (lf 1062960569982205964) (lf 16846119099) (lf 16846119099))) (node (node (lf 221207) (lf 1135024766928781398) (lf 221207) (lf 221207)) (node (lf 5973286983) (lf 113263120072776) (lf 5973286983) (lf 5973286983)) (node (lf 1925283) (lf 122606955495466) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 9002956945263654748180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3293523) (lf 101162049568824) (lf 7158066364012550996100)) (node (lf 1425552) (lf 524312) (lf 1425552) (lf 1425552)) (node (lf 7449731143) (lf 8855364996966898057270) (lf 7449731143) (lf 7449731143)) (node (lf 16175194287) (lf 1098997069152944216) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 107212047908880) (lf 8117477227315245695044) (lf 5301723143)) (node (lf 101717107957911) (lf 1080983764853276696) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 1135019264605585484) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 990866691792273416) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 1080971124630487086) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11658900736126696767540) (lf 9298275991627431346204) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 68725718605909) (lf 134155384815628) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719069) (lf 8117315071340380995604) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140627507527822) (lf 8043483056850111528976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14497161412) (lf 119860592590926) (lf 14497161412) (lf 14497161412)) (node (lf 15906676933) (lf 1004423675128807474) (lf 15906676933) (lf 15906676933)) (node (lf 3408153) (lf 7748461264554416341030) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 7969903268128231079992) (lf 4764803079)) (node (lf 100617462112403) (lf 981883680853491736) (lf 100617462112403) (lf 100617462112403)) (node (lf 925769) (lf 1117002666804314176) (lf 925769) (lf 925769)) (node (lf 7852679251) (lf 8117233999950018412552) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 13086752792) (lf 1062957271447568452) (lf 10805715081)) (node (lf 3825655861) (lf 138548935098396) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 9150666037728258162766) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950943320) (lf 990883183660941324) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6107144219) (lf 927848738104918074) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 131953475846196) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139103053766813) (lf 1062972117538930708) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 7453313349478921994260) (lf 2105535) (lf 2105535))) (node (node (lf 160535408967684) (lf 7896017190651223769104) (lf 160535408967684) (lf 160535408967684)) (node (lf 120410416455883) (lf 9297969756748374245422) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 14965850172) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 91266445000742) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760533807327459983364) (lf 3244397) (lf 1098979471933636664) (lf 79791760533807327459983364)) (node (lf 64325255864371) (lf 5637668888) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089988771729391762) (lf 918844280784126024) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 828737102924939272) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 918841536836894748) (lf 8707854105766852788298) (lf 14161436819)) (node (lf 8120705081) (lf 918820090991345692) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 14966128703) (lf 1794139) (lf 1794139)) (node (lf 1153058410315055288) (lf 115454224334860) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 33537050976269) (lf 1080976068271767619) (lf 33537050976269) (lf 33537050976269)) (node (lf 918844288368394372) (lf 113262180548666) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 876645) (lf 1004413778718703654) (lf 876645) (lf 876645)) (node (lf 1056889) (lf 7748515297854340235284) (lf 1056889) (lf 1056889))) (node (node (lf 860199) (lf 9298059812248247402512) (lf 860199) (lf 860199)) (node (lf 6241755211) (lf 98961684168756) (lf 6241755211) (lf 6241755211)) (node (lf 16846250187) (lf 107764958167108) (lf 16846250187) (lf 16846250187)) (node (lf 3506487) (lf 7969822195638356869162) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 8117450195821876772914) (lf 1138821)) (node (lf 61026049810471) (lf 918820090991050776) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 1135006070466052148) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152652) (lf 972892981051457618) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 909820593553129611) (lf 3416479) (lf 120953259130940) (lf 909820593553129611)) (node (lf 134152768102578) (lf 963883575726948376) (lf 134152768102578) (lf 134152768102578)) (node (lf 51132995510293) (lf 9298122893429356281928) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863588) (lf 8117450172732132589576) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 98966516703364) (lf 14362632278) (lf 98966516703364) (lf 98966516703364)) (node (lf 9224227823600260169882) (lf 8043708243428550230044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407790235) (lf 122607894986764) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 990910671452045324) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319055) (lf 1135039060579942512) (lf 1319055) (lf 1319055)) (node (lf 57729259986953) (lf 131954818023496) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 1004421475568648234) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 9002983966861419020308) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 7453367412465659838520) (lf 4630585349)) (node (lf 16107552912) (lf 688152) (lf 16107552912) (lf 16107552912)) (node (lf 1071978770998050958) (lf 9150666024534118629430) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911023) (lf 1099000919389798492) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 107212048072720) (lf 7969939303522319876164) (lf 11745239183)) (node (lf 135802102669463) (lf 98966515908636) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 9298140910026889052236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 828743699054886924) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 878304194132918326) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 11677630510) (lf 516155) (lf 516155)) (node (lf 8389369941) (lf 1004400583371014164) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606975724) (lf 765693304540315668) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 4362346525) (lf 109960827043856) (lf 4362346525) (lf 4362346525)) (node (lf 14497161352) (lf 14362001492) (lf 14497161352) (lf 14497161352)) (node (lf 7047274567) (lf 122607895019576) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 8707691956389057855526) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 7969939296925250109496) (lf 4765048839)) (node (lf 102816619585683) (lf 900819985864507416) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728595) (lf 1080976068271767616) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 7969741112153366380552) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570207763) (lf 113262784528408) (lf 1098993765584617542) (lf 5570207763)) (node (lf 35737953558553) (lf 810733699129049116) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426865689) (lf 1117010363385823316) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955257345633878072) (lf 93465468026892) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550643867) (lf 1080971125435793466) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 12214337590) (lf 680003) (lf 680003)) (node (lf 138553297944732) (lf 860285396503117862) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056383) (lf 828743702276407316) (lf 2056383) (lf 2056383))) (node (node (lf 56628540203047) (lf 837748699823554576) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410282221707) (lf 6863008549512073887796) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742763) (lf 122610042732604) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 9002956955159259398182) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900799099506311300) (lf 3482023) (lf 972885277557686332) (lf 900799099506311300)) (node (lf 3557187605) (lf 136347495432216) (lf 3557187605) (lf 3557187605)) (node (lf 48933972369477) (lf 9150503904843137646664) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867061) (lf 8117396129536604045320) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004497941) (lf 981891931620196380) (lf 8707836095766389784658) (lf 29139004497941)) (node (lf 12416630964) (lf 1080949679992602652) (lf 12416630964) (lf 12416630964)) (node (lf 67626206978123) (lf 1004393985495842824) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 909834881834975244) (lf 8389615675) (lf 8389615675))) (node (node (lf 85835946946058649289785356) (lf 963883583041880142) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 47834058006599) (lf 136351925076026) (lf 47834058006599) (lf 47834058006599)) (node (lf 13060808272824844976194) (lf 1004421475300212774) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1056833) (lf 8707745989688981749780) (lf 1056833) (lf 1056833))) (node (node (lf 860169) (lf 8855355968876922372112) (lf 860169) (lf 860169)) (node (lf 59928551710789) (lf 7600959377255090946100) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 122609103093830) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 93465468174378) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 8117540267814424346674) (lf 1138823)) (node (lf 11745452199) (lf 981870486713761816) (lf 11745452199) (lf 11745452199)) (node (lf 120960038027460) (lf 927841584031465526) (lf 120960038027460) (lf 120960038027460)) (node (lf 1957999) (lf 1062972121699680338) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 3408255) (lf 1099008059235991612) (lf 9887797105876965343236)) (node (lf 134152768102548) (lf 1135020364117164056) (lf 134152768102548) (lf 134152768102548)) (node (lf 1761367) (lf 7896134317226884448332) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 74773770584072) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5838675991) (lf 16107462768) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 981870486714220572) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029609626) (lf 122609103093772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 1062970465587003404) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269903) (lf 918813493921251344) (lf 1269903) (lf 1269903)) (node (lf 57730333745221) (lf 13690896460) (lf 57730333745221) (lf 57730333745221)) (node (lf 860261) (lf 1099000916034355242) (lf 860261) (lf 860261)) (node (lf 3260685) (lf 6789167522324991524902) (lf 3260685) (lf 3260685)))) (node (node (node (lf 172037) (lf 3359067) (lf 882806689014251576) (lf 172037)) (node (lf 32439150206995) (lf 16643981336) (lf 32439150206995) (lf 32439150206995)) (node (lf 647241) (lf 1116994970222854202) (lf 647241) (lf 647241)) (node (lf 7584194665) (lf 666607512983797768) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745222791) (lf 1135014318145765392) (lf 9002956971651933814852) (lf 11745222791)) (node (lf 135801968320663) (lf 109961632350236) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 963883575726997582) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 81370839941132) (lf 2039929) (lf 2039929))) (node (node (lf 84628054144109948558278664) (lf 927848737836482614) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564855) (lf 102266661453876) (lf 1564855) (lf 1564855)) (node (lf 8389369885) (lf 1004410478975811604) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609204256988) (lf 7231925398996240449556) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 4362346513) (lf 131951059927056) (lf 4362346513) (lf 4362346513)) (node (lf 58829174317131) (lf 16912449620) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577781927) (lf 1004413779926663224) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 990883183661121574) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 8117540271112959230008) (lf 11208351879)) (node (lf 8929061901273753084066) (lf 1116992771199516696) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 50033618214931) (lf 1080977167783411776) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662547) (lf 6789167505832317108232) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 119859854393368) (lf 129749620686918) (lf 10134659219)) (node (lf 66524279136281) (lf 8043591149838238384156) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048106303450790821912) (lf 1117024657037197396) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141303956283609) (lf 909828284765110284) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550627467) (lf 136352529055808) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 12214501430) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 1004403883113906214) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 81368558567444) (lf 1958111) (lf 1958111))) (node (node (lf 127005875298439) (lf 927820693310537744) (lf 127005875298439) (lf 127005875298439)) (node (lf 129207314768011) (lf 9297978767246163886132) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255266859) (lf 14966128700) (lf 8255266859) (lf 8255266859)) (node (lf 3457327) (lf 9002983976757023670310) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1138699) (lf 3309941) (lf 118753161953340) (lf 1138699)) (node (lf 3825639445) (lf 109956800512024) (lf 3825639445) (lf 3825639445)) (node (lf 64327672045651) (lf 8043708267617806041160) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 882780298319200264) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46732801187861) (lf 12215148598) (lf 1098993765584797778) (lf 46732801187861)) (node (lf 1531963) (lf 7600959364060951412764) (lf 1531963) (lf 1531963)) (node (lf 12765561280206010400794) (lf 122604673875976) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16980599027) (lf 1062957271447273484) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506840682645) (lf 117658683621460) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768226848834) (lf 13825065024) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876163) (lf 122606687420454) (lf 1876163) (lf 1876163)) (node (lf 141304157634800) (lf 7748542319452104507412) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1342130966160039946) (lf 7896134284241535614992) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 59928551710733) (lf 918833285667848244) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314408012) (lf 14966128710) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3522881) (lf 8117513241818613563434) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 7969822200036403380274) (lf 155653)) (node (lf 837765199679471754) (lf 963849490866536464) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241755149) (lf 927840484922605620) (lf 6241755149) (lf 6241755149)) (node (lf 139104127639757) (lf 972888583004946506) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2885804043) (lf 3449251) (lf 972892974139195452) (lf 2885804043)) (node (lf 64325524299797) (lf 927853678659469336) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133264076869) (lf 981894675970031688) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028083) (lf 990866690986704904) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99516339626131) (lf 13423108168) (lf 1098997064119681112) (lf 99516339626131)) (node (lf 102816351084699) (lf 918820091528314908) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439131) (lf 122604674154504) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 972888576092618764) (lf 16846315707) (lf 16846315707))) (node (node (lf 120956816408724) (lf 136352529055828) (lf 120956816408724) (lf 120956816408724)) (node (lf 48933166964805) (lf 16643981376) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892515) (lf 1004400584847409194) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 8117513229723985657876) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3162451) (lf 945857082320977976) (lf 1335435)) (node (lf 96218744414351) (lf 12080021528) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 8855337975369133785142) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 122610042863704) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 10939924496) (lf 1098986069003124804) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 138546787287064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713788950) (lf 981896874993287244) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147447) (lf 8117513223126915891208) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 900827139535339566) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 8855419025868775440412) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369947) (lf 12818645004) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 7231871355800711905300) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826967) (lf 7379400270195359711248) (lf 1826967) (lf 1826967)) (node (lf 7047028745) (lf 138552156323916) (lf 7047028745) (lf 7047028745)) (node (lf 958565) (lf 1004418177570586674) (lf 958565) (lf 958565)) (node (lf 3293461) (lf 7231952430489609371686) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3244381) (lf 990893079265853496) (lf 13221666949)) (node (lf 11289920815357093109778) (lf 918833285130780696) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 630857) (lf 927851479636181056) (lf 630857) (lf 630857)) (node (lf 17248952557) (lf 74773770108936) (lf 17248952557) (lf 17248952557))) (node (node (lf 1140957193) (lf 107214463729688) (lf 990899677141106756) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 119857237147676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401625) (lf 8855401038958056620110) (lf 5973401625) (lf 5973401625)) (node (lf 66528306077753) (lf 91264163037196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 1116999922186387510) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601592) (lf 12080283700) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 105181121517887267174711324) (lf 1004421474092253204) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2105591) (lf 828743699323617300) (lf 2105591) (lf 2105591))) (node (node (lf 1368227) (lf 7527082309176361648144) (lf 1368227) (lf 1368227)) (node (lf 99739700883462732043010058) (lf 136355548954736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121098345) (lf 122607895380024) (lf 8121098345) (lf 8121098345)) (node (lf 3227941) (lf 7748515307749944885286) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1677860873) (lf 3342697) (lf 8707854095871248138296) (lf 1677860873)) (node (lf 33538930286643) (lf 109955995140120) (lf 33538930286643) (lf 33538930286643)) (node (lf 120410953375891) (lf 1135039055815114816) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 9002812823478508863496) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 13087506460) (lf 972888577166475338) (lf 14161207443)) (node (lf 8120639541) (lf 8855274910680699322396) (lf 8120639541) (lf 8120639541)) (node (lf 136354006221000) (lf 122608700391487) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410315284664) (lf 107756703416332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537051025429) (lf 112163272949836) (lf 33537051025429) (lf 33537051025429)) (node (lf 125907840344261) (lf 12482773050) (lf 125907840344261) (lf 125907840344261)) (node (lf 729121) (lf 105014501097510) (lf 729121) (lf 729121)) (node (lf 1056893) (lf 1062930883168141332) (lf 1056893) (lf 1056893))) (node (node (lf 8486322024707295297670) (lf 900799095949033488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 900818886352961588) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 1004418178778546244) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 828755793951522858) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 990889780730888242) (lf 155659)) (node (lf 8633913991695749628042) (lf 837755296490422296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551661581) (lf 963869282075836468) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 1062972121162809418) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476885643) (lf 3187075) (lf 118754235842620) (lf 11476885643)) (node (lf 134702322573461) (lf 1080976068271767576) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972254741) (lf 8043744296414825070664) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028021) (lf 882780298453483528) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 98966516703378) (lf 13825761358) (lf 98966516703378) (lf 98966516703378)) (node (lf 1126004372998078634) (lf 9298077833243826683932) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 138003407855819) (lf 105014500835340) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 1098989367538040844) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10551816850932691550222) (lf 1080983770423492698) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 7047028807) (lf 13422461000) (lf 7047028807) (lf 7047028807)) (node (lf 1990851) (lf 1004410480452206634) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 8117540251321749930004) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3391829) (lf 1062950674377441336) (lf 872488965)) (node (lf 1966254) (lf 13422362648) (lf 1966254) (lf 1966254)) (node (lf 5302181903) (lf 9150512902146787754038) (lf 5302181903) (lf 5302181903)) (node (lf 16040943823) (lf 1099000919121363032) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 900827137522073616) (lf 909834883848290372) (lf 5301985295)) (node (lf 135802102669491) (lf 1135026961187029016) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415255) (lf 8855401037858544992332) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130775) (lf 9003001974662858768392) (lf 16712130775) (lf 16712130775))) (node (node (lf 13745439023113) (lf 1135014320159031342) (lf 13745439023113) (lf 13745439023113)) (node (lf 11658900734477227950108) (lf 102266258800686) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 51133398294557) (lf 860278798225293332) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653533) (lf 747678908983590932) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1318945) (lf 9297861653864642740240) (lf 1318945) (lf 1318945)) (node (lf 118760746287240) (lf 131955220676686) (lf 118760746287240) (lf 118760746287240)) (node (lf 16443547845) (lf 122607492726834) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 7969822193439333613606) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 909828286778523704) (lf 2617368583)) (node (lf 133602945179827) (lf 1080962874132037656) (lf 133602945179827) (lf 133602945179827)) (node (lf 598033) (lf 927853678659469376) (lf 598033) (lf 598033)) (node (lf 7852679219) (lf 9002677715489687502856) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170760) (lf 109964249595928) (lf 1098986069003403332) (lf 87970662170760)) (node (lf 31339772813337) (lf 6641611578635998052380) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901717) (lf 9298239990318203011150) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950812216) (lf 91266444738572) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107389979) (lf 107214866645050) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 136351522422836) (lf 565315) (lf 565315)) (node (lf 139103053652125) (lf 1099000914557960212) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056439) (lf 7748461254658811691028) (lf 2056439) (lf 2056439))) (node (node (lf 1368103) (lf 8855247882485865283600) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 819750795330633774) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449976939) (lf 122609103093820) (lf 7449976939) (lf 7449976939)) (node (lf 3457321) (lf 909818391173873702) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110510650499207) (lf 3309933) (lf 107756837699644) (lf 110510650499207)) (node (lf 4094074931) (lf 117653516058648) (lf 4094074931) (lf 4094074931)) (node (lf 1089990970752647314) (lf 7896125307828606435400) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306159701) (lf 7453313342881852227592) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7748434236364146507923) (lf 927848736091652124) (lf 9003002010946742485066) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 927827290380304412) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398278219) (lf 122604673400840) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410180837560) (lf 118753161871372) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 51129237020685) (lf 1080976073842098252) (lf 51129237020685) (lf 51129237020685)) (node (lf 8412634141899923931268) (lf 12482936890) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876647) (lf 945860936248999974) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 7969876226739257507860) (lf 8658034753) (lf 8658034753))) (node (node (lf 7046750217) (lf 7600977371862391160848) (lf 7046750217) (lf 7046750217)) (node (lf 7315497035) (lf 1080962874132135988) (lf 7315497035) (lf 7315497035)) (node (lf 16846250155) (lf 122608700686404) (lf 16846250155) (lf 16846250155)) (node (lf 3522875) (lf 8117396148228301717546) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 9002893911361545863218) (lf 1204357)) (node (lf 11142112669538808283150) (lf 927827290380009496) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306960629963) (lf 8855401024664405458996) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399416012) (lf 1004421478253002834) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 42333143965709) (lf 3506557) (lf 1098999263142838332) (lf 42333143965709)) (node (lf 1098979476296319124) (lf 981897974504865816) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327672045589) (lf 8855419050058031251528) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040563618513076) (lf 882780300735184904) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (node (lf 35738222026805) (lf 8855364982673246896156) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029675210) (lf 14965768204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 118754235842572) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564833) (lf 9663873040) (lf 1564833) (lf 1564833)) (node (lf 5973286981) (lf 136352864600136) (lf 5973286981) (lf 5973286981)) (node (lf 7315726437) (lf 1004423674591936554) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 9003001981259928535060) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 7748515317645549535288) (lf 1409392645)) (node (lf 1966224) (lf 14362001432) (lf 1966224) (lf 1966224)) (node (lf 130856783569038) (lf 918836583665762362) (lf 130856783569038) (lf 130856783569038)) (node (lf 16040714415) (lf 129757338239080) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 963877532305375248) (lf 8117513256112264724548) (lf 13892722831)) (node (lf 100617327796375) (lf 100066027552796) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568621101206) (lf 9150666036628746534988) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16577781975) (lf 81367887151116) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945329673) (lf 107214598045750) (lf 48929945329673) (lf 48929945329673)) (node (lf 516151) (lf 136351119769646) (lf 516151) (lf 516151)) (node (lf 6241820701) (lf 860288693830090772) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606975708) (lf 9002776801278559600660) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270365) (lf 112159850332176) (lf 270365) (lf 270365)) (node (lf 118760746287240) (lf 14630469716) (lf 118760746287240) (lf 118760746287240)) (node (lf 7047274535) (lf 1004410481391730744) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 9002839861568947552294) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 8117513249515194957880) (lf 9597689991)) (node (lf 133603213631667) (lf 918834384642424856) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033618231379) (lf 1117004865827602496) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 8117315064743311228936) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422773267) (lf 13086916632) (lf 990910671452045382) (lf 3422773267)) (node (lf 66524816023607) (lf 7379508363183486566428) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901705) (lf 1135024762163740756) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554777) (lf 97863514603532) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14698127515) (lf 1135014320964337722) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 109963377180726) (lf 1614019) (lf 1614019)) (node (lf 1135028616763637916) (lf 1004400584578973734) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2023663) (lf 8707691946493453205524) (lf 2023663) (lf 2023663))) (node (node (lf 100617059360903) (lf 9297996761853464100880) (lf 100617059360903) (lf 100617059360903)) (node (lf 129206375243915) (lf 819754092523339828) (lf 129206375243915) (lf 129206375243915)) (node (lf 7449960523) (lf 122610311200828) (lf 7449960523) (lf 7449960523)) (node (lf 3359023) (lf 8117540261217354580006) (lf 3359023) (lf 3359023)))) (node (node (node (lf 109960357789828) (lf 3539313) (lf 990899676335603772) (lf 109960357789828)) (node (lf 7852171315) (lf 138546787123224) (lf 7852171315) (lf 7852171315)) (node (lf 64327403610195) (lf 9298077857433082495048) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306045013) (lf 828737105206640648) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 46731190542357) (lf 1080971123422527516) (lf 9002984000946279481426) (lf 46731190542357)) (node (lf 136351858475188) (lf 1116978477548437532) (lf 136351858475188) (lf 136351858475188)) (node (lf 51133398212635) (lf 1004403881100640264) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255332443) (lf 972885277557686284) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663781805736280084) (lf 981897981551394894) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56630687948871) (lf 138550948364346) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 990896932522786854) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 9002893894868871446548) (lf 17249050873) (lf 17249050873))) (node (node (lf 1333122668064718856) (lf 9150503874056812068880) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 42336231399437) (lf 900818887158333492) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 122609640030278) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408193) (lf 8117450191423830261802) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 9002983983354093436978) (lf 1204359)) (node (lf 11745452175) (lf 1080949679992307736) (lf 11745452175) (lf 11745452175)) (node (lf 129756131049668) (lf 1080963973643763766) (lf 129756131049668) (lf 129756131049668)) (node (lf 7584211023) (lf 1098993770618060882) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797112474236461066) (lf 3506559) (lf 945863679390826564) (lf 9887797112474236461066)) (node (lf 1499191) (lf 117653516222488) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 8043708269816829296716) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982748852) (lf 1062924286098456584) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5838659603) (lf 16107724912) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860085) (lf 1080949679992766492) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956382669815962) (lf 122609640030220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 129749620686860) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1564827) (lf 79170474541072) (lf 1564827) (lf 1564827)) (node (lf 48933166948361) (lf 117661435084876) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 122607492366386) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 765703200144965670) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 8707746009480191049784) (lf 4630683653)) (node (lf 63225878454323) (lf 16912449560) (lf 63225878454323) (lf 63225878454323)) (node (lf 5302198289) (lf 9298077849736501100602) (lf 5302198289) (lf 5302198289)) (node (lf 8657969261) (lf 747672307484426248) (lf 8657969261) (lf 8657969261))) (node (node (lf 13892706439) (lf 107212852920344) (lf 8117540277710028996676) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 112160655638556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 981897974504915022) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440393833) (lf 1098959680723648524) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84628054252200188107210772) (lf 107214598209590) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564847) (lf 12080119860) (lf 1564847) (lf 1564847)) (node (lf 68725718556749) (lf 122605479182356) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056887) (lf 801722102230433812) (lf 1056887) (lf 1056887))) (node (node (lf 270353) (lf 136349106503696) (lf 270353) (lf 270353)) (node (lf 58829979623499) (lf 131955757547606) (lf 58829979623499) (lf 58829979623499)) (node (lf 135255904018598) (lf 1004418177973239864) (lf 135255904018598) (lf 135255904018598)) (node (lf 3490079) (lf 91266444918822) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 972878681561825336) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 1135007169977434136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438020456222141603906) (lf 1117005965339246656) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 765686707470549000) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 131954482479128) (lf 7969939306820854759498) (lf 10403094675)) (node (lf 4362543157) (lf 8855247889082935050268) (lf 4362543157) (lf 4362543157)) (node (lf 136903762043081) (lf 1135043453861691476) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956283577) (lf 972878680487821324) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111115) (lf 927851487487967304) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115943860034904130) (lf 117659958689846) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1827023) (lf 105014501015590) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 909808493555843092) (lf 1958079) (lf 1958079))) (node (node (lf 819750800901554310) (lf 79170474868752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456770) (lf 7527109350565335220276) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7181262891) (lf 129757338239036) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 990883184466690086) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006739467) (lf 3342709) (lf 6979895356) (lf 1006739467)) (node (lf 7852204085) (lf 963880277192015896) (lf 7852204085) (lf 7852204085)) (node (lf 51132995624981) (lf 8855365006862502707272) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389300) (lf 74771488800776) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83417800140907063963435012) (lf 12483584058) (lf 990910672257384536) (lf 83417800140907063963435012)) (node (lf 33539064487979) (lf 900805693018800156) (lf 33539064487979) (lf 33539064487979)) (node (lf 12765696388745191374874) (lf 1004413776705437704) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16980599019) (lf 118753161953292) (lf 16980599019) (lf 16980599019))) (node (node (lf 87971467575444) (lf 117660831105108) (lf 87971467575444) (lf 87971467575444)) (node (lf 98531217785703672605851654) (lf 688192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 1062954526560845862) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 7969903248337021779988) (lf 3162371) (lf 3162371))) (node (node (lf 1342130966965346314) (lf 8043708236831480463376) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 6241755205) (lf 7896125296833490157620) (lf 6241755205) (lf 6241755205)) (node (lf 13429788191944845590604) (lf 129757338239046) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3547567) (lf 8117540263416377835562) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 828760194950823986) (lf 548869)) (node (lf 1053944579064422562) (lf 981863889644453904) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7315496973) (lf 8043708256622689763380) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091621) (lf 1004421477716131914) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033517067) (lf 3473785) (lf 115455700910140) (lf 5033517067)) (node (lf 7852171285) (lf 112155823800344) (lf 7852171285) (lf 7852171285)) (node (lf 64327672078421) (lf 1080973869248577608) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641320629) (lf 74773770502152) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99516339626117) (lf 13423370312) (lf 1098999263142936668) (lf 99516339626117)) (node (lf 138001260109995) (lf 7896125283639350624284) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139083) (lf 1062972116733624328) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 990902974870536204) (lf 16846250203) (lf 16846250203))) (node (node (lf 120957017759892) (lf 138551552344148) (lf 120957017759892) (lf 120957017759892)) (node (lf 57729259987013) (lf 16912449600) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 828755794152849450) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 945837292588253204) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3227987) (lf 972878680487854136) (lf 1597579)) (node (lf 8781505959233624260750) (lf 12214255640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302214727) (lf 918834385179476022) (lf 5302214727) (lf 5302214727)) (node (lf 16175194343) (lf 1062968272133914712) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 13087408144) (lf 7748542345840383574084) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 1080981565829988376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419557713690646) (lf 1080976068271833164) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986667575) (lf 9002956938666584981512) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 927848737299611694) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810909) (lf 9298140883638609985564) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241869853) (lf 14966128652) (lf 6241869853) (lf 6241869853)) (node (lf 139105067180253) (lf 7748380189865518874644) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1564815) (lf 702640712344371216) (lf 1564815) (lf 1564815)) (node (lf 57730333745161) (lf 13825114190) (lf 57730333745161) (lf 57730333745161)) (node (lf 827461) (lf 972882534818578482) (lf 827461) (lf 827461)) (node (lf 3326229) (lf 828753595599355942) (lf 3326229) (lf 3326229)))) (node (node (node (lf 107762072748165) (lf 3318163) (lf 101162049650744) (lf 107762072748165)) (node (lf 11289920815357227327506) (lf 927840484519739416) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 925773) (lf 109956800512064) (lf 925773) (lf 925773)) (node (lf 140753663541484) (lf 6789068426640514777096) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 2214731789) (lf 107214597963800) (lf 8707854102468317904964) (lf 2214731789)) (node (lf 1515577) (lf 131951865233436) (lf 1515577) (lf 1515577)) (node (lf 48934106505241) (lf 8855419053356566134862) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926621024345) (lf 909818389160312844) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1946378251) (lf 1135014320695902262) (lf 1946378251) (lf 1946378251)) (node (lf 96718788228421268288241696) (lf 117659824472116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103053766861) (lf 1004423673115541524) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105583) (lf 7231952420594004721684) (lf 2105583) (lf 2105583))) (node (node (lf 1400995) (lf 7600869285471334072336) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 138554572243056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032777) (lf 1062972119954849848) (lf 8121032777) (lf 8121032777)) (node (lf 3260709) (lf 882796793409601574) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4899086345) (lf 3178861) (lf 9003002001051137835064) (lf 4899086345)) (node (lf 3825639475) (lf 112155286831128) (lf 3825639475) (lf 3825639475)) (node (lf 1089990970954113218) (lf 1135043453861691456) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 828737102253850632) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 878301993364799516) (lf 8707836091368343273546) (lf 12013756563)) (node (lf 66524279119897) (lf 9150422815860589019164) (lf 66524279119897) (lf 66524279119897)) (node (lf 136354006221000) (lf 122609103093823) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445854497302812229816) (lf 4698112012) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51131384569883) (lf 963882483530252364) (lf 51131384569883) (lf 51131384569883)) (node (lf 112713432342661) (lf 109963645616186) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585337443753328672) (lf 122606687141926) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 8658067521) (lf 1098959680723976212) (lf 8658067521) (lf 8658067521))) (node (node (lf 466983) (lf 8043681215233716191248) (lf 466983) (lf 466983)) (node (lf 1679437) (lf 918833285130879028) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1004421477313478724) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 7231952432688632627242) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 9518817189505810874372) (lf 3227975) (lf 97863514685490) (lf 9518817189505810874372)) (node (lf 1433647) (lf 85766202163224) (lf 1433647) (lf 1433647)) (node (lf 59929625468941) (lf 981883680853753908) (lf 59929625468941) (lf 59929625468941)) (node (lf 9298240007368016167116) (lf 1098989367538040895) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624369291) (lf 3219847) (lf 1062968266563715132) (lf 13624369291)) (node (lf 134702591025301) (lf 1117004865827602456) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 8855401035659521736776) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641205941) (lf 7748515291257270468616) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 98966046916740) (lf 13826023502) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126004372998078618) (lf 927827290783072284) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 120410684874907) (lf 122606686879756) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 972892974139195404) (lf 2072701) (lf 2072701))) (node (node (lf 1319067) (lf 1135026965952036954) (lf 1319067) (lf 1319067)) (node (lf 4899528713) (lf 117661166649416) (lf 4899528713) (lf 4899528713)) (node (lf 1990819) (lf 122606955577386) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 972858890352525332) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1098979471933276216) (lf 1409359877)) (node (lf 16107552912) (lf 13690830872) (lf 16107552912) (lf 16107552912)) (node (lf 130856783569098) (lf 981884780365381686) (lf 130856783569098) (lf 130856783569098)) (node (lf 16040943791) (lf 122610311299164) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 918841536031588368) (lf 8707773037675025088580) (lf 9731956875)) (node (lf 101717107859607) (lf 1117024657037197336) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568621101266) (lf 9150548943038434689100) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16712130743) (lf 1062924286098735112) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346069) (lf 963877534721294388) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 11677466670) (lf 1564735) (lf 1564735)) (node (lf 68725718605853) (lf 1004393986301149204) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 9002758786880050085908) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2214830105) (lf 98965710602256) (lf 2214830105) (lf 2214830105)) (node (lf 13490487432) (lf 136353267253326) (lf 13490487432) (lf 13490487432)) (node (lf 134156258156740) (lf 1062972119552196658) (lf 134156258156740) (lf 134156258156740)) (node (lf 3490073) (lf 8117396146029278461990) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764852231) (lf 3490145) (lf 8707773031077955321912) (lf 4764852231)) (node (lf 102816485367955) (lf 1116991671687872536) (lf 102816485367955) (lf 102816485367955)) (node (lf 925713) (lf 112155823800384) (lf 925713) (lf 925713)) (node (lf 7986896979) (lf 6789149491433807593480) (lf 7986896979) (lf 7986896979))) (node (node (lf 1204243) (lf 112161125400600) (lf 945866977925742662) (lf 1204243)) (node (lf 66524279136309) (lf 6715425576528734748700) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973385241) (lf 981902372551442516) (lf 5973385241) (lf 5973385241)) (node (lf 113643491687329514818043960) (lf 1062940778772611084) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537361555) (lf 963877535123947578) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 138550545711156) (lf 581699) (lf 581699)) (node (lf 138553297944780) (lf 860280998456541222) (lf 138553297944780) (lf 138553297944780)) (node (lf 2056431) (lf 7969822183543728963604) (lf 2056431) (lf 2056431))) (node (node (lf 3691372583) (lf 9297969740255699828752) (lf 3691372583) (lf 3691372583)) (node (lf 113813212455051) (lf 9297996778346138517550) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255283307) (lf 122609640030268) (lf 8255283307) (lf 8255283307)) (node (lf 3162411) (lf 7969939287029645459494) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110510650499205) (lf 3342701) (lf 909834881834975292) (lf 110510650499205)) (node (lf 33538661834773) (lf 119852807749656) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206034056095482002) (lf 8043699260418551283784) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159669) (lf 7748461248061741924360) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1220629) (lf 107212853379100) (lf 8117540285406610391122) (lf 1220629)) (node (lf 8120639513) (lf 85767544635420) (lf 8120639513) (lf 8120639513)) (node (lf 67626206978131) (lf 1004384089891045384) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056315) (lf 6979813388) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 1135019269370642508) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026930679425286276) (lf 119859250413626) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942183) (lf 1004418176765280294) (lf 942183) (lf 942183)) (node (lf 1056881) (lf 8117450179329202356244) (lf 1056881) (lf 1056881))) (node (node (lf 466953) (lf 918813494458548240) (lf 466953) (lf 466953)) (node (lf 5167996941) (lf 1116991671687970868) (lf 5167996941) (lf 5167996941)) (node (lf 15772246187) (lf 1062972120760156228) (lf 15772246187) (lf 15772246187)) (node (lf 3277117) (lf 828755796904312874) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1098976173398474802) (lf 1335429)) (node (lf 11142328850567594852366) (lf 85767544340504) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629957) (lf 900819985864589366) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 1004423677276291154) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9887580933094851559428) (lf 3359103) (lf 129749620686908) (lf 9887580933094851559428)) (node (lf 1098979476296319124) (lf 1080977167783411736) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327135043605) (lf 9150666034429723279432) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863540) (lf 9002893888271801679880) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1677910035) (lf 14631067738) (lf 1677910035) (lf 1677910035)) (node (lf 35738222026781) (lf 9298086840443081441308) (lf 35738222026781) (lf 35738222026781)) (node (lf 8191345281055680184474) (lf 122608700391436) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 1062968266563715084) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826977) (lf 810727101253746704) (lf 1826977) (lf 1826977)) (node (lf 7047028805) (lf 138551887888456) (lf 7047028805) (lf 7047028805)) (node (lf 7852597349) (lf 122606955855914) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 1098959680724336660) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106501) (lf 3539287) (lf 7969876246530466807864) (lf 106501)) (node (lf 1466419) (lf 14630469656) (lf 1466419) (lf 1466419)) (node (lf 1071978770998050958) (lf 927843783054721082) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8855513644349823500462) (lf 134155384815720) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 981891930814890000) (lf 945863680867319876) (lf 11745222795)) (node (lf 135801968418983) (lf 102265050841116) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 9298239989218691383372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 882786895388639244) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092846101) (lf 900827140072210486) (lf 48932092846101) (lf 48932092846101)) (node (lf 516143) (lf 138550143057966) (lf 516143) (lf 516143)) (node (lf 8389369933) (lf 1004403881905946644) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609606910172) (lf 6789203541226405904404) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 4362346521) (lf 113259361976336) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 16107044948) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 122607895101496) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 882796790993616934) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 945857083797553208) (lf 10134560903)) (node (lf 133603213598867) (lf 927841584031383576) (lf 133603213598867) (lf 133603213598867)) (node (lf 63227757764691) (lf 1135019264605519936) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577896691) (lf 747672311913824264) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570256915) (lf 117658683621400) (lf 118754235842630) (lf 5570256915)) (node (lf 3825655833) (lf 7527082315773431414812) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 1117012562409111636) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554745) (lf 101159096745996) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627475) (lf 113262784528448) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 112162400469046) (lf 1663171) (lf 1663171)) (node (lf 138553297830044) (lf 828753595129593894) (lf 138553297830044) (lf 138553297830044)) (node (lf 2023647) (lf 9002839851673342902292) (lf 2023647) (lf 2023647))) (node (node (lf 127005875364007) (lf 900799095143661584) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416439435) (lf 7379517383576880857140) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960491) (lf 6979838012) (lf 7449960491) (lf 7449960491)) (node (lf 3408175) (lf 972868785957175334) (lf 3408175) (lf 3408175)))) (node (node (node (lf 109960827576454) (lf 3178869) (lf 107759119401020) (lf 109960827576454)) (node (lf 64324987412501) (lf 918844280247222296) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972369429) (lf 927851480038883400) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528305913909) (lf 8707691939896383438856) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46730922074117) (lf 1135014318951071772) (lf 990907373722501202) (lf 46730922074117)) (node (lf 16644513974) (lf 1134992876326354972) (lf 16644513974) (lf 16644513974)) (node (lf 67626072694859) (lf 122604673794056) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255266907) (lf 990899676335603724) (lf 8255266907) (lf 8255266907))) (node (node (lf 85837127663781805736280076) (lf 1080977173353726030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 13422362688) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925349) (lf 1004423674323501094) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 945837291111759892) (lf 17249050865) (lf 17249050865))) (node (node (lf 1400875) (lf 9298077826646756917264) (lf 1400875) (lf 1400875)) (node (lf 59929625469003) (lf 8855337974269622157364) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630630988) (lf 122610042732614) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3440961) (lf 882798992432857130) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 9003001997752602951730) (lf 1335431)) (node (lf 16040452267) (lf 1116978477548142616) (lf 16040452267) (lf 16040452267)) (node (lf 129757137707210) (lf 1116992771199598646) (lf 129757137707210) (lf 129757137707210)) (node (lf 7584210991) (lf 1099000918718709842) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797112474035109892) (lf 3539327) (lf 972885277557702724) (lf 9887797112474035109892)) (node (lf 31339772796967) (lf 119852807913496) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003847) (lf 8855365009061525962828) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 1098953083654291464) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 16644595832) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 1116978477548601372) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 118760074313740) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 134148204068876) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826971) (lf 85771570872336) (lf 1826971) (lf 1826971)) (node (lf 57729259970569) (lf 119860458373196) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 1004410480989077554) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 6789203551122010554406) (lf 3326221) (lf 3326221)))) (node (node (node (lf 565253) (lf 3440987) (lf 9002893914660080746552) (lf 565253)) (node (lf 32439284424723) (lf 819754091852234776) (lf 32439284424723) (lf 32439284424723)) (node (lf 925775) (lf 9298239979323086733370) (lf 925775) (lf 925775)) (node (lf 8657969257) (lf 828737101985054728) (lf 8657969257) (lf 8657969257))) (node (node (lf 13892968591) (lf 1335320) (lf 972885278631592004) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 113260167282716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 1080977167783460942) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528440295513) (lf 828753594659684364) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 84628054252196339615170568) (lf 963877534855512118) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738222010401) (lf 109963242962996) (lf 35738222010401) (lf 35738222010401)) (node (lf 51132995575837) (lf 1004413777510744084) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007735) (lf 7969795161945964691476) (lf 1007735) (lf 1007735))) (node (node (lf 532513) (lf 138548129792016) (lf 532513) (lf 532513)) (node (lf 58829979639883) (lf 138552827412566) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584161895) (lf 972882535221231672) (lf 7584161895) (lf 7584161895)) (node (lf 3522847) (lf 1062940778772791334) (lf 3522847) (lf 3522847)))) (node (node (node (lf 747680011046158471) (lf 3178857) (lf 8707836081472738623544) (lf 747680011046158471)) (node (lf 8929061900174174208146) (lf 102258876825624) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102158438002440724053245970) (lf 1135020364117164096) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 7453250292487068925960) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 136352529055768) (lf 8117513259410799607882) (lf 12013707411)) (node (lf 35737953542169) (lf 9297969746852769595420) (lf 35737953542169) (lf 35737953542169)) (node (lf 136354006221000) (lf 9150666042126304673878) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905641107641) (lf 990893079265738764) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698373275) (lf 1080973874818842696) (lf 14698373275) (lf 14698373275)) (node (lf 97926681079912863791333380) (lf 131953610063926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 761945) (lf 122606687060006) (lf 761945) (lf 761945)) (node (lf 9445859000902036996286) (lf 945837291111677972) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1035927981531652258) (lf 1134986279256588304) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8043708269824413548682) (lf 837768492375031860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040960235) (lf 134155384815676) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 9003001991155533185062) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1812045835) (lf 3252619) (lf 972888576092618812) (lf 1812045835)) (node (lf 64325255864341) (lf 1080973869248479256) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 9150512912042392404040) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582258228) (lf 909801896486076424) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83418980732527781374738436) (lf 1335360) (lf 8707854113463434182744) (lf 83418980732527781374738436)) (node (lf 33539064422427) (lf 7896107269240841109532) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765696388745191309338) (lf 1004418174752014344) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980599003) (lf 6979895308) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489084564) (lf 119859854393428) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821732469624815622) (lf 14362001472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 1062972118746890278) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 8117477200926966628372) (lf 3187075) (lf 3187075))) (node (node (lf 102816082649227) (lf 8855364976076177129488) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315497029) (lf 8043699249423435006004) (lf 7315497029) (lf 7315497029)) (node (lf 13429788193594314358860) (lf 134148203790399) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3178821) (lf 9003001993354556440618) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p32867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20401c81fd22b60d8a403c847100d1e9642387a49d4b20243d3c7f10f4d3a4e7528ead08fe3a4a8d6c57f0b021c328d5c5770af21c328d4c0fb02e9469e3a9874f0e9a075c16281a1044d07663a9874f03b2089a8d2c4cd0acd468e3b38346a3430d341ff859f06bd467e040877ea33b44dc3e0519b8dfa1dd43af5199810e07ea3efc88d0fbd465e05a80cca32b03ac23742a5866a0a928c9c4bb098a2a1a8b7c33122dd4646019835ea31f113c21f89eca31b1fcc3eac8990fa9462e0ca81a70199462642587b191261ec237ec6fd0df616420f0c1c503c1461e37f854b0e6d46160a584fe886f157405f8436a3071fe4427c851109d45de19a82d122df06fc1a5516d86721c248b5c6250ebd45962ac83390e161d7a8b1c66701d609720c3c6570b221aac34c4185830a063c0c348298ae620a42fe516184ee125c068810298330ba416b8c18a2af16dc029837ea2ab02342c285830afe08340ab802a8f1f1f0c447878e82234174088914783e639c2376c7010ebd1ba637687450dd1449e43587c48f1704f43c4c82f11321ea23c3c713081e17f23bfc02d080e031404d41119dba04443bf905f0b56100481b41118efe417c76e859322ca41843c485ab206e45748aa88070f161f2440187870f3245dc03d80230026027c8a681cb02c604447a747cf8ba645623bfc5f30f1245942d787cf0efd414e2b9882990ce223442a47cf8ba20fb4893477fa2ca418476e803703d63eb441487cf0efe1f048b148298f12412c0488feb0ba601ec00d857d0aea07ec10781e08f1345ac8b2906122da15f42bd9161228e40dc021802b20a645bc7a7803b0b56417c2c985770aea455c0f08feb041e174c0e587c10f8e1dfc3c487cf10f207ec8c1808720b6412c2088828a0a7192c326905301d640128c1c713092a1a0a414c82907c545be8b6857d0aea36fc6e081eb1f5a0784110916ea2ff00dc0e551798ba217e28b0c57d0af60a1c13a8f4f200a010406f802aa28f45841f3916520c215ec2bb917f0f821dfc412917900823b747a783f50816125c825905b228e0f8a8bcd17f0f921e2c403803f069a45b48b290610b2615f42bd802b22f23d3c24b839706c145e63e4878b100e0d348b290610b260384829847f22f20d828bfc03f0b26072a8b0c03f069a4594830916100823d3c8a988070f161f248a65161807e45b48b290610b2615f42bd802b22fe201c3c587c9007e45828c0c283039545fe1a6915306c63d3c23f80e120a545f62e985f8a2f71c542fd5179870e410a8bbc5ab007e40da8bac5fd22e7200c435c87f10d545c631c822ea2db01648b5c1eb1f5945a638a8682a2cb16a482f916522d645a42d69037007e16a482f85930afa15ec2ba8dbf1b82072c13181eb03e63eb4738805922ae078c0f08feb044245bc7a78273200a0ad48b8802b01ce45b40d551718ba60d342c9857d0af2005412f8edd05f6103404081fd06be456e8ad87cea2df15f42bd804100561cec8b6c0cb00e145ae2d68397206d455e2be857503d6455a8b4c5ad206e00fc1a685a920be164c8b3916922ba0d7a8b4c5a920be01ec00d857d0aea1ffc3bf87cf03d63eb40f0821b041e44c47f55167881a3b728b2c7c90f16201c2d69037007e0d342c9916507fe0d7a8b2c5ad22ba40da414c829092a120c82d850120a520a64148879228e1a0c389905aa2c7164c8b0c1cb0506409a8afc6b902520b028aec39720b9205e40b915b911a1ffa8acc63b0bf1455e7d6821b03c1449e2d5905f20ba164c03d83510c76455c2fc9127078d455e2139042a2ab0d341af80391db9454e2d1803d092e0d8a8a8c6650e16097a8a7c48301a6040a8a6c5a5050e072a8a5c6b9025212ca8a4c1b5031a159c3da88991091451e275850120a60d4c32580d308c1451608187c70f4721c43d147b789fe063441e88930f6d450640b888d0f29222608d86a302821b44089c7af10a22222086c6ff0a3101e60898015021901de03c801100ed001e1f680068bff0d5c8a045fb8bfe15ac2fd51438e7604228a0c5ef01220f8289fc70906191cee06e80db035510de31a843686d70d541b547398e721d0c39d512b83920a3488e4007800e000c89544338aba10ca409c847102544f610d822ea277223440b513986aa0dc2405c77f101544961aa9124a26f22343e7411184c6044289ac023022144ce4068818a263174c0fd512f8f1220a2000c007000244b62d9837c90c3105c1b847838f0621823f1c7890fc520363c1880ca25717441e3512986aa0dba3e9c3c70fc21f4a893c817111a219a892c5ad06e1207606f81108fc31e2c40e47d18fc221fc3e846198246049c01546158c3215dc30a5123824a0484015469d8dfe055428c46978ab20f2c219434986620d22167c69d0af21a5a166d123059a0b9c1678a50859b448c60f82cd14e5448e17082c905be296a890c4cf099a12ec5544b6fa2420c545b7852116d944865be85211701447e88f8471090a40d288fd03708f2414a88ec0df0cba097288dc1910332060a657ca8f098a32ba88cc15102aa0f8a88bd117209e1034819511787f60fd481e51158b2e1b1433d51138326066c0c15111a226444413e82672021444e13c9112a2234444889c28304da4022888d00104ea40ba816d02b0c7640b2887c44f13c1443622489e8a21700c401d80371c75) (ReplayFast.packedGroup 6 0x47ea44bc33d23e1224e1fd91b0912310348ad47d3810e1f4a447ce4323c922360e291e686e30d5c1b842d985b2296a442c331234521fe1a6919090e717748cc4851869e44b2423c03b229921062d291808ffb1dcc8bb437f807a45821a5c3310695085e19b821686f70d3c1bd4335869e0dfa153c335054d086619b8218842b0cdc10a43c786a20f1a1a3c331068d0d16198834486870cc41a1435f869a0d7a1aec34d06b90d8e1a6836288bf0d4c22f437d869e0df222ec35308b91ee63fe87b88ff71ff43fd47ed8ffa1fb20c6c85103191ece42887b28fe3214442047af90a21eba007c7f1001d1f2e3f887ca8f3f1fc43cf47938fe21e4a3cec8470f3920ae423882a8fb721cc3ed47cd90e61f32419c885106521e64498890907b224c41e482d912620b242cc89910b11e3644c878c9077226441d482f913220ba3f3c8990fcd21c64388878907321c441c47ef90e21fba422c87f1089208e43f8822903721fc40d479990fe1e62410c88f1041215644688548efb22343be4825911a20923a0c89f0e81217644d874090b722743a04859912e1d022b9c8590ae5215e42b857290ab21542b947bf90ba15ca3dec85b0ae506363de818c8f771eec0c647b98f7e06323dac7b903191e363da818c801f1e3400747858f0a003a3c0c781001d1df63be800ea45716748c05213808a44e2181c33306050f161a883c487930d441e4446186a61182906c1c7242521861aa8860a40b156490651f3837e48128efc33923e50dbe1aa836e821b156408651d1838a4742795c1c71e55472619c91c8a35f0d648ef516f8ee645ba0ecc5dd235d02ee05d81d8a32b199c8ca5153869a454a914c5a122fd45460e49150a2af0d3c8ab513f867244fa34ec54b0d39089e19e8226840b071c1024209838e0822103c1c7040d0db61aa836c8a2b156428a436986aa0da21f2c35707c90f7e1ab83de87bb0d5c1ee511d83924472218c55d086110be2ae842e886b157421a42bf86760afa161c33b05850b1619d82c488cf0d64233431386720c4a186c33906190c2e19c830a83c707140f141df838a077a0f2c1c503c9082e0e3820a84b3072412c425d83920972237c35908dd11a61ac846883bb07140ee44b78ab612da25ac55b096912ce2ad84b2857b0cec15e42c186760b02130c1c904c1096e0e4825a84bf072412f420d838e08321f0c35707c10f8e1ab83e288db0d6423644af8ab612ba258c55b09611a5e31486968a3b156428e45198ab2146228bc5590a2d146e2ac851aa2330d5c88c51cf86b2473a8ddc1c72375452e2ad914aa2c707248b1515f8676457a913c0452249489602091d70211488e09e9221909a1eb644287aca43f14140d5521d8a66478a90dc7eb106b214441a47e9910a1fa290cc15302f9485e340921586c23f26403887a9e4f3c9c7e45213843a022410452118b761b92430c5ab10c1483e30086070b2148360ae810ca417072438086fb04c1482605d80b700550d861a68360a40f160c01081e0a40b1dcc2b3518f888e463a900c43f175d46263b984cf0a6a03d472591892401470e8f786469f8b3f1423a848f09163daa7e2cfc5090611fc7b64fc59f06125c8594a6594ca0ba48e14c178dfe152c39a4a6594ca0b5c60b446b86b211aa793d2051e4e125c7e25205890611fc79252038a6a478a900c1b3062e05240ba51ff890642d28fec497090642da8fdc15d015e06aa8fcc76b23ee115441d883d1132224c4248831234a062425251e3837e478a8fbc14d0df247d622a84fca3e71c0418651f184020c321b7c04306dd137e2ad84dea3df189c31285908d971dac8d286cb23db2134441c8851105392e0da85350acd0b6617782d905d62942721c2ef05d6232a71dd1ed1c8605bc0b88e3a9c87392c0b58e42a3db3924720816d1d0947ae02c91e9808201c28f3c21b040d45ae7ba90c308ee42ea752cf952192120487c4c1f869a00f40808ea506c111ae333846a94b7307c52d4b7396e62b227e9c55b0d6a12d27e4cf2f1fa612047e450899a9a387c2408df0a0f33d9c844848120f111ae075846a94e71ddc8b591cd0b212986539831714c147964ad82e911bd478e3b9856723060d22795c3570bde16425b9cb85062e2dca765cf2b1d9605ac7dd430f86720c3a8f0c05900e10dc62088370983f0ba416b8c1e94b7296c1688a72a3bf038423651dd8032008403851dba39a47428ecc0410216475e00e8070a3ab156c27151d384c200ac0ff815b0621474602c81e2a39f15642ad8466a39b16ec2dc875ea3970d64070846aa3931c0418751c78ba620a28b5c77722d547161ac846aa387294c1688a648f23211c3c84f0d8586049403a4f019e02109c78650a5a14a109c85851c1838215348de431186720c428dfc3390e020c428dec153030546ee2f78091041546e63b186730e3d46de527840883f302040fc4bef8c6618bc2c844db893a136a204c08103f90e261c490bf0726427a1c4c39f0712435a1fbc40907ee3bdc1f98f1a87ef10241fb83f11df50fde1fb84099e163c1c2048ef297b3101420083ef2155293e89b8794859b0b345278bef17aa0bb45ec4bef85a60b6c5f74a4f859a293c8daca3f05aa29028d9c74d0e861baa3e9c3510bba1f4c8d751b187f20fd4863515b8072456a8d7c08703f9456e2cf83629d5b10342cf85d3069a)) (q (ReplayFast.packedGroup 6 0xf1c2138d6496730f9c59c8d0c9abb164c6ae8d7496734c242d085931aea2ce413192290f8a21ac2fe8d5d8e3235726a9c33d045525ae2c98d7507fa4c722c9cb3904c6164c6b085a7007e072c3e488071ae2164c6b084011a19164e09b8d2d008a21846be8d6d026e34b402288611afa4c7c6bc863b2612489c6c08d530eba1d2c32392130b2625ac2fc886710aa16cc6b2531f826e34b459c826307ce4c7c6b0804510c210446be8d691a1a168498480372452020c221c7c10f921f1489d879d10d60f1c04d84430bf14c7e1f3931d9672098c2d3803f03961f244038d7186be0e0c6b24cf18f921e7404f4137a65604dc6c084971ac233c42d58d7d26124ca46bc87c510d6169431d85f91adb101c6864cf1a65604dc6c084971ac235e42478d7125e607cc6784137a63a2ce4131813700764ca43e487a5263e03f209bd32b007603d409b8d710912123409a8d751ac233c499485ad00861f24686837122721e746b483e71ab3020c04f4137826e0cec36f82f6826f4cac0778b391ab204cc09b8cf11ae24bd46b084811ada4c6c148532ba63a4ca459c826300761f243d2931f02054ca601d9327a64e166c6bc53279672098c0e553258d86123c340532382d62ae2990c31f16c94c7e6ae816b1a194c5e32d86929aa7193498b8d52a63b034c0688d6d1aa64c6e19c833b263303ac33382608c1f178c307436d80860db298bc33906761924325826101d635b2984c5d32612353a98ac79901350016001800503fa1f44122531398c60b6c60e531186720cf492a530f862e2f8a986d265013d4c2e040809ea6130ce419e85cb0ba208340488d68a60f0bf490dc5d308111e663cc87c495bf486c9724ad195a62b4418c8adea60b1b0c5a653038b56105c1b4530180960cd297fc5ad06dd4bf632a80d908bd4be6070810ea5eb16b4979c3a906dd2ce697a8d5325e62ce297bc1cb0d0221c43e352f586764bd459cc33b16720cec17992f725f2356297dc65b235d4be616882d714814bde9798d5306764bd613382f31ab14bce19c833b04b64ab432e8d2d050e3602978c33b067a4bbe02c81dca5c7132497149e98646221242cc3330de621624f1c9e9089e10fc4f149e993d2110463e525f8cca497a976c1c103054bae0af870b0a314aa63b292a8a5d302bc058802aa5cf1adc16252e58d4e047c15352e382361a8c2524c97887e28c263fcc97089610fc63f4b15889610ec58a52cf887e2c0253ec4b909aa136426184af14f9324616d81190d4a0a9a540d2cf1546132c5404aa99552324275cc16f02e23ae2970d2df1786149c56552df8a4a14ec5624aa989ae2aa296ec129096d4b6e2928a20a5b306e40a04c91a5b2324426c8a7ca5b3130c2628a80a5af06e491c4aa989aa130455452d58d461b325aec11902362d720a7c14f02f943ae1fb8893215610348754caf89b232ba072c0e901ca06aa969c183237a054410552d189ae133c64452cf89aa133453d52cd8a6e14e42988b20a59728cc29a8a0a9403112421c8a00a5930ce40a981aaa58f02f48b552c582a60c42961c15507a2146a960c533099e478a64bcc970876332a95fc635017e10d295ec12b03554aee022810ea573179410451e7837e479a91fc6f9247d4ade21c8449088a278a95ac15323914ace32e8698a353052c29691a8a4831eac0af924106214ac609082bca55f046c0c652ab8a6606e495552ad81be09623ebc12909691c7638e88790fad4aae26792a98ace466438f52a786b20d5c28b47ab87a6057428d41738f5605ca952c15903551ed63d687b4a547066c28d52a180724a7e1af929d81364a6e3cf8808a5331e0c40052858eee4a1294ac1852226060c94a80cca52f133c8f95295808201b493b5293816a45aa948c73b021d498619c9260a51f01048c0802a9d633ac40f88e78a51b4604038528b80860daa944c7ad0fee0d2a943c7770c1649f2936c1b5099e03d49368e4aa50b18a4941c60b0c8d4a06020810ea4ff15dc2c38698a483082410285ef248149f639b874f0c8d49ee41e884a82ef0d240bb87b30ff149e69258360a4ef053c0a8802aa4eb04640a052738cb6472a938c1ab056a089a937c153237d49b69108142a4d716b434c52698e8a1d3439b52678bfa49963cf886ea4c71ac43af52618e0a0c3c92fc6610ebd085e3118216a4bb1e0c3e1525b8e120c4291bc325246d49663aa8226860705243798302a4af458c18752558bca081a929c5ad225149461a487218e42493e43c87f4a49b1e0c3cb524b8f962022924c6f9077213fa923c34723b60502922d1230585490e385851c84af1c140ab8257062549060af851aa47f053427f523d80b2078291dc5ab06d148e608d8140a46f1d9c1a4523582aa146a919c19b019948c637884fea45f1684916d229224e17f28fdc15f0e16146a8fcc43523eb1d5425a51f18c56191a8f3c7730691479621b822e90eb1fec43a47ab8f621eaa8edc7af0ff1474e0a586f123e946c63118218a34b44bc40251a38de213f242ec87910b9466643c884aa3232164424518180aa015c0d55177831a216a8b5c629086945863148646a2b71d948a6c53b0acd44b6075866704bd29ce0e28a729e1b07248e94e438d4647e2365c4cd0d95296e19d8f0c913f07148ed48898992222244ecfc522d5226e3b591a48f0f16743c348998ab2) (ReplayFast.packedGroup 6 0x2ab69e483f31c15285621c843f1519284e5428447152d02ae1dc8a4b0eb61d242ae8a131a9202ac2a6864715364f1c6f684111a4e382c9ed8a1502d6376a54dc55d152210fc55040ab8772157454d875b0e9210fc3238ab0815302a4055877c94270ee49e08559277238645098aad08aa2a92509ca1b1496153403c868d1425286e9e0855b09c638948908a1a94271d443a487328773292c50983b907ce105c9ee8ded1a4e15343978039277201e471b8e1904c6168c325847f0d063f241b143b98ab215741dc8a9508722a2a1dcd3ab1c16284c9e0855d27720ee422a8e18942735249ef93ab1426382a1dcca8707722a4250dc4c31545284e6ed8d49032e067c2ac855d1a4e05f40b58a1314360ee450a53df9496105c6f68d2727ba15349e38ddb02d6285a9eeca4b082a382c2ae8a9b27b7109c6fd53d98ab615649d853d788160d8a9e8c0df021d292e3a8874914961cd49e853d3a3aa38929e8ce2f27a638bc2ac93d6949738bc2ac93d114964f3c9ec92dba5b6149c29d8aaca7b3156c2ac868d0d12473c2718e191c4a11c454f8527142d4f5e5568533153d292e71785591496148452453d5946e4f4e2928a3ca7a338bc9e782630ab2349c03c8d4902da286c2908a16a79f065c0cf8182a79b065c0cf817ea2eb15642ae83dd2756349c2e58e351bf60d3c2cf93c922ea224210bc0ad042d4e9e2ad855d274e2a4a9e5d3ab0c8d4f269d58d27081a38d29e3c497090238dc9e2d3b31c314f062ad8a34a74f10fc553524f837e1dcc3788525064627a438fd24f0e3d4e161ad938527824e9a9dfc059277d4f0e23993b91a394f0669381eb03e6343c676805900824efe1d58074a74f342c69393851a42123401e93a70b320d8440487cb1a2a4ef61409354a7770aa41795385a70a349a9dcc55b0ab24ed29dbc47f1a394ece32d91cea75f05f42a85385a74e16642ad855903e2344c9d78263007e4ecc685828f051234ac688864d270a11fc68e93b581c211a29c2c55b270a485a9d9cd15007e4ecc1458d2b092e0d8440487cb10814ece077855b05321b7c27153afa75e07cc67653af807e07c46898d15274e16642ad8559275e342c14091d50d761b7c6958497242e192c3268d1d1a224ec61ac9194a75f07c46898d15274e16642ad804109c61aec36f8d2b021e0a0c0708d1d0c9611fc90b53ad8d7647529d5c5590aba4ea62f183dca74f0e1c68c53a58a4a2c6a9d1c70b02be0c4252fc325063e297a928c7670de24942329c6530de60912967c5330ce2226c8f686cc962b2c549678afaa5b74b6c50d52338ef21baa376c7770dd9063e0c79232a663020c1fc9330a74315c4230444381061744221479b82061e8c3cd539f8b0e082a9ced2eb07c94e6e3bc86e327331d54323539788be002c19a5395a0a645629c7c4530a3e4e3a678ccf103954e4e142816b229d4e4637f8514a71f145427683f919494e362768ca4a717011471d53898bca184a9c3c21b25714e1635d84e2a28b0a040b5914503954e0e2f183e0a703086c104857f03c14dfe2f783e2a2b3101c8ac537d880e0314050537b81060fec04d537989d24dc43bc875ea6ef153c0aa8556a6eb153c2ab937382aa14723bfc0090efd4dc627486ad09c14dbe3ba84e8a6db1db48bb4d4f8ba218ec6a75365810617449b2536b8e1e15560b18554872716cc1c9804b06f9001e2d98393000d45a6142916902d621ec3d2914ea6d30aa40f153678e021cca9b2c3fb078d4d8e154825ca6c3117c9afc593108d4d76206835ea6b71d343a293598d221cca9abc08f01220c4296ec6b925b94d5601f81caa6a70364136824526a6072a959c28d25654d4e3ef87c09bd704dc0f58dea82ef06cc0bb535181b21954230534f92d6216a9a6c72f269716a434d47bf87e617442fe41d1826e0ce419e81d303a21efc3be85cb00f608329a4c339268f2cec59e831715654d162f1861691171fec44553438eda1b3444587fb06954d063b6834aa67f2d440e78b2ca67b0c945ba40858a020f7a026c085009a003a99dc0e102154ce62bb8bd38b0e1a4a567c33906762f4c5ea8317159d46961b091a508bd38760678e1ca66f0ce419d865d0516096a8b4c4830c9645a2999d3331a494cd62bc85870c2d4cce0f5813684670cf411947878ba61e1a998c4ed07914cbe1cb835ea65b449c2fc40078096001a41bc7b9106e4b8a899c0870bba354e21383c6800f109c1be400585fa0012000c427000e44cc0004137826e4bc48c58d52a65744cc1e353298cb64712993d24b06bd3876069833906764c6c130865d1c394c7e40987bca63b15fc30b530981b21df2897c5750afe184a6c0c339067635f606f82609af3044c09e4d758b521cbc3494d718b0e1a526b6c0111ad30074087425984b609642c0801d03c93596040809a9ac30ce419e8d5d8bde02441064d4f87da17e2696c5d310a932de2ee83c69673004489c482b8b2e09dc4154811a25e20424b5c0ad031920ae32693248b2720ac3e44137826e34b42c98d7512d635840228b39196e100c6be8d0d8b5644e265bc1371a5a25ac6b08b39008a44e409b8d2d12d6358459c92270b261d4c3ae874b0b5635e43238d7d0e6218ec6ae8cb696732ce401b8d0c96730f9c4b58d6106720cf459c8d7d082634346b493271aca172c2ee82071a9d359604187c12276))) (q (q (ReplayFast.packedGroup 6 0x156c09784e30dbe371418180cf01a603646a48dad051a043c02081ef1a090c0e09780f706c21ffc6fd804d0ab612e441293b31c320d4c2ac855d060632f4667846101520ddc328877d07820de402693b31c3215642ad8ccf093e02ac08d855d197a06e467584f98f7210ac2b08740878302ac2ac855b199e046c0dc8ceb06f21ee442991f318c10de603f8d26860704bc07b83610ffe37ec02693b31c3215641bc830309e213e47178e0b107e45d4387854e8607156c2718427015606e4412880b009a4ecc70c835319d6382c54f80a90606117c2b786490caa0cd46d683c10ca201443db43c1809a156c28f85250a4e335458c868d24de097c06f93cc86070d4c22c830286f304bc07b83610ffe37ec02684b9276638641a983790efa0f047058a9f1b2e020469343c18106349a1bcc04d276638642ae855b1976127c22c80ab023606e41a98ceb009e0de442a85cb07821ee40c68853108613fc27685d11c5e159c71a87650e5e330a27fc6f719d6382c27f8a9f0ac2365c2eb885a878315642ae84f109f238bc705883f07b90dd602985b706f90c0e2ac855d06ee0dd43be885500f60f042e583e51c1504be07b83611c4a20243cf87ff104a01349d98e19015633ac3a4855b0eae15642ae84c509b232ec6678cd30dd632bc66a85251c5e153c2a983e7107e058c1818e0b025e3524147881b13f636b432a845e825f1bc43b284c5037220941a980d3025e117c054864f0f7210a43a04caf815613142ad84d919a6209402693b31c321a3460689fb08be19546d6881b1a9203cc58c8197033e05f240dc04d223a037c40d49fb809a4ecc70c80cf01a603646a48dad223a206e08782a9008235ec0f48d0481ef156c1c093e709c23892026c04d07ce349c1f784071c164eac71a40f1a39e15e489c404d809a37b407880f70fda38943ab87490dc6206c70580ab13f610442af8e2e93f7156c657481b9bf602ac2ad855d084e33042648cba8fdb156c1d484e08f0b15642ae842709da2c4a07bcd27009a37b40788e370ea206a43a481971a0a03dc7058fc9019a104420980c51c5e38d43988713141103de9ed8d051a4e01346f680f10352065c2ae80cd018a27e2078ce370156156c2ac87ed1a9203dc241848f092a03c470c8e251c5e473c23484e1278a15e400a83a91c6a0dc46938dfb1a0a382c1a7804b0106109c3c2881b26c91fb671b81a90ab6065c9dc8e1908f611d47178e2509c20ea469380cd1bf6341406280a7084e292c70540a78ab615642ae89fb08aa27f2026ce37279200fc71b85a306c62014438804d0c96029c3f68681050a376a181ca9f060520fe27c814d1c162a7c20a8d971c6a3ab469347ed815638dc026864b0b460d8c3ff8825014e034c9e9845e8ca706e41bfc76b0ace47b436843039b2e4c2c69340a78156029c35d91d509b23892053ce37009a192c05385a306c6201443888090f3e19ec340830306fe38d438a8dda86ff35243878e2f0772098c1bf816300f10dfe20a8d271ab2382a181c5590aba13b429787131c1638d42f183e51a4e01ec04f404d814e38dc2d18363100a21c43ff87df101202ac675855b0ab238641ac91951b5a454c32687a70b460d3413b837f01a21a0c34081af0296194c12282430a5e13f418f8119107e210c3f487ed0f7232440268302814f38dc2d18363100a21c440487a70ab615640538e1906b246546d6864d278e38bc9dc8d4904ee0dfc29d8682a78f38dc402887110121e9c2d193c70e1e156c2ac8359232a36b49dc85531a92058c1bf53c79c6e156c2ac8359232a36b4326867b0d76333c27193c6814f38dc2d18363100a21c43ff88250156192c22e846101a6029c9f693eb0cf64f4e35d84c927a54fb605587490eae0b1c37284c527a54fae05593e9823606e4262876501af488c2b340a79c6e168c1b187ff104a192c23080d301ae0034055845d0236201443888090f3e33ac3a487570ab2157465e93c7037213148ea86bb0dca19ec163853b027a1ea43c68d27014e02629e4c49708fe4f246a453e7870a37ea98ec57526394f96062842713f94f8e0cb819f0ab203bc0b6817f09da11f458d53e1882e4f7e2d59212a7bb0fd41b153c78ab21d243ab8e250dc6130c66b53c58ab6156424b84831bda386443093c1802a11a2927c36324964d528a9d3b91a9133662ad85590aba0f7c1ee80230b0e11ba555c5591642149c66c4a9f8ab2157454dc0910bde0f9254ac65d04bd292e2088fc8943703144d340fd8e1e154a055c0ab1c16286c6fd40aba78202ac70c80fd278e292c3ad87490ab210543238a9b08aa2aaa50dd3c10156386421380fd8ab2157454a8455152102ae6938559239e161c2ae855b08d2008c1f28e0b06a237ec9dc8d490cb638dc2358dad04ee033c2bc8a4b01561c3c2a98163143638949e383e7006a020c07e87a10f461df4402804b22a634149798dec94374f749e280ab0ab2292c3878553032e067c0be875709721d2450d86eb27822a7c9ee924f01552a7e2ac84bb153d493e14782c70cd61154524924f14d54f7625c87490eae1b8c50d53c9a7723862555c43f15554f1e055870f14960ee62ac854e815702ac1dc8a4b27821d443a485590a9e2ab45458a8708aa38648e7865b0e652ab671a8aad1bda3f2470583fb1a4d3f262ac855d07be0f7400985772271) (ReplayFast.packedGroup 6 0x10b408d86f709e2127c07b413b8ab626ac2718e06801b27ec9dc8e031c22192c026859708f60d4c08e80450ea21d2420287bd10261e4400685ab0e62383420f87131955003667381a90ab6065c2ac912925e60e0467e80cd1be600b40628a0500960e4c250849f085a01ac50384f109de03da003c3030ac201349dc8d49069a166401c840b000e00347018e1108f2192c1b187ff10aa04762d98df2801b102c01c804d0b32020c006840b007211e4998881706c5003602685992772387c24883631bea1ffc89d8d52800f0c0c2b080071a92102c01c804d0b320d349dc84b90ab215742b8800d19d2380c70f808309220d8c3ff8809100a1e7c438813b19fe37d41c3811d009e014420d8427193a2a1427a85250ac61e3488a87a9028104769dc8df51016380c0418e1f0ae215b43be833510a2033c08e83bf105d04ee9dc80c50816124401c859906c620243cf809902e2373a006c3031a92102c026845d001a33f41cf81a9032e031420d80cd075e2782006c56108ba38446738303000e35242058039009a166423c8363100a21c43ff8825101615c42b6834d001a1bdc2788df3070e04ec3108a8b08b6127c25080a90a4a19ec360885b0ac60632545c5710ada4e5a1bbc45b06ee1df209dcdf300c2339c25c855d06f60df4250804f08362a142b187b50275003620580390b3211e41b1880510e220243cf87ff104a15642ae935108c2368c00680cf1516106c64e4a8b8082365c3628dbb051235ea22ec3030ac235242058039009a166423c83630ffe44ec04184ed078a11742138e0088bb15c418180071a9211e42058039009a16641b187ff104a13b4230845d023a033c89d8083078a201443888090f3e20bc545867b0e2e07cc67b4a8b8d76156c1d784e6905f020c25c855900c201046cb86bd0d8a106c545813f084e1ea441784a69b2f1a041318d7b8212058c22080989a934ee46f18de507f213b46a44d598b6637826a4cde30ab215746f0841b084e327266ec21b03b9330e0c18108800f0c0c2b0804d0e921d5c37180071bc637c46f386c3090e26a427693b91bc926a62ac8cd6800f1d5c2b087490dc60c0c02685990072330c9eb87ff101633744d486c303d601341d58df71ae6381c68280071a0133760268e2d073600e42cc8cc327ae1ffc40587570e921b8c4d48e0119ba360c1d58d051a4f07cc6844d05808233ae02c807499bb130c8ab4ccf89da130c6674cc38922121471649a99352384471684852772156470f8caf89da335a4d4c7510e9215642488cd70a4a1cd466e43038ac20c0a27fc55b0702139a181c0371c664ee470b804d0b2e3824041830309fe4f7c6f4847f07ea156c2ac855d1946329464c836308b60efc68287fe89ff4ee470b804d0eb61d242ad85591c620fec323863b196232b422a8ca6860738cc20f93b91c2e38240d481970aba26a46f485ab0606388c97980cd09fd0c0e23a830293530d6c20d4561809a26a42b08cc3195e37a420d8cea9a0b44ec1a88d05078d33ae1fa8039009a16649d98e1701060d442ad85590aba33ac6518ca519320d8c22d87ff1a0b1df41bb8df899d70fd49d98e170ab615645cf8455173932be661808307f2106c6758599007232bc1cb835f10121e7c29a809e995f0fe46574ceb87f24ecc3a88197033e15646f284ed271e14d40c18b08999317943084cc3a766380c7048de3081611e420d8caf832e067c2ac8ca50a4e060c5824561a44e4ecc20f856113f632bc7118e170606388c26784bb1bf2156c2ae842715250c0e2ad855d060637e2657d3b3195e157c70a4cafa44e15642ae84ed155a11c46578df7084e14cc2278cc90c16331a657c083244e0f9c6fb8427006e0f1429a881f0f3e0262556c4ed0ab2157465e855f084e37da4fdce071357157c7044561a76606a42ad81970aba4bd406689fb19ce380c7048cfd1be626ac06284f109de14844fc8a050ac2158c215842d093e12848bb49fb8352065c97a80cd276615744fd8e1709ff340c27f8df893f706a40cb92f5019a4ecc2ae89ab09da33fc6fa80c5084e14844fc49ab832e067c2ac89ab03062b124d5c5590a6a2ed24d4d3b30352065c0cf85591a8e34fc0bf8d4109da210c58d847908e234ec6a292f519de033406289aa9087351c0b88d38907f166c8bf481b89da4d423dbc65d01be0a3412f44f99b9a09b46b58dbb1b460aa489543798b4e4d52097c415275503de0dc84f8815710fc647404d825e389402693b31c3202ac3a48197033e1d5c07b8e2f06f211c46a487410dd60a3c0c1807881ef02ac0978e25009a03dc6f693b31c32292c7058dfb0c9f1274213864e8e8313642ad84c519a519460cb819f0ab2489c9d7464f8ab615741e0c4cf197504be02680f71bda16b49d98e190352065c2ae92f5025e34146fd8d49008a0f0471783711a4e033470584ff818a109c05389f88783147c07b8ded009a4bd46828ddb276638640d4855b032e067c2ac8d27030603340628171135226ac22a89a686f304bc2af8e24860712742138cba825f03dc6f6804d0156156c97a84e31a0a1b7c0998dc481ef376c2d3803f009a4ecc70c812f08e638942ad84e30dbe371407b82790606072c3e4880706be0f9c55643038b4e00fc02693b31c3204bc23c8e2f01ee1564397854f07ce4c9c0e5412f8b4e00fc02693b31c32)) (q (ReplayFast.packedGroup 6 0x15dc04f9213081a363207ec00727560f9c01b804d0b360c0c404932f01f90c0e2ac80070aba178c1f2802300f6004c9d583e7025e00dc026879f0f96027c41f826302c6042442140fd8ab2001c2ae85e307ca008c03d80132756104c097804d1a7637a407e811d8f3a1f2441f8263021d03f61f38037013e05c46e440f78ab2149c5e04049884e0dd2005c3632536027a003c303000e002c07b8049023a0fec2e8808306a200dc0268595277203f49148263085a1284279922b093e373a279c5951c0213c66a784ef884e219c89d9364893f192c24f44a187f617442ca85bf0bf221b43ce937b0186116a24fc595272910b60f98d09245633da181c007001603dc024811d07f617440418037009a165418180fd8ab21f243e2879d01f90c0e0268049023a17441fd842d0606107222dc04123ae043a216c5950ab215442a781630e1e116c43785fc860701249148263009a165401b811d07f6174404183510ca216b403c81630a9a027c22d869b0f2a21bc32485f90b7e215208ec037009a0124216811d060648a208ec04d023a4ee470185950eb61d242ad87c90f86201c3c181f319fa010424f8de30b5a4bd46f991291c0e191c1c0849d0c762a9c2e484d319a1127e2ca840d265d10b60268e111b9a4ee4701864b0b2a1c5491582830f8e21c4341867d08ea1aec21640fd90d6027c2fe816301f911762ca8cfd1a9e219c436913b0f3a4d94220937a809300dc0248d07053f07cc02640499c1a01040248d69009a0104041807100ea030c1f7809b0f3e202414f8def0b324cba14fd3b91c36156c2ae83a91bfa38a43278427093a2a4a024c08306a24ee470d804d04c60a7c1448daf006e20fc06c87c10f921df43ce804908ba341c020807101860fbc04d445d809637f214fc2632772386c02681a50eae371c22e828d1bba0b046d7859b006e20fc06c865526a61f043be82fd0fbe01246cc8243053e33746bf445d9b8e098c9dc8e1b009a1d243ab8e390dca165c32586c5107e1f1c438868108ea47547144001871a000207bc00701ee002a123c5e5041503de07b93e1277201342ac859b006e091c397854f0aa60f9c0b1845b10124cbc6f18d9f1b92020c136809f0f3220fa22dc0370f3e1f2c04f883f01060c0e0f881eb09f1091e01b804d0b364f841818e111be2020c1fa824710121e7c04d80c303d607cc6c191eb1a110c0e01b804d0b3603dc9f08303048e20243e5883f050609d46ce4303806e01342cd80f727c2378c6f28d591b3e0d4404180d90caa09d441f87c10fbe1df442a82450b96177417d8d8d111a358c0298de0848f0c0c1238e0308fe3842123c04d0e92156c3ab83f5048e0d7c371838109c10c0e2008362848f0fd4123835f09fe0c0a123c3f507360d7a07bc037009a166c06f93d927c203dc123828908b607ac0f98d631b0635bc6b58cf307ea11fc041804127ba042440481630f3e027a22dc65d26990efe0df87730696460c8f943039bce381c7168e1508fe4f72123c04d03e207ac6ad40f7806e166c06f93d903924f840d4855b033e15642ae80f7012607c40f982471b6a36f46dd8db719ea0d341fa83870106010402c835f00561ffc48c890f06ee2452123c2890ea2067c1548311255903de10d92b900f6006c0ee82a90456030c0f880370b3636d46dd8db707ea0e1c94f400da5360d7a005c007009a34fc09d80831a7a003469d859900720fd41c3835f0ffe202c3ef913b084e0df41ba83c70016012469785710b961774698821b111a077417d829d048e34cc15481f11a6d029e0cb819f0ab24eba006c351009a04ec3ad87490ab615642ae83ef084e0e3400684171a96191c2ca85d10c764d9463e8cc7198a206489d87e106ca1e0c43387bd197e17242fb864908b219b435d870f239e1a4c7c5400d8ab6157464d8c69001a33bc1d48d4509763262006c1a9032e157403080c5019a27b2003c04d032e067c2b080071a8e34fc0bf800d014e34f46a68d471a7612442cb803927ae1ffc89d83f90106065c0cf817f097203dc21383c481ef04ec248859700724f5c40288710ffe202c1a88ce10ab6156427684f31a820d648ca8d330c9a03dc35e86c110aa17541df885b106a0c0c25184a5070e01441be43038ab615742938b10827716cc69e40f78c9a19ec38b8d38814f35346a38d3b092201343a487570ab2351437186c3014e335a006cd4d009a1d243ab800d1a8a1b8c36184871352029e2938b1e801b00346a084ed014e34f42ac855d071a109c63d40a78352065c2ac855d075234f467780cd27c9003604183510ab615648e784690af2033c9798cef1a7a00b4213804b0f0220341c940078ac206a40cb85590aba0c0c00393b9001a03dc09d845d075203340538df519fe109c06289f90a4227f2053c5610606001c00680f70276117422d847b014d11762ad84e0814f06a40cb83a91c0203346848427018a029a22dc5610606001c00684ed01ee04ec3a881a9032e15642ae938f197a107c2d592f3019a1104503413ba7721d243ab86e30abe15647168e1508f632ba07bc3030ac2001c00693b9275a156c2ac80f71c5a387c2388cce81ef01343618e1508f62ab2006c00d01ee04ea216d1d51c0d03de70893b91c0611ec67381a90e92156c0cb87570ab2157437184e1075237cc67e80cd018a27e44ce8a07140a) (q (ReplayFast.packedGroup 6 0x105c05344f1800e0eec2fb8d6b09be156c2f984f1276635bc2fe849d0c763342278c4df09721d243ab855d0dc613c42138cc08bef12e42b98a4b075515ce2af8d768adf010c1dd84df072212e43a4875724a61b8c2788c8889e7211c8ce887289e3360c3618d7288bb0a046e943bb87764ecc22e848d0902385427f81f11b7911761dd93b308ba379423b8de709fe07c46da43bb8b36117426f834f0276156c2ac855d0776358c6f88287090637941ac919508d2473c6cf80cf004600742c086490b0e0f946f181f319f2474414e81e104861f8c2b9821b0bba36321ddc03b0b36117407784df069e04ec2ad85590aba125c1c390891b060d648ca8469239e36c40678023003a1604324858704e60f9470883bb04860a740f143bb8fca1f8c403857306be0a641dd445d89be11742bc91cf0b5a19b42d58a4b0bee120c279445d89be117497980430ade218452584f1091e11dc2fb93b309e7384469584f31c7113c62cd8e071a4213c471445f78b36347470184f11c3511762ad85590bee292c22e93b308d2005489c886107ce07cc077910b19da33f46848d070b36110c423445d81de442c52581f319fe33b42418d090ca2105c22e8d068bef18842fb847d03e633fa336c66d1c66120c70b466d892a11f470f4621a76617dc24a8d268bef07cc68145d590261f222b7c56f27661754719848f1c45175624a84891c5915be2b7848908fa38522b7ce1708ee388a2b4c13514f5137e26f866c8ac74eb434044df9b9634642b185690b02166c003856f007645149d98df5090211dc6f08df709fe137a2b7c55b0ab2033c069846f1be9158e2b485831c0215bc2b145c38e822a8a2b7c55b0ab2192c3268df5232a36822b1c5f70ac6359c02c8e010b861f7c143856f03ba00ec2cb85690afe04ec10d8d8f0baa37842e08df7264a21f43e588411b95175601d85590aba0d3424b88550bba37cc1ee83e706c6492c42345c39ace165c3ff88770bee00ec14393251bee17046f0849706c2171c34045698ad2368435e85628ad3359c02c81a50eae08dc2b482c103c515a66b391d1247a17dc01d82730b36083c6b38d190436363c04081cb0f8244dc3ef81fb0ae215ba09dc5b3027615a42e18da08ad316c42da85b303e633ec35e85688b8709b46e545699b6e04ec2d982791b9504ee2d985b5027637dc2b48d591ace19b42e0c3a9008633aa2dfc2f109c515a62d985c30ad2125c24086211c0115a62df85b3027637dc2b48e010dbe47546fb456f853a0aa46d080d1048515a62e1803d0ad215bc2e045c38b6604ec6fb85bf0ad215bc1dc93b909fe00fc6fa8e0108fe17062e185c1242d04ee36085b30276380436184b90eae1d2437185d515451b063ab84b90e9204ec37185d50e811af66b3805926d104ee2d9813b0c434ecc6fa413b8baa156c09d8621098a3032310c5d50c4216cc336c1f319f518862df85b30b6a15bc2d88d6723a201649b4829d1b42036412187e50f4a17dc080c03b020104ee2ea85bf0b6615a4147813b01a600ec6e591451a3117f63ad87490c8d17562d985d50bfa38022eac5b308ea123c2ea8df48bfb16cc9d98df508ee17de0038d188bab4ee41dc44df87521d243ab92f50dca137a2dfc5b30ac707c46db45618e92156c3ab86e509c512861dc80070942348a27fc6df23a913e623c83f127190ef61dc93b9000e34742ae83bd0772001c0cb819f0ab2128468c8d171a46489c2098d1b084e13b40c18cbd0a6a1e121dec00727090eee2ac855d077a0eec60344f587220e1c6f344a1a70a4f8468b449f8b2a34b2216d1db068d0ee60038d0a86a3008c009810a860711045d8411d82e2027a07ed29906bd03de1a684910f0e45cc4484007800e013407e830301ee352c1a8811d2772386a1a8c5b31bf9047608e81f31a0d04762ac855d0b360ee41a885cb07ba0f94011801307ce00dc0f58d7f23d6030c08e8d648773020401b85590aba1e543e0883f03e607ac1318d071afe01048f580c31aca025c1f38163226a0f7a1a8c353226e215420486550c960bec6d787b71c7103de18180fd009a166c2e98351027603dc6a0804d0eb61d2432383b881ef0d44181800701fa01341ab875b0e92156c0cb819f0ab2465466c8d3307ce10b469d84111a8e05fc31d864701ee2b1a216c13b006e166c1a6842d06be0e1c69e442d8ba61ffc404913710aa1f2c90d823d24510ee61a9855b0ab218ec9ca8bbd08b22f021a8c303000e0d442ac855d07be008c009804d080e174c2cd83b90f8a21ac8ac43b98ba600dc2cd8197033e48a4131842d0bfa1c3c1dc8cc2885b21b43ce930b02c604221a8c3030ba600dc026859b07ce0d440b1842c86a30f9c18185d3006e01342cd8351085b4c2c3cf886f22b10d4600380fd06060d442e98037009a166c3a887490ab2127c39b8dd5085a149c5e1449f87ce10446e4915922e64cba216c55925bd0d46026875b0e92191c1a8863b158d0d462e9859b22b2219c43791370f96486c18d92288607001c54f80fd009a1d6c3a88749033e34c46cc830306a20c446c586470c762b1c5b8831f063617ec893922886a315641f3840f0aa23652181c163006e166c54f8751032e067c0c183111b160c0c3e49229245609b46cd87b71b090c0e54f879d100e0c0c1f38411265e3632181ca9f0ab215741ef83dd00f6) (ReplayFast.packedGroup 6 0x6c10448d98caa4d4a221c3ed088511be23c846e823b020408e48d7806e4512360c7630d81227e2ce9168912f00b49be48918b2a4562439c7652555215e3859240908b130c7214843a5e2227a26fc1b509bd0ec62d383b0907300e49ee46ed86721bb2417c035272520ae01c93d68f7f167c3df48278b2a353a40dc33712d5205626c92d090270534924480d8a5a474a3c8c5a70f2120162a492c28fcb06cc91b47e38e12225a3ebc34d11211e9e3b983448d3b156434e4791807e0d7a3c3c5a709260ec23c2c08122611e0628083e28e83186425a46f78a424a5a37ac1c125291b2635c87d68d8f197414586988d83133496742a58d4a0a92336c66d13c51afe0aa85188d7b1d543a7866923dd118e381846287130e2474c83831d2105fe0cc819102fd118e0aa84630a921462340c5e707c919b6226844b087627fa328c54908d9193e222844d087627b2310c44d089611144f945fd821e05fa2b1c1c1016206aa2b0c5630bfa15841c68e948bfb17f42b1c3990ac517f62b08e8c8ae70bc40ef456f935e11045a145698ad209d41398f788ad33cf414390168ac70e941c790a28ac30e5c1c18e9a8a8b04dc0f581e71b8513fe92f825e89eb157405a81aa89e306dc09e44df8a4e159a26dc8d711b21642237c3f109da206c2a28845104d117e22f846f17d603cc535446f81f603d4520445f941e2b4c07c8aee88bb18b42c844598cba1a4a1dec08f0a120f8a1d8c03f249d0e463a3874f0e610dde3ba86e286c3156495241a58382465a0cbd3b71a2d03c61f68427193d02a62ad8559278203c201ec4df069e065c0cf85590aba069401e93b306c2348470a8007006a03bc1dd839102fe388c0b683b101520ef470383df275601ec714840f013e2c2458183770f290ef627683f916110ec60038e2302da1d6c3a4855d27c62c3c70384130c8e10fc58e43918eb61d242ae8a4b0ca2105c70383911c510d8601e93b309be1d6c3a4855d0abe0d8468e8e17000e292c32884170776380c70d83918c8e109c31d8cbe86c3157c26f803d093a0d840778007077a348c2fe8a4b1a36193c9d3436189be00f42af849d06c2156c2ae83b907760e4420b8cbb0bfa10fc668439187720eec2af855b032e067c691817f163205ac6ea43618ca20d842ad855d19361d6c3a48427087e38249e58cac86c3156c2ae8439175102a62ad8559160e148c591403d834a00f40038d21015200f41dc93b9000e0e442cc81a509be13d46888d1d2786195406c849d007e469207fc49d25f902a626f81a5007a0ef41dc802f22560aa49dc83ab0eae1d2437584f5015207c46e040a98eb61d242ae864701521b2463f40a98eb61d24323855b1b7a371c24e863b191d00f61c881a509be13d422e83ab01520eec2cc803d06c220043c1813b01fe17242ae8393887e2e2a07fd3d90eae29f2054c4df034a11741d5839307220eec27a8599007a0d84402883910121e9c3ff80ff183e03fc1dd84df04e602a207fc0cf07621162054cce3104a202c1a7813b0ab615649d98da5093a136c1bd8335191a117c35f80a900a21bd407f445d87260eec1c88599034a137c27a845d1b5203441398c1e88bb0e4c1c883bb034a137c27a859927b23854069845d183d116606980d11b490ec62ad85590cb611ba1c9c02f072606942ad85590762196c2378015277d0ec60d283b11c2a034c1c8803d077616640d28d21228a374a1d8c3bb034a137c27a83ab0ab613c21c9c3bb034a137c27a855b07620e4c22c84f1898a320a22cc1a503e634021e1c65d26c50e4e0d284df07620eec27a8a7a87230e449d98de487230e4426f81a51bce12741dd84f50ab60eac6414391800e345a1c3c00719d906960f881a5000e13fc68941a5834a0eec2cd81f300764ecc1c392f51bca372468b80d322890e1e67f80d3070d06960f884ff03490e1e67b914519d906966898007006a16641dd81a501a645146d941a589be0e1c2cc93b31a3a001c01a83bb06c220243e580070b324ecc9de8dce831b161c308402f8ae600bc6c1818d1ae6475436f81f11ab500be1dd84df005e358c1c3803f0b320d844028871034a35bc0c68d730c96158c1428d5e835313b49d09330805f06946b78621077603bc0c68d7309be15642ae839125ea33cc01781a91ad6109c1c98cbd0b2a13b46bf85f71aed06a667980ef0352065c0cf8a4b1aee05fc68780cd02da286a1c9c04b069e04ec2ad85590aba109c65d8cbd0726116440a880d001e0f0c42b4391834a35bc1dd818d1ae6137c1a7813b0aba360c2cb864b071a13c46b5842718ee0ea467983910726172c98f44f189be0d3c09d8a9f1f92354468784131afe174c9ca4391805e137c02581a51ade192c2cb862107760d3c09d85590aba0e4c65e8815101a003c42b807b07860f946b541a5877606346b984df034a156c3ab85590aba0d642299195058a4ecc8e784690ac2161c01182c707ca35ac2138cbb18521a9c08f8adf0949063626f839109e206346b18573077615bc2b48cf2831b06342b9c0071a1d063601f859909e2137c1c8855b07760d8440288710ae635bc24e8c8281ff0e4407f84db0d8e052c0da818d0856216a2b9c55b0ab215ca310c55b0ab2034c0688d6f276235522b9c359232a4ecc6aa882b1b0513c627884b9075513c66878573000e03bc2788d7f0bef))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc6114dfd81be042a622c43f188937ee2a68df9831e4bb2629cc53088a31226fac735051e06126f9c199012537563b6834b06920bb46ed8dd48c831dc43204ded8e8e1d54669c68d0dc92a8e66984c515451b9e34686e69bcf0c5c5b84d6ba3be35ac8e446c58d8a43f26eec191034203326edc31714513756508844b1439374e6e983fd07d641ba6e9d08107d241d21d6c3550759373e3a781571b5e0c4a6decdaf04c13686130829898831a245f74b2b9b4232d2573c4b91b7925164a288de93bf277c18c832515cd277e59583171881224e4d089de881f19c4266853325510fde1fb90eb1126103c20590ae9b9b271c21d89c29b971104622488b91161b3a569c88b15a5274e89692dc93471d8c26c914c934326844d1831f13a5371e17384d91ab13716344829895ef0c6c18e8af69b7b1d0455449a186320c944d04dbb9e8a09cc800487990f21c6a6dbcdaf005536d6075846c93c34adc32789e0940710ec50148298ba220a26d9c24d0cd1256e3d782d5118d25164ad82d31289232e22588ca93f7054c4fd830e9b631a2412682929b5f1d743ad80e3193536b627481108c6f16142c58636987b30f4586831915c530f66688317187936a62d583ae956333445584c0d981a13642618aa69b4b197412e4da386ae357c61cc0b508612b7656e8bed18720c6c5794da1888e10fc6504d9d94b20b545384c3398664c4a618cc31074a0e3474c4c319d520e3c86b43a78d461a94618439d837e06d40dc8a0e87370e741cd83a71cf50e7683b839d1d0d0e7e8469073073e3a0a6cdc5270a6a32126ccc6c91551365e011825e9b2b09bc8044be198ca2bcc18f8c3884ef40bc7a2827720011d06698874095d30c54190832315d12c1e583843f088e313256ecd9515ba0c5c5f04d9586420c545724d5f8b06357a6c7c5e707c1362e2f482089b0b02340d54a9d89862a72696c249239206641604cf399e6313421d8c42840f18941038209011a34b249ac2db12691b16362910089a70bb426947b38f661ea2269c4d302e91be637c84de9b07149c0a591489a970d64975898e94f3015c09549358ec606bc26980f50ce2338242ec6f110b9232e21f8a7891030ea420c47eb8a6a352a3d7c8cb05b624d2152c2a50fd61f9c42787af1102226c09e84950d9934be09492dd0c5e18cc3aa83591a5e2fbc0e282c49aff0c848d444cb899e132c5164d7b839e4b9206bc76501ad35e62268cf699df4e8c2a848858a6633ba3d9c14b0f1905d607a81b7064a150444287f70ff21eb43d9817499c304643528ce09aef0b7c5a64d739ae62acc18b8b3a9ae70c8418a8ab6824b0b0415f812503c135be6688ac09ad7056c1044d598eca03cc29d8d4a84ab1d3c3aa82551ab20b12696c6250e9e0c3c18881c904a2082401391ee977334b45dc8a3a9ad304646894d678d02107239fc763036a1cfa6afc5890c6d035e0dc84cf01f214cc06b4d5ba442159a6acc199062535560dc86c09aa7177c3084d5182a609241874d4f838a072415f473f864e1cfa6a5c1af0ace213442587ad0f6205d60ba813c8e7f14ec339873f0acd35263a787470e65351e3ae875b02f2041c97481aa9a8b177c309445d8c6211726a0c251061d34fe5638325178d34ce0948d3325b934f67c484731ee534ee3ae875b0e76042a69cc327157134de82f9167206d34ce33382c49a630d642574d2f83920d6433385909a5b13345dc8a32918322fc46085909a4f243448785909a3309341604d13899e06e407a92231c9534460508a250da728cc07d8a0a8d9f1b4c39e86ce9a1f05542364d018a8e146a67dc5310a662e9267bc9b7087626ca39fc84d1096220c43c86cd0e7e46e2667c4b5199e12ba67ac089041132e68e2851c8cef32e433b8c02963f046c58f46798cf22d32679c439088a3112677c32313f9339e673844508762e62674cce905da0b845124ce994560b9c59e4ce7971610e45c4487383721b04338873f10e5338e2a5923499c335e43664cdf8492457a66ec1290589336e08f84a48143336c0508ab299b703cc07a8b4499b3113c21f89b699af1d94299856698670bb41698c3289eb070427a4cd18a760c944fe4ccf824611b22fec02302a217f2665c2492391331e12491c9198706641624cbd8a3614540ac91c4996b332c21c8cb4995f046409e4173835e05cc09e4cad898a334264ec73b02552ee626784d917711ed63da813c885b06dc0798321085a04fa64dc0e70355323e88b8ee31db20fcc76d4c8d82be055c23641138ed6050408986cc991304a416144d189a219c43694c7b81ca11b262dc3a90b5d050e3a7874726b104fe0a18189027d05d60c58174983f0a1c24b83b0981b2abc2628cde980f302422089cc96eb0bbc5384b2380ba078a58fc1b7248d2c7602b84b69633151c3984b1195022abc2678cda960f314c21c8c5a960710ec62d4adf8dbe0be253ec05d14f927fe4ff843913e52a0626c84cd1541205640a8a8095a71d8c33986cc955b004c00d807495171b7c2d74a8580b2015c1624a7d855e078a535c7e925c9286e5ca82ed16ed281e07c813c8f171e2c2534a0581be09724fed1f323061e9a37cc6f92321028607c8ac0813b0284001809c93f70a240be49f988822eb24f6c43f16f5278e4f18323062a2dd24f1cb65063a2e1a4d5c31916f126a60e0817c92d7) (ReplayFast.packedGroup 6 0x38d45568ce70a8e359a5d9ca33098a2eca693cb5b039e2cca620c4bb099e28d2460c59111821314489439f873e18d4116439f8c6e0e7c1aa90eb0d221a24116862f0c66349c62050eb8e8e18dc875439f873e0eaa88acb99087e2e82857c989131a11544c04f0b8bce0f72622cb791c322af243ac87507de100485748759df60fa4785439f8c6e1d3c3a38875073d2c0e0128bee873f08b431b874f0e8e0bdc1cf8732943f112c222843b193d18de8ea81430e9e1d1c8e9860d0c6e18d46d18c39082a1cd4344845d0cff005c00f80748c6f474c33f854d0c6d19fe8ea91d30eaa19fc79e814305ee1b24554860d058e2c0c28f8a1f18892c0e3aa8f3d05ee1d3c3a387350d120a2c5428075002e006488a4a1f8eaa3cf450f8b02a3a7351434887550cfe475479e874f0e8e1cd428f82c7102a474a90bcc0d2242330621f8cc109b22a42902c89d1f8a12342398f8aa3ab475433f914da29a0eaa8f6d08d03d63ee28eac67f0e8e177c3a787350d221a2411686330c6a0eac1aa8d2717dd2bbe577852718c1465e8dd841a8cff19fc8009196a3a70efc6295197a32e08b28dcc04310c146a60208d3aa32f19fc31a874f0e8e1cd428f84b9058e46e46224fdf87060e5c83e4c45877e31127e0c5ab06dd3d7e0a091db06853c9602c910a9d871d3c3aa84b7033214626fac75d0eb612ac50d850f035536d63a78db726ae36f26d7d0fb09023e5a33fc14300da1d5433f868d05ee465c1cf910a8cff050c06580c900de01b41d48ead1abe45646fa82890cfe15344d48d4502a215ec6db467f9bea36bc144838109720b1c131875d0eb636d417b86bb09ba11ac09581ab0cfe4e8c0ad85511b6e0f9c4888d2fa24e34ba6eac47f092e07ac7c34d2f9e4e37540f591fd219919fe235851f0bbe1c3c6de86490af2184c1f3867f077e449c6974e0d90121f2c1bc4d2f9a5e4c8c6ea467f9cb2383433f887b100e39542d1835c9c1b39647938e0d08fe125c7af4db585e209346da4e59a13207ac7e04e559f6e38360f590769beb1d743ad875505321cec6fa8d3b09ba0bc40bc92bc9bab3c940f58f709a5f3b0c0f58ef894e7441c0f58fde873f1a443448d2f09c5050e1cf8dd51bba18ac0a185b91c9d050e3aa86430c563464161814314e537561cf86430e9e1d1c6ea887505ed37561cf862b0c8637746ea81c5240e3e226eac2f11ba9298672a81f303d23f722dcc5b903bd287e1df91e3058e0b6417482eb1a5a298450f4cad995a2a8425d8aa6995b133c6564c1d983a0b5c5384db585ee1d546fa8e5909c638346da5197851637d28a9c24923bd396617b8e53a5ba138a6fac2f719ba138a1cfc39f1d5a393a1c9c39317250e7e6fa868d0e9e1d1c1cf87329beb3ab46ee839f1bab1d3c3a3875505ee1ccc14582c49abf087c1164d479d5207ac7294c7b87da101c1ff8ef2949f101c1f68f0490eb1a343994641a33e293c3c2461b8c363f840f48eae8c3707cc0f58e58873f1d548d48f3d073e186a31bc74f0e8e37d21cfc1c11bba063c06691971352060c0598d5f0c6e351a1cdc39b073d186e8a985f30e9e186c0c78ead045a087c1888635016603340d68c8716ce2dcc58185c718f6375443a8640a353454c8d491cf9bda13a28d4c22d0c6a0b1c25c91530e9e1d1c8d490010e6a147c8dcc3bf160546a611680b3019a07043a7821f031e0c44756915316ce321a1b1c49106c529fe4658a7e92b7256c6384cb7810e32da8d2c477091243e28cac48f090e11d47c2518398f62e0a8bacb7d15820c5c5b65167a40a4e0a753c49108f23a9a72ace5503d63aaa8a9d1530d221a24346913522cd45a60f48ecca2cf3ab46ee8755045a2fbc0e482c505ee393a8acc74f0e8e1cd28a9c74f0e8e1cd41d7914d882e45262d58d449c7b38f40f58e449a4f349c48dc43f123545165db843f174d3266653843f193144d61aa83aea2630de42d3803f24f1395e72b82f69e9b3d1c7ab847f1e99449e1bc924b0f21447614d8dfd0525445e14d8e5785520a623c7c03100d61e3c0e54e4fa22e393c0f881e71cad393e7278e74a22f07bc0f981e91f6144565f7822ca21716e40f050eb8e9e1cca844c5b904460782727c1eb1c9d4166844849709024162844d03f090640d2840c64d0d05405e3258682990f321c74381eb1ca1321e0f481f31f79205e40b83c698ef321c21f8c76a013042c14c50018d1a13a27e4cc41045929ce3ae874f0eb61d549038a729f131d3c3a3873302861a248f74a7798860ba453b4f73888e10e463e4f3d8d1a0dda756c22304593a6e74d8e87072e39ea74dc3a5073241da4bdd12112f5295e16a8a568dcf1d1c3aa86e693071314548497b9306130c4bd4db7839236da74cc5d124593a463338db49d1b174c04092670135390e2138fcc98831d3c3a387330286310271bc6910b5d2d9e5b38b769c6b1d3c3a3873698a7314c223844b188538c62938ca496cf2aec18b8b669a8f04146a34c1b85b6306a717cee307de413a712c397071a40c2670c2db19c12c2e65385351615386618b8b689c1b1d743ad8129243e4b72445c76d11160d2a705c75d0eb6379e072846898f7379c5634a1b8eba1d6c63d4945943628b23d7c7af128938267c2847f1edd31265818c45988a3122581c44b160530963b8834a92b710fc63447af92b60bb43d74c23984a)) (q (ReplayFast.packedGroup 6 0x234614482f8919f2344467802a83eb17140fa4a8fa61635dc547530b85c20bb452252e388aa4b8a94fc13f036e4a2277dc40508063bea121c0d904854a6e1f79082a197100420390caa3631d5479282c2a263178c1f1506da0ee0e348364c9d993a06aa879d0f31db20fa476d50f388020fbc81950c1880200e41af929b0131405620d914d0845385e1ff8e169e773cec80a82731ee900361cb8401001942e62d3859b2075025e01b81cb0f32025a006c00d01392dd61758b7498c72abc1748c629e3700dc9984a4f949e3c5c1f790e69d5b41ec213907e9c67089c1164e23838e3ab264dc33b0242326c388c6af05810ca693b817c83770cb404b83290e2206ec8bb4e1788020ff478d4d3d9a7a3e44860848121e534f669e848d08ee42e26f4cb050a7632aa691d26526151df6040877c805f348c01b802e9b57006c94f4d03a53a21fa40bc3e9102e1e42017c04d03e607ac681803d005e38cc6d58e1707760a1c8d885c70d8644c471185c11bd1385e0038d229b5719343258dab27b2385a230c0d30906192c230460f8b56183a954c53b036a4aa241ec6ad095d20c641e88308f671ecc09e5393867a18cc3af415982ba05629c7c7790eee1a4a9c6d35309c54e168af8e9122954d4e9a98434a6fb057c921846b26f94dfe0af937d8e160c3a9bdc6ad09ba12d2390c72107554da61d784e8a6c706440be53598afa163c34953578b5a0da2968c1790215208e1ab85a910451c86968913882b3056401543478e420d1a9aac42f08621d549a9c1a1096d4d3637f851ca54710bc218874f25454cc62219228a487057c921532f8be61072993c7030e0e1642992c62908654c8e2d2847b0e2e0a0c80b5313816a10d297bc04522514b7e3aa84b6a5a3010c1d952cf808644e2411c5e30b21203e411880ea587190c3af48199042206295ec629256f1de432352ab8ef21ab437152a5803a042a94fc01300e14a6631b810aa52f030c03b5295882644e2121c655048531a623c83b093c3278495b844118d149e6342868b08b949c619d86af0ebd499e048937ea4b31ab43724f3b850e09d479d519da33a072a8d8c5a525ed19e633886788cbf198c32f875e99531ac43af8663096d19ce6558bfb0ce632a26e0c823100536fe32c86570ebd1c6e378852b0e351fd605691b08f1337046df81aa897f03d425f813d0f1212923d8c7b10fea0d0a927c6ab0d521642923c2e9248d492e3bc920f0d521a143725249a6f645049b2524780ca4b648edd1db22dd490608d86a30eda0d2c3fb87ad1066220c27892e309061b3291bd1db1849488637f86fb0e9a1374667521f85da45ba8eac1c10199474e3428376a39f1ddc32351a98d5a12d2216c2df085945362f183e4a24315dc1f250fb883e106c7e4c5ab22513b0e23c849121f53ab60e282269c6f49641624bd38b522f4c308441986ae0d542c4857b0c221062712c65b08cd2db65be8b45062a2db26d7cdaf219924164828907005537d62ba857f0c2137b60398055086936d6022836a9abf17843084d3b8e9e1d0c323403d807a0132699d3771352155a61bcaed186e0c7c62f4b2986322ca268cc76f0eca3192578c5350a422bc2592c5350a422c92671c49722613226712903b0706411a44fc035113d2116290884495cf1acc68c48058d7234ca373c6ff19c51a4635c8c88873f1c1c4024207867a49c20a1c39f1a761b9c34881430eaa2ab433f8207008601d402c8a5b05b22b9c088836e840f050c3488d5f040e2ab4211841d0a8e34dc340420782861a44556839f1a761b9c6af80c31a6e363c43a8b03102a081a69bc6350c5208b2103c70f0222417476e8d37206e417c2ca863b00723a341cb8feb18e2087c1034d5f9a760e7c34886431d5a357a6d1ce25072a40ea6afcded0eaa357c16c8c891552242a6afcded102a36f269dc691073e473a63dc72f0535242e0f881e71fad1a4663d83550d220e7c6f6875512160b646a78f890eaa0b646a783551f91242e0a1839f1bda242c0369089177236f2647c40707da3b6a63dc3ab12171a440a1839f1bda01b43aa83a92112242c16c888f1a9e0afc1268e37224247bc116487598f621d2581cb031b463152581c2eb05de299a551caa307fe101c76c4aa3a07a1004771490b828601b4065908901920ea4348839f1bda01bc3aa8d5f0d12242c211841d0a9a138c69d8357191236d4148490b9abe1a243488143075238dc1cf8ded0e9e1d1c48587370a3e2a8a485c22d1606323c485890917dd2c0e31a83571606363a6afc6911a9125ee3b5856687eb42f478983f521c51a4632181430bbe0e7c6f687551abe1a44344872f0c2637d475680c9019608b48908dbd07560d545f781c912f60a4425a911b235137d60a1839f1bda1a4434483a909c60324065822d083618d41ab8df517de3b0c01286809abf1d3c3a38d5f229a1cd2890c75505b2223c6a782bf049a2fba6decfad03d641726afc143073e1d3c3a387550192032c7568d5f05261cd414d84e3235232242a6926f1b7a15e46a250eb9f5e07ac8314da385d22a3a31bc015003a01d21cfc39f058e18dc71a851f1b461a34551cbb9077e43aa54ed1211546136454e50eb920623fc7c44da39a9218de321839f8c6e18d41cf81430cfe43ac34886891b4611726b3ca3309ae2e3231bd0eb0d220e7c0a1836f0c6e) (ReplayFast.packedGroup 6 0x151c865531b86ae30e293dc35706b24d32902c4b92409256630b8874901b14ec0da87650976203493d856692af0d5c71048ab9e86255c4558229087e25620ddc4e126e212da0d3c1bb034d4c3e15881e2a55b184c43a529b91b6490c464522d8fd232424c8c76b0ede2642915c979087225ba90ac35506b2477447080651d2523c647392dd11e1432e1ab83592721426e29d853311dd424626e8d318d5a34c2455cf4312ae11044554f438c6a0d5c05f84329e7f0d5c9924e9986aa0d6487790bd09023e32715c155254d14a629e8529131d3886314842e930b13642628e21130a1ab44be4e2786b2046408d8e049c4312e42628d3112f9387612487109c27113c4c04e05927a4b744be4dd1898a491a6e3c4dd25553706192816895d305a4574930e9b4f0c642074d9185e2337a6c0c5a90c2535c67b28287213514363af850d047d350e39687270ebd347e26a84d9148533c620a843299bb37042284c699ea640ec2409056987f092417c4b1b8a4614e42988b1a97db13843754be9811e0f925f1c5df0bc21d7a5f0c4d902320b6c96c4bdb864e371a5e7c65b0d352f2e7c982751e7d2ca613e827921212bde14782f895cb1dd43754ae18a02154a568c68f0b5d2b3e5f08acf15ca0c9461f4acf862e2ca24fcc9f913752b362bb8d7093a7196c23649318eaa1d1c375432f81720cba417c6850d1616423f7c3d30aa51efe22489cc816f0cf405b808f03551e8e7ba84871edd1e2610482050d0717b4187467d812210722edc40100720d7a2ebd0cb1e3a432c1ff8ef88ae3485434145558d5a12ca204c45905210f662008ee087934a6c777432f87b210ca196c0390102026c3ca879f226e20240fd856b06bd0cae05a9324854708a45f6843f257e2fa2150c6b919b909be2808e90848302442f78208847f197c23641fd89d6499a0fcc5ad0d35074e32d81d18a0211b20ddc27505060a1c79c41a7834e09cc1409010834f3d9c1368f42832b274c8af411d8aee161c34d40d59ba206540ce80d51a8605f408e816b1a3d047608e81a7159e04dc19e81cf1599069e06a82811a8505a65688ae915ee2b8206ac339023a0cec9568da701aa37ac02281690b5a489c1f381a71c424f841b88e271a3e38142d080370791069e28f8339023a0cec9568da704da06540ce8183269105a619c811d06764ab46d3826d0ea61d2c71581691c421cd438b8b4e82d303546f58e2b0b4a0ce408e833b255a369c326826d0ea61d2c19e93e11c4e1ccc68f871517c600dc42083f312622f6c5e5823f0f821f2c0e88d90823b04dc0d181a7032a067408e8da702d2350c14481ba82d304746d3931b1c2605a4710847d1ba205bc0698263026e068c0d38195033a00ec08187a510f64c8c71593370377079c3c441699ba205a4715811d1b4e4c6c70980d51bd6347c0dd8e2727c2350c01a882f0f461f1c42041bb82d238ac08e8da72636384c13180d51bd61c542ce889f1a8601146c0857924260dc41f38e991c0905a608e8da704c603546f58339067616b432e8d1f04c2005443083711c4e3c6c702411d84c60ce419e811d1b224c446ae8e271c0a3c6c68f411d9ba204dc19c833b067a0bf499f40d581aa09bc6d3803f0b4e074c7138dd11a3e04742aa826d03961f043ef913701020bf40fe88d903b215c47098e05048a196c28080cf08d90476710826f1b4e09b406a803f0b4e1d4c0ce840b039631a43c387c91c26350c3ce92fb023a146c6b08d9081ab09bc6d3803f0b4e074c7138137065e38ac13a864d1a3e374442087c10f8e44dc3ef88710fde06ec387867d0aaa193417e8241081207e4122832d06560a8415185d70bb6084406a816926d906ee1378da704ea1efc0e98e27037615569888d908377169c01f88410f92201c4158e210f8e1fbc3ce87c10fbe44dc1378da70c9a09d40e98e27026e0cbc04082fd048210240fc81d9048a0a8415185d70bb6084470280d5037610549d6855490571244415426f86720cec1378e2b179e098c14392ad1a852f3e98d8e1304de38ac23f93330f7f10041d8426fa636384c99985a7067219ac3db8d431c3a120446b8dd083a70ce419d81d31c5609bc6d3931b26661edc32e8e13081a350c12d848104c60ec2137c26f1b22347c6e883f3a60e09b489b87c1245109be13780391a3d09be6e8833d0672357470283f303a638ac2cf826f1a3e0f2604185d104da48a491687c10f9244ec3ce83c9013e13ac18f92fb11b2384a137cdd1067a0ce46ae8e051a8609bc1f9859f1a3e020c0b58cf083a7374401f93af08fe384c98d8da7276e1934335859f0be60d3409b875306721d2c19e871524561ccc3e087c50fbe21ac3df8e051ac236442e982fd048221540e98bcea76f09c46e853af87fe4eba9d8c58708d94ebe19c833b0762098c14382751a864ab46d353ad88fe124470985011c414eae01e8dbea4c7156c93153a7a4be09829d0c22103c12abe0e08180942b30cc5574a13942a284a416c199061d12662b38499105a212a0bbc767029614bc0bb53978d660b0c162824d05f145a60f991689a831c146a053958aea160434d496b83be07742bf896aa0db05542a58182a0b319ac39a4fdf8a9a1ce26c2c20501123612120c64d05fa090278dc5a11e353d3682c8f4c8cef3f7c83646738ce619e433b53319d224b72985c3a92515))) (q (q (ReplayFast.packedGroup 6 0x216c29585410ce223dc6a5852d216a428422a84270a86262a2a0c35506b2432485d84ed11e615046a5452b8b1a15ec349814d123e0d544aa89510ce214ac864485b8b1a15ec349814d123e0d541ab835924864a8c4aa894b0ce2429229fc58d0af61a4c48f802906aa00641ac853f217619c447b810b11c203d47b5453f8b1a15ec349814d06aa0d5c1ac853f214a20d62a992431296204e98d89571152113c4a947a786ae0d6424d9355127625e4476893511a514fe215858d0af61a4c0a6891f005200641ab83590ce2120c4aa9243131e11544c5935512f2042c7b4442b8b1a15ec349814d123e0d541ab83590856429c858867108f6120c4aa9243131e14f622a898b06b24b744a384d511c21fec0dc8e9905b6488a215c58d0af61a4c294814d06ae0d643d3853d21c211e429f842b0ceb15249218948885716342bd869306ae14f41ac90e108f214fc24090d11c1e135487483550a9e10742f9891f06ae0d6427192dd26aa19d448f87630856231c4a081b90e36466444d442b923e1d8c0a686a50666234c4b9842b10ba1c6a199c6a5066519d626a88e1128e1dac0dc8ce08a7b247c26a835706b219c433a849121ba11fc867853d0706176c47084e30ffe126c96e87fb1016251c426915724591e9e014801906ae0d643d3847f092e042c7bd47a78b1a15ec349802900320d5c1ac90e10902042c7c0453d86ae0d6423f8f028a5324443d385290b1a15ec349853d12ae0f9c0a6891f06aa0d5c1ac88132486153c915853f0ce20fa486447a78a7a255c1f3814d06ae0d643d388132486154493788b1004e16241148208902710e44a547a786aa0d5c5ec87a710260fa477b48138a7a255c21c814d12961e9c48880290af60064409853f25664ad408547a78a62244229fc35506ae0d6485590df08fe43b216ac6a505aa1b3229ec3e70af616241aa8357255914a61f3853f0a7a14a447b46f986b2253c96e89328c3b1d3439a414d829a18741f3857b0b120d541ab89588313042c752414d829a1e9c472414d83122444715891f11d616342bd861d0d260bec01480270b1219c429984a7029a22ac130820d203e3ffc17e9094831323ac48f83590312259441a92dd269e1be241ac4d509c6370237cc0290042009c00c835925ba24e4467833385b635520c4c51f123e23ac3b186f3066613542a4814d106a1be449e8189116622ac4b889290c46216c4278567037228ca41ac91f11d6240c253c6f3037e369a0c4c31905aa27f20a6c91f11d61d8c379833309aa0d6496e89150df225fc4be814d116625c40c4885b0c4624a4455831923c5062642788350fe2159c9188189084e129a459d31b12ae384c459491586b24b7448a891f108a2462294c51f1c5614a2475c61d12451fee44d81b911c11e9e481891f0c3a23ac0da84d50ed6261c29a856710a61fec18b82eb0f4d23ae475891092c725c498d88b291d70c7c48f81630b1a15ec30e869300520d5400c83590ce2042c83c4543a6aa25e229fc8eb0a8614fc4c348eb92de15044b2461d8c3a432c28f88eb09aa240c18b91e291d7187493d819b06b21a7499188eb06ae10e421888ec9163112421c88b090270d541ab83592156437c2408f7e8df3247c1ac89768c3b187437c835506ae204c4b4891d8c161072409c813089222da409d293087225d237cc61d0df2240c49384d523e6212441d89631026255c48e4963924e247c26a835912ca21144b392dd132224e2493c5210a46259248ec91f09aa25c44228e048df34d3430ec91d12c6187421f89752636113c45b461f88aa336a30ec91f09aa113c4b6931b0df2187430f8971124e211429088ab1c0b24ec4c8c2d5077d25de35186a51c091be64c8844f12da10fc98d8333123e13544b8884512761a9437c933311d925b648f835706b222cc42288b5087e4d54458496392ee258c4b6844f115d4d3e352893892c7247c1ab83590872258c2238981131a21149aa898892ef4c6c4b18439087e25b24b1c977088e258a7b4c4271ed14d36305835506ae10727b4c3551ef211fc7b44f7786ae0d647bd84271eed4d26220844f12ba255c4af529b8876112c4bb44df8ed6137a698c3590d4634c290fc0750ac1435e08d84f0a15316342bd85890b060d6435186a509b64b744634f8385d633424b9c35706b24a6a49dc35912764b744b94e9986b2046c08c93369a631a9499b48f186b21a8c35288f0930b188c9a7496189aa370243cd21f1205212e43c884a83b319540ec48df8742428a26ac9851d3212e469884d511be4d2426c896091bf0d541d588cc89ab135c25c8d3109aa237a74cc97d0b1a15ec2c485831d31261625d898511a93a6626784da9073169c41c419f833e1d7a574c35506b22ba474c847d092642ca7bec28f021d2ba61aa835706b23db47be8f831f1a13b423c8ae8a1371abc15f47d1915624a20ecc0d905fa09143e881d89deb0e0c1cb90d69b834d341c083ad0042006403a4ae992fe432c715909b130d0fd66e08ae887e30fd41f890a907f23bd29a6c0270052008400c890526930d541d543f187e2102c78243ad86aa0e241d6482d84920afc15e874d10593f5e0f48fd6920f109c4ae43ad875a241a86ec35506ae0d64854847f21b94cfe1aa83591f8a430c7c9cf93090243d299bc94725ba262a999d323004e0d542a69014a647) (ReplayFast.packedGroup 6 0x62010c1cf12561ff44554019a26a4d2400c8021018601cc152406380c244d40328021004e160c0f1806712be233449b822900c624940e780a303e63f2a051c027126e257c1148925039e4a4c4ae8357066a390c2cc80a2866b0d541ab84271f85028e0e7814d01461aec2d985c910be1fd440587d914d60cd2033c061054901960328067119900a63bc86e2804f0d6400c802100ea00a4010802700320a94482435981460dcc48182f106b24b740a684d5085623544628885077e238428f85212196236a215c355075e06dc0a684d500c210ac3fb87ad027e050408d8e2701f224ba215c14d22dd0dce1ac92dd029a1354481837311ba262408d89810ee60efc689851f0a4223d4715898c86e710ac05183730296481c7a191dd06661154251806900cf019c45044a3829a0d54214c4291cd1115622a88cc86e747741ac92dd029a16342bd85890b06068479f833308aa136c45088d3119a019c1b9445588aa01960348065115911560a6835506ae39a47358e6d0706241a215c903029a028c1aa83570452481c0a5819921e6053426a835506ae0efc28f92a70836249c4b4423786ae08da1b9c3731cd510a61c18e6a88331a9c30f414d829a0e041d6c02106aa006490f423798724a6a0a6c237029a2334199c35523ba0eba198c72f0c2d08de0a68237118e0b4448142379206028c357814d058e135498d833105ba08a44629207031620b446a88e1046e2322198c14d11a610fc46e42a586aa158211bc319243906c684880a283171dd4669414d85d2240a0a5c6af058502963b285668147223c1ac83570296490c052818b0372247c3b584d500520d5400c80a3021623bc4788331113621343d687e911061b443668fc509c64b744738c9103da2f82051c9110296028c95a82370e020d641ab9243031606e448f84d5029a0a946a881b112821fe4290884f11350a9626a858d005215ec00c83590d32043c12e8e53267d06c60c58879123d05360dc876b0d4a0464152414b814a062c0dc891f0ed6028c294814d09aa0d644a6894911d2052c991854d12a2148444d884d0f5a220c447813d01de2ba4271849b02fe1be425b86a50e8a1d3482c86cc814b247c3b5818b014614a40a684d5014a25344a48e4b264621344a888330296344c16d92e30df1052e0c5814d0232046c37c40a586b20d5c921891f0316029417681b1123e062c17684d512fe149c1df40a586b20d5c921891f0ed6062c26a88ab111e06c40a5897f1c4e24a46c180a5015a258a0d8c91f0ed6062c26a835524da01849b483ac831706c4051891f06aa0d5c0c585c5123a23720c5c8d5123e1dac26a818b0362028c98d9333117a392c4268883036a4c8c19880290032042c854835506b21b2c3688fc509c64b743d7418b829a2324051818b004e162493782091e86228422088d28317028c0d8932303160cc44bf852711dd0cc6290853511e5062e05181b12646247c0c5833109aa1dac44d8e4b037a228a198c91f09aa25fc26f88ee83172354198818b029a11544b94331909a220c48f876b09aa1634014857b0b12160c00c83590661062e4268883123e13542c680290af616242c1801906b2062c3b5833189b642a408592dd06621ebc366433191aa19ac17b835506b21ebc7a6418b829a25cc42684d51066247c35184a50316212441d84fb09fa176419984a309360cc41c084e309aa0d64213881701063c3a199c4d509360d541ac84e321650cc62748960836314a40148021004e0064467418981ea1eca0a5c331066e1f42051c9110a56052c24080a303120ccc215858d0af61a4c0a6802900320d5c1ac85532486204c4a5842702163de20a5c0a303120ccc215858d0af61a4c0a6835706b2434c213883481470ccc48f867111ee0d641ab814d12aa490c4c7814b0a56125c23f80290032028c0858f76814723dc1ab87a712f2262c7a18c39086224b445d80a3066e06c44708e99106d0626199852b0b1a15ec349802906aa00641ac8419085211e40c44429805200641ac90f90926042c7c54419805200641ac849108fe125c0858f84866714a4214852d09ee38ac215858d0af61a4c48f835706b214cc86c90f9084e0ccc4ab8c3926aa42bc2278419115d0cce199845512e914b61aa8357083625ba27bc429029a247c338853f12a910a6295891f0a3e10a4338847f092e238469884d506b206e474c889b109a1eb4419813d094a0b6c99b4429885616342bd8693123e13541ab8359085243d4869842709c6126c9aa8332885314b42a7842b0b1a15ec349891f0852150c22a85408853147c1aa8357084e37fc20e85f3123210a427b853d1a621dac8c887fa8a7b13543b1871b112a213c8f989028a5b14a40a6835706b219d2295c529029a0d5c1ac852d0a5619d4295842b123e0d541ac885b0ce2263c29e909d084e25e498d89571176113c4c9453d8ce2147c241853c90b716342bd869306aa0d6485d8357214a150c22a891f0a8315044ab83328a83247c2a0833392f224ec19988d28a830d5c1ac931b26aa150445a454386ae0d644ba931b12ae4d5445b8541889e42ba295c52d085616342bd86930a520d541ab83591c5614ac29f90c9214a42ec276896912ea255c20c453f82a616342bd8693123e19c46a592ed1176148490a452d885616342bd8693123e0d541ab83590a7e)) (q (ReplayFast.packedGroup 6 0x20445645718c9615c21c3c8bf1c52381c78d8d20853f0a7c1c345f793fa2cf21c3c8bf0c4600bc676838701de195467c8a4b19fa17dc78d8d068bef188c2fb802e8cab0e1c67688bf0caa3834311802f10721f5c67e812f1a0d195624b84811a124ecc67f437f83721a8c1bf42458caa0912462c2eb13bd0d361a6834f1bc1230e3a4855b0eae1b8c54e48bf807a22fc6ef8281000e34aa45fc283050e22fa460c023041522fe0038d14835344ec41281a8917b14ec2928ada9023127445d881125f9042602081088ea31d44541400585fa001245dc49d22ad22e60628d02916f2d242928b4e916b169413a9080915b378c54f8d8c8ea3131426b8c928c47188c01ec04d03d600f2311c7490ea2147c39a88ad116a188c55548b58a42156429a88b38a662c9a311c8ad0ab214ec9d240cf8ab6156406780d308d2387a261c0130046043a170c1bf09861a8c1704213815a188c10948b1977614945da48af8a6614845e148ad8a3e4f3a173ca8f18aa299c1738be69157464c54484cf194522a66588521194d229e45385330a4232ca453ccab0a4a3292276c4ed08fa3292452c8a50a6a38c2452cb090a422c12451c5870af2184a326c64b0c9a37949ec8d9e91431334725489d826e07ac6ec489b94be283418c8a0e912b1914961488f8c0618242c847318ab2050c34687750dfe1cc43af85558c0a18343fd43c1898a10fc1e044bb8972223c21f8aa1162212ec2aa8aa6911f12e454884bb099a2a4c2aa8a98910b1a3c343859090f3037c146810e8ae3169c01f847f0ae1217e9d182608d631ac409184b090bb1bfc58c44c989922c7a42dc54902aa2aba42ccc41176521062a483d3083520de0af870b25d611ac187483584be4442419c0bd0055103e0de840e8d6312bc36486b104b920c698f837c905f1bfc399482d8eaa1d1c372442b808a4be220cc42b08310b861708ad313d1006600c882e90570064993415980320562194c0190651204e00c92768ffb006492547fb8032493a3f8c01924891f9e00c92788fb300646db47d180323e2222ec01908b91af600c86bc8deb006437a47b380324ba23d7c01917dd1e9e00c928e8ec70064907471f803247ba38dc0191e191bf600c919a830f00640c346f980321bf2366c0192245186600c861880570064015459180321642365c4cf140d1a9e38985fa8d3f24c495b4697872e176a33ac1eb1ea5193e0a184f68c3f06dc7af40a381461072307c6ad09ba48ca2eccebf03d63b820cfc19d033d163627183b28b1301047be4585816a33c22c1c137275515ee32789e084a7055c129454385e238722a0c6ff1a0114fe01b88408a7b168c415452f8826183a296c6a923a513ee3b98d18865f18b419744db8032083c22a920889a30e046bc4327864e35621d6c76309a10c0624791a482ef06bc4d1411f836635fa051c4230a920f92012c11f004a4a4c2964025804a0eb44844025804a229427d811f250a028a012c0a3023e1ddc0bb860b230e1534012858b25260f9420f4219816a10ca109d1e7231a08620bbc1770392071c05191df09b623fa0bbc8e3036a07240e380a323be23f40a48213038a14b40bb8fa10602238c22a81c5002e23fc8f387f90fe61fc43ea87f5121a02d408f832b076e14bc48b869712123b0429c840708023eec7df88611f6d14be293918482ef23fc8f381770ff114b622a820f0455084e0e481c70146477c22a820f11fe08ac11684db23ce1fcc3ea821704250eb621c890c84234c4c80a40a38146115410788ff124223f43b38319037e479c3fb87f30f5a1f5408f822b04221fd4109d293121908460e383ad003207240e28455039e23ec150858f0afa162c2c2821310b21a7c16282bf022a0b1c45f88c103d205020bbc455066e07240e281cf042223ec1508913255e22fa08fc455041e08b2051c9210392071c185815311c6028c19288fe800b195400288d88147115429681cf038a07247d081c71f3a0c2c0a9830d0dde028c17d88ff122e238c168852f036605dc08f9251006e09d42d2919d243514b647d81c9038a071c186830b0e9a330a295c20f22e114a64858dbc89bf0a84271445591f2137c1148455114913f62668cd688ab23e422a84fb8882243227bc777250513c67d981eb20d1137e47c84551236243226dc8e3062e23f226ac0170afa44a2252d1691c79128e0d0822688ab02fc31a8e22885720c48fb43ad83d63fca1b9d09504ea4032051c15f01450d66317822686af00a437486af05e50d560da853b12f5094e1298312868b00643bc91c2866b131486b4333843608b2153c6d50db61d7a152c7550e8e1b8a11bc44f088e26d20d8c6ab0b7905367e2889d240a3e4a039c04300e5047e3b3871f0689028e0e481c70e160c4a033c51d0a2e1bfc2ab406580ca0c8c1908b2080cb304c1928ad880c7063c0be40198032113c453931b087e243a013c1b7246e13c2010c51f077d006603180270042006448181b1066608a40a684d5037e45bc3fb87ad0fd2019449f9239118d01960a6858d0af616242c1806509b635ec4614065829a135493a4019804200640138903075a24dc45692930452257449280ad0c46073c10c87d50fe61ff2010c02112be006411b88b88043009c4a18063029a13540d8898911ba1a9c08f92d90f521eb43f387f700420a9a00cc0c323ba) (q (ReplayFast.packedGroup 6 0xbc40c5498b8eea11d24c4c53b27d1261e315820f08aa0cf43bc87fb0099260e25c8d98930304bc0f1497f809a04bc4a981e292fb0ac402646b1a2c61ac24bccc610a46313a4bbc49308f1125e23c84971d4925d64ee899d05a627424b9c5e112e31c142c8496fa4c61ad42c8496d89d249642704969934e27746688a0892cf110462649658c56083c22a833d0c0e24324b1c1b91331258600c882c8e131c242c8495f8a022a6a4aec0e5238925662ab8ae10839255e4ab8493092a40fa4abd039092e419a4aac4911ea1123624b849521791226246848f091243224a9c6b70d6616424a7d18f129d25463ba820f08aa1b5c2b180188bd717ac026494f889227fa4a6c6d70dba01324a5c5e50b2104ae011812a929346ac02649478db21b840264943804a1be448f49418286354a49fc6550c22050c492493d8112030249dc69109cd24e630b86fb0b2124de49c89371d0d24e649b838f20f924de1c683a51cf924d63bc888512671fec372492f8caa193430b492d8bfe21d2495c91f12531d340c549278b764c3a492c90d0c21248e0e68137070e0adc32a859092430bb458344eda0de41d47ac84ed20e1247e346891d8eea1cca48dc1e310261b3401e49198876276a0c0c19b0326060248bc74d0e861b9248ac3bb22ca153a489ce5705f1203e4078450922304ac01e43318b520cc2487d02f050e3d12486c7fb01e1242e394849e9213127c2c84907a4661ba42d487fa920b204c01e49038b5a2f3a47fd1b71ac903b60cd81a101d923f641588e489a3134467b48fb9a3e2d3247cc619096d23de0ac851891eb024c01548eb889623aa479c82b0a2923c6071812a91df30cc6ce8a1491db31741698c2c91d710ec61544d189a211045c547538ea6146a3cdc79b23751df66b2877d0f291e6e9758a9a8b2700d43cd809c81ff48a42c980fe91d32cfc21d8b4291cf0e1c12e48bf917e10ec45f844b181123962f583e48a2314440cf48e18e3217ea289c51307c923766e589d68f431e842268a028f4327ac2208c80835320ac28d410381a605b401a81a90f42040a46dc08311852356213924891a705641e98092919f056c01548cd97960a1c139901c91932e545cb8b8f05c22dda463c3d30a2d22fe5fb843f17e522e60ad8157005522b604783e2912b04840764843a7463a423f5d3131bd90b7e26780f905be1dcc19087ea90733cac2f2841c9063136c113481f8436090202ec05d00b600f23f6c033080222e23ebc0cb00791ef6182803c8f63010405444798f6211e47c584911ed511e623c847b1ee91ec67048f948f4f02fc8b5475f811a00f23adc6f3063e4aa22facb93171217d45cb4757850e338a3a4c3e107be17ac28c473b807a204c05446fd8b524d2c08e86570cb2197c30846ed8d5a13743754007800e4a3232fc00711290a9e00382a6816f001c05b4655800e2f8a286c0070a1908fe003823e8c9b001c6a1464b800e3272311c0072521170e0038d848b3b001c9d34563800e4e4a2aec0071935156e0038de68ab3001c65444ff800e13fa250c0070cbd127e0038dbe88eb001c93843c7800e158a1ddc0070dd90ee60039378870f001c92f429f800e4b22072c00701c9081e00387a68357001c1034197800e498209dc007230104be00391cc823f001c42140f1800e1bf2067c00722d902a60039142814f001c39d404d800e1d7a01ec0070355003e0d983210f62047a004c007038a1c8c3948605239a1642003c00f000e0022017c56d078d0026007800906b600bc68593b9032e00f4695402f801e188c01784a11a5100be00488bf07fe0ec2007c04d03d601341dd8009001e22fc1d8400f801210041f48d1b001210041ff8623005e04bc6944009853e188c017800900862184007409f9402328422089f4801f029c0048623005e027c2088387001e02a423a80a7007a1d243ab804d0dc61b0c2e140a9801e0024311802f013e104401e875b0e92156c2ae8e011c72384424e8427009a191c31d8cc4801f0024311802f013e104401e80a91c0238e46958e111c3e0d3c213808327724d9441c8d4d019e207c01a804d001e014c1dd40a9814e00f43a4875701524ee402683b90dc61b0c24785c281530024311802f013e104445f8e1b1c063c6c68e40a780121fb414f409f814e00243a4803d0eae027c371875b0c8e01342ae80a90c7638e43618b2a8153029c0048749007a1d5c04f86e30eb6191c2ad8c0c814f002404f804d02761d6c3a48647007a15642ae80a91c5a37dc70a8e29069e192c31d80f11c0e2a7c1ee8d931a42172c24f409fa6160a7a004c6230012345c32a803d1be222fc02684a10b2e027c06180a71b910d3698a883e814f05ac04b409f8c46002402684a1013e231c6f1803d1be208bc10784f31b1a086c0f58d62813f0024311802f094203bc05388ad1bc20024026838d1a2e00dc4638de307de19542138ce5117e15642ae860b107e2eac5d887c10f921d94405879d10a2027c028804f1b0500266f088c71bc6109c1a6803d1be219346f7859d00121d6c3a4855d009a191c1c687d680130fb42e884270702013409d87bd10621f8400483c6918f0d3401e8df10c9a188c0178a9f025e36346f78d170ba6013409d849f893e219c44848c3a45200dc98a48ad807a12e446148398ab615744c18cba8faf18ec63e46558106) (ReplayFast.packedGroup 6 0x1b7c33082f106760324065806119fe1de41638025045201b403784dd07524a4c4978d3b0c8e2a2c3998f2516120ff40118ca32502107421183290fdd24be58e84dd0cc20bc494983a900de01b4357833b0192032c67f8779058e009411486430cbe1954497860909ee2d6c91e82af0a2600f4285841a96b71abc61081b100463184415928113524b84654492f8676195403082c719460ff491e82af0aea00f44978bef1ba50ff672a843907fa478c5bd4b1d8cc233fc3bc822923da3c9468386468cc30324065806119fe0b1c11482f325de47b436c86df0cc22fb45ad867700860dac214804300ea04ec3bc86470db2286e02184e122522c742bc8a1b19a7143c28290fa96b73f0433b4661804a08a497791ed0192032c030877900da01bc26e83a9252619842148d3b0c8e1ccc5ad84230a3e32a465280ef06512d6e65188751b1e3c2c09588988cc30184012864319a622743308cfd007a204c0ac8b5b16fa22bc6544cff804a12e467f83b319760bc46438cf784520734949893719ed32ee1d982f31a021d8c49b8cba99ff12e46858cfe9a0f0cec35782f11a0e1de468486e29a2b19dc0d881cd19ed342e36488589a13190c305849f2695341e3bc86e31a064584673806f224a0eaa681c65f0caa16a4391861699ff12e43bc802504520bcc9778d010c8e227467f86090c0627840d88be299ff1de401284b91a0233fc3234d018c4a189c4c74cff85e612e43bc80250c861d8c44e931d17c64aac42c4cfd833223c4325829899f307ac7d94cf796ee2cc459f8a2d17160b74678c1b70fea46341a14ced99122e22672d14720b9338e01b834c99c333845c282e91475338617582ef1455337659a87f5175d2fb65bb8b5517da28b266dc04125311ff63fe86ab0315334e97785bc971b1894313888510592d266cd8aba83bf07340ef85f7826e04ba293cb491566149c2fb47638eee1d8c79e40298eee00a43b1c52d0c8e1aac3b14175972e28b45bb8abb02ea2e32661c3bf16ed32ee5cb8a2d16ee4b045c64cb3945e2e945bc92c117352d6e1df93d5115e2fb45ad4cb183d23f32439cb8514562e1c4398b7c9957104c9a24ca993fa32945158b7d01ea2ae2652c9fd16fe28ac9f48b8686ff2a745bf8b8506fe28aa651ca2f173a046c650ca2f0c3e2de264dcc9b077e327621c8b7a9937478c5bc4c9397b23bda647c953198d320657482f6903341f47f98819210531f673e8e7f10323972639cfa303d640aa577c0250306061402088128ea706743a948bd9d0a07cc84946f79d5a422c45e8c0a835b077402e81ad0972077c2c0801d039a0b1c17b84dd238a145c37b8af115dd040e23e81028a27160401282410a261c341e9803d235a0ad418545138d9a144c01e40999dca026483b450b8b021c34285802b02ae46b2636c19901261b32630c1990e1a19941624c55811e2442626c8130c95310601281c10dea4f840be4c3f84920c2a619c46b02992f8e36b8be2985b399c0f9902a9857181c30086450ff624cc391865e985316a43494be189c60eaa276cdd3114a13b424b8be08e1b05740ad870c98430cec366802b007a039c1624c0da5264e0a2b8cee51de215c477546618c0e18043228643004a243437c876305ee0134330865705252fc62d48bc297df05644564bd1a1e62a745414bcd80464e0a1f4c3e91e1129be14c921904c129b616b8c20941f37742a148b39ce607cc831480d94de29b453a880d141d1bde1a187f9109e0efc96d8773179a1bdc72588b2979b1fcc3ea87f70fd22f449728c290fea2f325e8cbd10fea32ea07ec59901fa17225f6c1190c3d2f8e32a888487d710141f583fd1de52f8662788ab077d2f3e053810a9797133c63549118276244258dc1cf0fe9229658d88a49787127c34948df91be3bd484f838d217d237e1ca838b11bd2ed62ac8fd30b212ece1ca915c97571ad42de4b959f4a07ac81d4b4383ce3f8a593c3fd08023b7a58fc11b0c3d2c662d5836c8427073c1094b098fb200ac07286bc960b154c80a474b867200f2214c74b0eba191a1d2c429074a0e6481d4af38e8a4e62574c2c3187e0b121f6c3ed1e1102662cd80370b92493404c4ae182860be256dc6e525ea1baa569c2af05ed2b3613182ce94b733ac52d4aab8aea16043494aa787ca14242114aa1811e05641f24a9f953e436c1d28e9c953f0e341c78eae95270ffc66e91a09033109c2288819196d2a461f39138901f0124213880e951f1774043842726560122544c6c915392a0e1df8be694d7109c9b2881908a1297e6478e2e94971abc1788bec91cf0ce418288e6944302340154a15860e251a49dc2f91275283619d81290f7a457a504c1290d7209241624a0791362882501c7770e65280624f8387053127fe30086070df22642170cc6d18ea2fc462182e118e527d60228fc893d3254c16247098be21642368c7690da11a6624f869886270c4c382870892e312247ca40cf86720134067897093c31fec37149dd87d23c1a4ebc6550c21274690886e50d5e07924d3c39d02821eb4426915b15e5239e01e80e311cd268e32a870c933b107421183d10aa526662d48acd0c210c9e26283269327183430289528b17162c2be86108257006c09548cf894247123a4c05d03b90fde3a483f684a7094c467499192a601324c7c2a512622214179498d8d5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2afa289cc310a250626163916f0fe61f540d183bf0a3e059c35680290ef2026401282290196032455692930312339c47484290c8e199421148e999ce147c01286430c161824979901510ae278c47482f125de15cc5d585350a66223c2318aca94072d9c8b28b489037206c516492f972e0c9455d4167805213840b3481b887628c20b3c1a300520b1c04c8229125e4a4c6188b8b19862ddc5988a2d171e147c8b781bf02361fdc3fc87ad10360cd40a2816701de2abc55d49d186460c84565492f80c24a4c2c98b770f1b10ec5bd4593a2de1fdc3d68593087628c496b8ba88b2728b496b8b8e834700a40d184b901aa37748d445138d922e2c5988b1b16a9068e25c80d5004a08a40c4d2ab23521b240d1859281ab0cac26084d7146900a601480d509ba0eca06ac0290a260b1c114878d0dbe03545158b2f16fe2df40dc811b075e4a4c5bd81891a76280c5c380d719ae2cf442482f10faa2c6c5a9418984522cbc9498b7b015a0cdc0dc8b7d058e190c3c5918b1572251c68981890eca2e0437f8b868e3b10e45bc40d5858e45bc3fc884f0a260efc28f81bf0ee61e3436f8099004a1c7439c80d48e3b0b1c8b787f9109e0efc28f81bf0ee61de404c892f0e3a1982497c2c711930efc28f889d804a1bd23c6c02907651e2e0c78c408ec7046c0dc8d1301ea1cf43c540d58dea1982014c513004a08a401484dd1b8e03543648593a5de34045d58592805301b406580610a261de41638099045200a436f92930ec628ac5978b7f16f62df40dc8337023602b496c87a90f5a1f543c6884d042e051417f8cd703ee2d948df8b868ec71dcc8b781bf077e1fe428f884f15de198439c871d8e6a1bfc30588a48053032406580610a260b1c04c822901aa4a4c0148a2b165e2dfc5bd81b9066e046c05692d90f521f543c687f5042e051417f81cf03ee00f45b28b5305560c2a014c06d01961de404c877322de06fc1df80290ff2147c3a78643109e2bbc39b8660805301b40658099004a1dcc8b781bf077e1fe428f884f15de00a235ec11b02de2b0a014c7790c8e0354330876309ee18043038029030e340a330c51f25c220dc8ba8e4b19ae2b2a2c9c77905e634045f186468a27144c51584cf16f9144e25c82c7045245bc3f987d510b2144c26792930d9215ce5998ba71a4e1fd2289c22914464a4c36483fd94622c6c51340d1a24e39ea04cc3fd01a202646708ed70452030c81585132042010c0d692ef19d60ea43648a9d204d144e1cb8401007216642ed88090f3e026c6b280831fca0904811409981320ff6068838a813302643bc80d1004a08a42a281ad039a0164792923d25de2744949864708ea1aac33585f318561bbc56d867716ee2cc45c58b970fea1d9c38e409981a202641c5cc2d025f07c40f78e868133034430783810ef21aec01282290c72030c06580c900da01bc2a281ad039a3c9491e92ef13a2160c94986470afe16c4355812f0aba30ac681890715b600ac37e851307ce106c25c807b0e1a098c28f803d056a0a440778351194a058c04c81f11dde169c04b400d807200320d6cc7303e2079c7de40d1835a03441638572853b2a2417b41ad81a206b41d98c87113a090e56982f705f20ac41d7818f09c64b74121829d06ca0d9c327838b078e4cec98b911687170094114910b03c2191c2c0938f222e4cec8d785490de90a76114829d00220f1c89c933b0b5a445a14ed10b03c2191c2ba8581271e44e402291168487190c32285ab1882090c1b3864f26762f0c88b42438c8a4f7c68191168427020446140d181a2084c0d684e8842703441d4806f00da0e040d682f904c60bdc19d92930192032c0128229042648f45698581007a0564271866125b9084e25c8e550b4e0de401f87c9100e0ff41af40d1a52606b411480c304860b1c10986c9155242348f68eed20f6339c7928d0505520e341f384f71ec2402c5bb8cc311922e5c0688cd10a66164a109d2ef04260e2c8f642438192032c0d6802500da01bc17b82f9053a0cec3648263153a42348f68eed107e2b4c15487c1007a402c3ef81590486156c842466181ca11b21c5c3a1071641f22e0cb9717220cac2928cc284272ddc5988b5504262e2a195ca2d098a2e3a0d6c2c7065606b42b9cc87045207349498937171628b45bb8cf1166106b62e086df065633fc3bc82c7004a08a426e81ad05e60cec2b98d3b22c2191c3998c87055e0aa488583af00220074087866106ca1af4234885b1033069c3f7cb3d169e33445594661803600446c791390af200740c78d33078e32e445288bc8ae70cac2e081ad05e60cec26e83810db233fc3bc82c7045218e406186430cbe195494983af0b56063c620857307ce13dc209841719524b8441b925518fa07cc40c45738c2e1bfc4528c9a835b009411482f1190e15cc0ee9293075e15d42c080112272193c1a281dd00220ebc0e6813710c21bd445e8413031e06b22e0c32b19fe0094741908d076632ec0f682f119ee3ee2195ccff0ef20b1c06580c90cc20cec3578b1d0fde0cac8b0864719ce1704332c04300ea286c09d45c18cee108c28f8cc286571fbc58e866105e233fc16382290c860cac91e85c125263452195c64306760cac357865f155a018401281b1111e199416281150d9a010c33b8a2d0c3e2dda195caad181a0cac67347ef963a) (ReplayFast.packedGroup 6 0x1b2406a40d785d20b4451340af8996359a056c2dd05d62d3204cc317267901a61928ab280cb06fc0bb4029805201940d1402980d20194014881519c202b2034c069073a0194014881519c202641148719027a0d2c1df87f70fe6220c3ea9293114a02ba034c065005220546708069015b4a4c1df851f250e339a034c065005220546708719077e147c06b402980ca00a404c80250ef2045c056839d033e0ba43b9813d0d5a4a4c37584b9077e05d4034843b253e05bc55f413d833e0ba48b787f9109e1e3409e851300d22e5c8ad8aba827b131c19541178ef2045c37286850d161c7c2a28c2b0c8d045e3ac8c2b15e502b63bc8065013202b417482dd05a20c645128a271b22292a056c0ad077e147c3b980d79bf24bb488d819d0d7902b60328029097248cc35680d480cb00a411480ad19c201945c28a2b165e13640dc80d7157205245c3816512f6045c4249293027a1f543fa8b7a82cb147c29c8194822f08a4597811711d1052626c8229165e02645ed8355063e059459e884d16ca2dfc3f48cdf027a32445a940d780ca28ac0dc80ad170a1dac26c8229165e00a406b8b8725262dec0c4813d0fea1f7442781490acd06569438b788313019401480ad01ae2e1c9498b7b04522cbc08b81498a3e4a1c38e411794562dfc08d81b9170a1364670897b06fe213442487ad0faa05040f687f481af28ac0dc8b850ed613641148b2f004a035c9498b7b027a1fd43ee884f022e159a09ec1cd039e1a445a940d7945606e45c28ce116fe1a8c2c94065815a3384014809901ae06fc8b783bf02921fdc28f87ad00ca4a4c0c49287032a04f4190853903ee2d0209ec19502de14e409e811916ad07de19d8777013200940a1864f0c8e27fc35b8d2d032a14e470c4195957e10e455e41898132282c0a283210c9e2892032cce122de1fcc3ea87f9109e1fdc44187ad077e147c0df8773013208a40cf81f70f1a4a4c05792e103120654032885719f502be0578217166e2ec458d8b62842f0c9438b82d5156907de3b9833502de2b24565871725a9062604c82290cc24a4c0c48cdf1345062605788a10ae5052667088c8828b28bc21c8a3081af338411484b9153a1b24949916f0fe61f5405784d907fa288a057cb3516c2073c66e40ad80520094114860f015e28ac4808b2f16fe06e4262811b01ae02b455c8145170e090c5be8b3d00f2117c68987630d963d4c69a873d0b661ea461584bf25261f547aa845716f6085c21c8595238d05163b28d1316f9035e3078b7f098a06e43bc82d705c62d4c59e833b0d5e2e344c6804d0dca191c5be8b870dde19ac2f9853319ae1d9442540ad8c1e2dfc08d84c5037208a459783370132009406b929304862df45bd8b3d015a1b2c07c87b50f521f5410b81f705fe49bc5b240d7970e183c5bf811b098a06e43bc802516fa335c06b884d167a1eb45c681410c8e01843c583ae815f00a404c8025015e05240a28189048601e43bc83bf0a3e4b2c0508d35185649f2121c7fd125506261ce860f02ef1dcc8b783bf0ff2213c33041498ef20ba416e82d1067e0d045128a27171a1abc4c6864708ea28cc3728a3d0be61bbc2998cd70cd6212a0a2c0af1191045e28f86f4815f00a43078858805300a41218b8502922ddc2e38a2b00d2205417b833b05f20b1c3b581b911122dfc35c8129015e2ae40bb8b870c9e0622057cb8516ee0b1c01280af022e2e1c327929319e502be0e0803d019202ba08bc0690372171c3b58889028a05545c08525014a194c42688490d421eb4441883b25b204fc1d686cf2346045c9b04149848628ac0148b8505ee0be416386c1157205245bf86b9025224140bbc229165e28ac5c2809902ee0c7c4248b650faa2ba40e687f511d105260dc876b04522cbc19b833b004a046c3518165170e1ddc0a1864713fe1adc94983bb009a2dec5b286ef029226120b2c11b037208a45978337013205dc4c4885302ca1ee405688e9a5262dea360c243145600a417c88e916fe1b04482cb870c9e4a4c64e8b788d832e1435181b9058e164e3608b7c863328f418c8a28848700a412182f70b26229627486c88d7b070403080c9007a05541df851f27aa0614077929e848700a42c988e905ee1ae419d82f9058e026412187770286193c1dd804d16e61af437f84d9114a0efa121c0290b2623a41ce82f702521ae419d82c701321c641a587f9109e24141d9824315d2268e8ba8b731143228427e8aca920b0bdc482812906760b1c01280cb019201b4037803d02b24b841df490589721b22474c2f702520cec17c8025038202bc40dc1c1019201b403789048f1b2b0c1928bbe815f37740c780cd02fa0f1c0578105020e00aa38cc76d0ece2f222c9c029153a0be416380990b2645bc1df87190fee147c27387ad252630c440d8b8f1bf20cd40b78aba8e330b1c01482f90b26163235ecddb141519966a381f31fad164e54e8099004a018494983bf0b26147c37a85131462067c21c864f145d144e8b787f70f5a0efc3b9929f0d7a4b621c8c0590361067e51e83251415059e0ce819f02a6268a014c02902ce068e5bb92930f1906262228b7882cf059c35681a300521de41638099045245bc1df87f30a3e1f540c492930a261b7c6fc92cb0cca190c1c8817508762a7c38c8bb08ccb147c3238a030ac201a421d8fc92716)) (q (ReplayFast.packedGroup 6 0x21ec1794bbf845647c411a4bb5868a08d22c4c06f0652029c2c449d18aa6274469949c1805208b24cbc9c1132e0efa5d6c10f06512b660d38ad290f7029c07182988de708b429689d683672fac5ef8c1315b20fd4379853b03650d7643d880706ba395238dc0e30e350fa620083e8975329145fe84c515052e9e4e28be7148a37445fe4a8793de309c5438c4f1156046492344f3a19a42b47fb84f31ee12e5e5cb8ef702de3ada57ac9df15e92e5e0b8816b1edd25ee4bd81ca9723485c583929f14252e3e394872313210ab615580e3055a00f4015865518c201325bec2a9222e16a45be8dc500112df63bd89d696f3499c21b4195832a21d488a4a218556038c510803c96ef11045bd4b7583324d8a3c6c6450b5228046818bc30d6e1e325b1c43b17590ef621893130c5a0ef2407c63b101d01960328b7c96c31a3c3904b5ba58a09825aad33109c52d2621c8bac8c9f00ac071c0e30c9d2d1e4418614966f00a44ee8614966b2eac37c447d8f6611e631385bc86ab0d5423c849508f9233635786e283db07b44664b3185de46d2597cf5304e6401a4e5c5a90caa1c8c3084997932e13144e54a4d949a131460a4b1f83ae06c23c0ca5d163d14462f383dc83a31e042c381d0869714441a54a7b94f6320c2628aa6964f2cf41748a24963f29141748be68e97369432e80e701c61d2c12d4b1d969a171c2e28bf6961b179c1f142dd85c60b745154a5185c60b741658a5095fb1dd43724a9797d60ba452440f394f62fd40798afc8bd714bc58683768bcf179c2f54a7fa7620f92340c44b18d50d0e472868108e904fe62488bf07ca216c1ce8b1506420d0c3fb87ad027e232e53f88cb08762a5a09fc0f3027d2c6e22e9312961b16b494a4b09877e2faa234c50108d12bb62e988fe93e7463c4f98441193d256e50f895a95a72fe421f8c00956b301c227843f138d2ac609f81b91ab52abe21c8c08954f322c6238c8317ea29ec1918b1e953f301421f8c1094e3262c1794a6d88ea2602296c52d0f5e067a4bbc9771711299e54282f294bb0b8c5174a558bda17a44a64a4b88ea0bca51ec2e31465266e4cd844f151928ee19d86af0ca928d6600844f138928c630a877511061b8a516d1f5176928a64d1824092f700fc4bd4a278eea24ca497c92f16ed288e3ba873493230cec4c848f5902623d250ec2e905a22972367d2bf0d9d286e6678a9c942f025c7824a0387c20f7c2c3885e93fb3c4c0b58f8c93c74cec96e49dd8286193225ed1830979152e2a5818493b3185419d89271106445a4e8c507083926e65c182e9147120e62bf85770b0e20e2137c4e322be09bc96e49b596ea318a4d3cd5d13474afc2ff40d781ae2d4c16b8a2a892f17b424b820a9313333c4884985943a2ac4538497b806e00ec75b438582a60e1248fd20b123d25de2258ba092e31d343a186e292df35bc5dd4237846e2e824b3d26726fe35724b2c7550e9e19a422e495f92b2108a4a0c3bf170512f65c18bc5147212f45de492d883a257c2114905887e30da1c8c02500e20e442c8490193de113c6534301860246547b348e9899e281a0cfc775033d236e1e08a3291a30f0450b48c9831637d2463c6dd17c522962bc86109143117421a488f8b56104c1b6488984920c3c3a68ae8910716a439486550c25215e01a834c90a7187c4d38c64897b1db425e47fd802a475a3facba10b8a2e8a3f9c7f3050209b47a047f3a01e09cc7b147d1a3d61f423f8cbfd023629123f6cb47098a28923f4c9b908822e9a3eec283224d1f560d093970f651f466d5804100e2194c4688a848f9f0e643f640098c1a0022264c5950f9d12f617684c886530094194448f836e12f20d1c74503451236247848c8f7318044b2470580522502128c70504a11ed60da915a82bb057446347b3804a223a3d4c501082215dc1f180230f4715e4236478d8c0e180401285908bef07342fb478b805208aa25ec4bd248100362cc800c8ee700943e8476392ce27623adc9b508822e6239ec71f0b791cde7fe90d51faa2a3c871471d9dba0fbc8254717849a0a421ecc3d920751bd614082831ead1bae46687ee8d9f0f9c49646cb8486409a245c4850915122636584890f451b2e85e90c3092a3db21fec02507f9122e24589708d832a9c20e45939832164a1f5ca8518410cfe1f5833e88fb11f44bb90ba8d7b006c0f046a185d60ba454c46618cce323489646539a9e1fc2289cb270a26101476c464f81ce00f2128c2510619164e53382d114a915ce01287b28ad31de437245259cd2103473b437f987a0dfa289cb272071132e5368a74868f093c18541b383661d9c1a344bfa11a07cc7414497860e0a6222bc4a111e50ff638f8708875b0fec46d4341868227f21c2c08d04190dfe61a8aeb063e315a1aacea5092e47fc23c4341a59a0d0202fc61900bd0d2e072823e868337a4299853516190cfe6498bd913b90cde62f8c5914d22bb43b2926c866b2ae43ad8b6486331ab457242ff99d228ec6bb8b8485ab25bc026424384521fba034cb4f00d22cf2114c9d11a722e1a10bca2b147a334450541f78eee1cda0f6c569070a3cea0d1c1c50e9a254c08f419f8ff62784391804c832b023c1ef418980ba07820bbc65b0531059e5d18b79174a3e0c55e416593fa21ca0a4c10b222d04f60cf8a2a822f05540b340d58972) (ReplayFast.packedGroup 6 0x69c030841d07520ddc4b886e3061e1d8454f813923da0fd40b4926d148104e654f8cad099e10fc5234097816e00940c6806f00da032c06480c30702098c43d802b00f60234048803d028a04e417b8129055e058c2718a9d149e025a09cc145113a01bc03680cb065203bc05b8025019221ec015808d007a0454048843100f6098c0c6802901860e04163806105e233f426e86ad107a270410d81490dc61d8409c415796d22e944d58cb28293058c1f3854d0ca219240a4815682732c1c50981b7251204e204bc0970b42230c50b8f151dfa203c7644157812e230c7778ee91d82203c7734149812e168446181491d9a3bfc78f8f09069e16dc38a8828829318ec0f58ec71d8a3b4421387151999025e04b8ecf03d63c7204bc037012e0d342d29108828b032c06480b700de01b401482ad004a21ec015808d007a0bc467e84dd107a08b40ff9319201102de037806d0196032405b8329014e043c0c680c9004a01b403780b71026032c19480a70056024c40d889d005208b4144814905ee0acc09482af08d2089c3a786690f5e316c44e806f00da032c19480ef005208b495f82c700c205140d94149804a01b403780b71026032c19480c9014e00ac049889d005208b495f82f117b215c42f5883d0a020f740a2c411075502de014818d045a00940a282f905e61abc05b87750e661d3c1bb87d907522a2a05bc14505f20bcc06480cb0f6200a40c6822d004a01bc03682c7029212e41d484dd02ae00ac0b3824d016e0aac40c424d8aae0094636809310ea22640ad837f0ab613b20b3c42311a6154a0a4c1450192032c3d882f300520634116802500de01b416380610d92055c01581670292216452782431945052616380b70556069c0a441578f62038c0728121034e22541b082a302ae35cc3f6852682cf0bcc17c80250056234c2a9841f016e0a9427d41498fda1baa0a2c029045a01bc06580c910f6051417b8167028605241134167828a0bdc03780250192032c43d8029031a08b40b383a90b5e042c88b8299044e09343d7416780de01b4012802b005208b406580c904aa0bdc364822d257e0b1c0308167016e0aac14c80ef0365059e14e8a4f02cd095617b80250216445c14c8227055609343d780b706ca10720a2c0c9019621ec0c6806f05e2051448f9008828b0324065887b0052063411692bf00de01b40a283a909ba15c443a810b083a326414c8d3308d60d520a2c2f10192032c43d8029031a08b495f806f00da09540858299028a1ab45d4885f199d0516178802510f600ac163806112222f640ad814510b22d74527837f194117ae2bf91d106b10956012887b0056042c14c88d31d22154c41e8bd9083d06360c6806f00da032c0648029004a0ca444e881b1026029c9f0802b0bd60ccc2f2822d043e07fc12a82f705f20acc59b89dd108233243bd894884ab029c012825509ba4a04178864a8bd701bc0368025019603240c68329014e00ac44e93e11026206c049841507564a042b882f705662cda2b8c4dd17b113ee1578226831b01bc03680cb019200a41638025031a0ccc2f2822d257e087c156825503620ea426e86d9128e24942bc895d09f617fc30a864d0e021bfc1238023011a0d4448884ed06aa0bc45b644fb8192032c15686d9097200941638a790c1a0bcc03c8a2110310ab601282f705f2288443d900884ab0eac0d885ab12490636012806f00da032c064818d05ee0be443d802b04aa04a496e89e311323a4414c425580de0324065818d05f221ec17b80290216445c12a82ad06bb00a430a433787560c062d5872084ab01bc06480cb031a0be443d82f70216445c18084e304a90c0601482ad828638ca12ac3e7019201bc03680250196063417c887b00560bdc0858299055600f40478431113211ac124911700520e041638bc909f60cda129c3bf120906ce5c88b070ed61dc465a418d804a17cc037806d01960324014838104aa0ea42d58971054a10d4156886122720f9c209818d05e61ec423a898b18da1d8401e81590ab6094c17982c700c20cdc15481a703660d7418086f686bb0fd40b4926d10190cde014833723da32b472c919511a2157c76581eb2125063612a85ab00de00a4064802507520ab4152806d01960bc443d802b0216244414c815b0b3a09843ba818c866f0e740148061159e0d7439b843f25b60cdc612929f0ff205bc4278b1719ae2c3a1aec8db232a23a429a8a72855b1ab48d487410bd637ca12ac02500de01b406580c900520e044e082550c2a228c3ba83ab09ba1b642b8895d0caa1cd4309874f0aea089c8e882af05520bc439d81a706aa2d1212ac9c1257e1aec012806f00da032c064802907020b1c03083e7075612e426e86e10db229e41798079055a1c3c30687d90e9e42243d782550e6a192428f85471c160d74793867b20f2375472a467b9ae62b74515845f0ede2ac21aecb6d1cb239542d3835d0cf51f6658f80f0855b0bcc01289d7179215e420d895d06aa2a7c0d382ab05520ab405b87d894f30094178887b17b229e4015841b113227742a94ba9907a1b2499d866705320bca2b8c02500520b1c28f855713ba1544387864d05e601e49d18159211200f463682ab0a02069c5d48bdb0ae2100472a4bdb888e2b725ecc02505e221ec62a802a9793009420a855302b2024c01e802b0d9a))) (q (q (ReplayFast.packedGroup 6 0x506211851f058e01844af8553229605342848a7b007a050415581ec82832c2426b8a48827334bc042c3bf188d01962f982c700c2237c5538c8b17ea311c64283230abe1594928402180420194014822b010a0bdc17c828b028204e40108065005208ac04282f705f20a2c0a083ab005208ac95f87fd1b560ea48f8877709c64b7432d931708da15dc9bf814507c221d40ab41458146257a0a0c02100ca00a4115808515ee0be417b862b0b52191424f878d0c56009430187b312a6075c2de413980862bcc542807080cb008411a80c9019601b4037806505ee0be457b828b0b1204e41168333054208fc1d585ad028a16b4012814104c601bc54880611512059a0a2c0250fc607fc0a24167a37606340b384bc847f019417b802105f20a2c09c833309bd065656785c513bd06368818f151e3643920b3c0c30c76439c78b8f910106215a0a2c95307d505062d485e519921c145c74139846a032401080cb00da01942c4802505f20a2c17b806f058e01840a0822d257e059c364829d028a089c71b874f02861b34636830d097a47b42238c4502720f4c9704145846a008403281410192032c036806f05ee0be40128589045a4afc0b3829d0d920a2c06182c72112075c157803d075605642d691390b5a0e7401282630cd601841f3818d17d210442e58587227e051434984bd0e1e0654847922f1dd906565b991750b8a222c578418d883e154c34487250e11059e14583a909be0ac4157803d02b2065420e842317d2023c2f3872b16090506010806515ee0be417b823500da03242d4822d0e0a089c1588b7d13b10196032822c8273094c567406580421b7c1d585ad0dba1b5c107845500ca295410f83330b7a2422032c0210dbe0eac2d68235041e115403680cb01920b1c0328359044e1d3c31987af131e254444288050b12216412191ec80cb008436f86d70dba0eac2d68235041e115403681cd2112160c03282f30fb21a6a032c0210dba08d4065806d211207342c18a6d0dbe1b5c1d585ad041e115404b92bf00de032433582c700c21a3414582f116c216242f591d100ca008c469870d131101961ce874110b2085c5ae81410f5a1fdc4268139083e0f949bf8065211a059c31d908e80cb460c0328c2519ae2e1a09cc51f0a1625041858c25066a2e1a04bc6550de5021636f86d70756010c2d68071010a1a1c32e8a66810b01c402c87fd09b600943d7894d044e17b41c84021812e008417c8085031a1de45df408580420be417981390d5e025c6d58025031a0d5c321865f09720ea4042822b257e2c7c9c1860911f9021622d82f905e61abc32f86430ef21ff4163822b163e1ee411f933504aa021419f851f0892265a12ad1c5034e097c8a88915030a08a4276423f88361ecc28f8387034e045e1df8b3c810b1fc45d34021812e045c15682f70d924b741d4823f046a08ac95f8dab00420f9c43a80850499008611592bf0ffa36ac0108a7f0a02108c3ad402185ee1b245df877704564afc35c87d1097204a4163841d0ec6008488b818515d20dfc1a0424d9c2e095211fc117055a0bdc35c818d0cbe4b7404b87fd0c8a1b24321823f0a1a10bc28183a9049a0cfc3ad42ad822e025c6e382348547112421c89da84ab3bec86384071ded05a632391611b1d045e0c6825515e6045c17b80970fa205a402183a900e201645428a9d08d6084a12ac097022e0634115864305ee1ff46d58025049a05a402185ab00e2136c02c82270bca082c6478616849b191432182f71b56009430486030f16254c4c887d1092e445c11385bd0fa9084e8f6821303d6441487891031e2a227c7c742139fb63f3c7ec8f29113e3b220b4cbe1022f025c109818d0ef2045c1158bbf0c561ee40d891eb0531045e0c68779042605a404b87fd1b560b1c1158bbf266a4afc3159383066e471425c83a90db20a648ec8007022e145c19f822b257e1d8c45383be84270bc404b87fd0426247c905818d0c02181c4c3822a842706340b4821307520cdc9cd4213812e0bc40b48289031a11ac10987791b560b1c1aa83ab150e12e41158bbf257e4e0c0c280651ba5084e3fe8dab26ee155c2a7817d032645ac10985ff1405084e9b992430e0609820d9c60b046905a604b81690366010c1d48071054a01640d882350ef24e6c1c387b2836706cc0b482f1012e1ff46d5818d0ef208ac95f862b0b3a20dc80a41b3812e084c0d98234842705a414483e705e21aec13180970ffa36ac012838107561b8436c82350c7208ac5df820f0c56105432f86090b3a125c06785b1224e13cc0fac59b0b9249744bd416982d2025c6d58025053247a40c6877903ea0ea41b2939b0c0627820fad2c7004a0eac211901508361b6432f8609106e46ec11580bb105505a604b816883670ea420b939a831b025c11a416985324764003c04102f605e4003416790a626120a4c6ad02861dd4910804c828b3c4c7fe821321fd04e626e86c8824307d42e287cd110e1b4205bccad078212ea04bc06f00da032c0648025016e025c17c82f30d5e28840a2803d0d9a024404b82f300de009406580c900da02dc17c86af1442051401e8121175a04e20a2c199058a086c8aa923c827301b405b80c9019601bc012809705e628843d881a708620be4357818d00520b1c01e8129055e04e456988750752293c2238a4c8273) (ReplayFast.packedGroup 6 0x2ffa330c7450cc119ee17b914b1539198e9d18e91061a0c2c3318c8c8cef055428b466985124eea26fc4df05ed19863a6875505a90dce74893a322590a0e1b9828304da407a312c74d0eaa1d6416a45f58bc622b22cec8432631147628e8a3482ef3a440bb846c8a3b111c3df44bd8d42317417784bc8a0f141c2fc44639b5e47f47c3847f1ee10c1e2f68307118216721cfc82b0a3909fe2208afa84d70e7c231859084d309a413f826b1e7109a67b382692021171e98c870b1d21171629a83be86c32314279408981121d7a0cbc19706c1170600a88ce8b7b12a428643bb8b120eea2dbd1c51e9916be06a8c2a8b130094312862712c102963b2884b014915c64cf8441157d15960128b8d256d156e3ce809c8a5b174c26d452792ae3d1c4aa8f568a4b149471f450b89d202ba283d17306bd0afe15f82bd12a606842f18c6c89f7068463644f3888230da276c9b1137a0bb44ca428591e21ef2138c271050a3cda26dc5a1265a072a265ce79050e391a25ec6a114d1099e13e82671cc912ee1498d7d05350a8e1518762896713345a640c18182029a09cc4b309b204e2259c89b140e29d418b8a628273277c09c4497a09a1b0c828448b943a132a234c5f703110656594819488bb16b498b41d583aa0192056c0ad18960b945f2423f847e38fa1fac67d005508fe0f98ee0815f08fc1d980ae87d7449c81d429d97720a7491943c193720ba44f6439d992e28e2187c30f13790e464f68b82870f254c16140bf8c6a02fc1134361a4b616421abc21b00c90d362598a9c8697086c4b5434380224a921a0c953057d0cde03282350166089a19ad2bf045d0c7e2cc859f20d10c3e2208bae85bb0194165c1c101660332159c20100c90abe0ab934a855b089c11742a5843e362a150ca51054229041688a3e85430ba416b8bd4853b1ab442c425f88ba086212ac7af00c9094e59191a8847f08fc672421384260b2c1718a52848700a44e1423f83de07c4754422d816633d2115c0e70621084e5eb82d7148507b63bc8234832b409c1419060831b23ec58e905c82eb038c12f416785ba2c9a0b0c45d085d053695b8234828b0ccc6634141959e06542e2813995ea30ec18f8c668003000406ac33d00cb270411540218d5e04e2007c48b091100060108077019618dc556867f058e0194021836f06d63f240158ceb0aee15e42d6813b00020bdc17c8263001e1b2455491c5028203541094141955201dc014822d257e050466d8212828301dc01481550b8231fc5f485c70289003e27282a125ba334c7484001804201dc0658aad0cfe18dc0328043005604ec1b785ad0aee00a411692bf1f920dac000877510ba2fa420f854d26ce0582000c02100ee032c556867f0c6e0194021802b0276015c1b785ad0af215dc6758029045a4afc7e480c901860b1c0a086af05e20b14940825f060a0c249d192c5044e2fa415284b904861fbc6b8800108be02845058a33001e28da000cf5d1ec63d6c75a800111a90506010807701962ab433f863700ca010c015813b06de16b42bb8ceb005208b406482f302820a944b8822704160c144fd8cdb05310506010807701962ab433f863700ca010c015813b00ae0dbc2bc836b0db2050425b8cd308d9050601084e080cb008403284e900ee00a411692bf11be0e4a08ec50f08d9035603b80cb0c6e2ab433f820719b605e439c409782524b7401e846d0a0a143c20d4065804201dc014822d0c6e2ab433f8065012e0bcc94086df0dba035436b92bf0d92237c9948c771a7a0474342868b02731ebc3ec411d858e04742fa80a302cd03562d48a3b0a5a1bf204bc02100ee019436f86dd0dae00a41168aad0cfe1a3c147868d0d0e025c3d7894d00524afc06a8d33049a256a06ac423083a141c4724065804218dc09c928105e601dc014822d155a019406a92bf0eea1ccc41786fb0e020d0c12f841d10ea2b6206ac065004218dc09c82f300ee00a411680cb01922ab406a413f967e112c5a540d5a50200a403092bf01aa1b3c4ad8423083a24b454d92dd0a9213840a040d5a57e03546738029058e10740a68359027d0536154814c80cb04e4179802100ee00a411680cb019201943ba86af06ee138409492dd007a19841a582230589019601080770052055c30a863702724a041168aad257e0194582818d02ea091a0c6d3a304be05360d388be80cb0bcc31b928100ee061442d865125ba13840a68064827306340108077005208b40658637155a19fc09c8299040e336c0bc8423049a4afc4ad4139831a0bc40108077005218dc144891f027234cc12689768273008403b8029045a0bc40c68aad0c6e03240658289123e07b4211895913a210742a98509122208fc356851f133a0f9c131867f058e12bc25c86e1151604e42b185910cee35042259182847f1ab41118947095d07b690c8a6f135206142c085871a66474410586c10c6a089a0c6c02100ee00a4116818d05e201dc06580c90c6e2ab433f814303da0a641038d0519b6089c0a9824683db1dd4905859d023e013411386ad060a24420c6c02100ee00a411680cb0c6e2ab433f8615031a0a641038cdb02aa05e495f9014831b008403b802902ae0bc40658637155a0a24537826102eb185411682c7257e2c1438593a3043e251c46f8167815e05d20abc5871149051627488150319)) (q (ReplayFast.packedGroup 6 0x267a1a3c995157a0f2c56283cd11c60d9c2098ac10f7a007421a9313257e1efc67a899f089e2b1c95b84f715922b2c3788ab9081e129c0348347156d265e014899f089a26545058abb075600a42b8862915762af425c842f07962b144cb8ac309ba2b2456082ef0a420efc55c49978052267c25c811b248e2ae24cac44708922b1c4c7c029133d10b60148c49119631fc58a88bf0ed610b24c4c5e31b0126165888985099a33024c2ccc1087e133c54c497d80522ebc21f8bc492f700a445649798052284c1748b0692ef3d348a24811876240dc8018fa5206240d46d1881089b300a458884d907390f0601483c10739206e131881a92e300a44658c4905a623ac61148f98d5a23e24b7d11f20724154239905a92d701dc05741d381ca074a4b1c54d0309257e5c9844f13651b8e17b8a1504c1048e3128a2d095e1b8c091850c89b3136490040ab815631e247ec8fd230504160e08183020a041c2b9495d92ba3ae44fe495d9ec23bb40b6908a86ef00941bb89710aaa24724a0c4b91772250442c495b8da62aea4abc6130bc6097a4aac44508963002369c44b158d028605086d292a32d1459e8b4f25822892439cdcf005509f66fa8cc904f905960b28873121e25ba4a7c7131915018e0e0806291eb00a447a8bc4887710ec662494b887e2dac5bd9189157d25260148c7f09b2232a02fc05f005523d60148bb717062d7c51c8bc70d4a06dc3389342849f008c12782468b872dd42e1829f96ea0a7a155c2ab11ea00f24a0c6ad06ed24fe69f8b8291fb10fc47e41a98a8237d40d448e59ae623949a3439d80520e72255c4ab12b924f69908b8680cf19342a884a900cd15ce2b986ea908b2e745b48ba3173e21145cd492d887232fa491c55311a6155a341ccf50d06170a0ecd03920ea404c13281d8923f079c644491b9e5a3f442408fc6922b4cc48af490f8a6a14cc565490980d2069c8ef9346920b16b497b427d804a09f2459d347168a2acc9018b3c90af215c45948fd96f62afc18b8b6a91f7088c4be48f5811a0c149cf817491e7189425b48f19602111c57c4251a27e0942034c22900d1203e40788be91db1f4466448e983ce3f1a472cb6506362ae246fc74d0e86272a0dfc1bf21d5236e5698447155d23462e980048e0f4bac8dd820b0e0e1452128c2510b21231606680b300c923062d59388915b44542238b48837f079c7ee41bd837e06f2452c00724491c0e1df8b52894715fc0eb92e70416128a181c303137d1ac636486b088cf119c381441996fe2d4c5c0841916c906f60de8962913f301422089c89137035416a4895962e11044d6489380020eba35bc6b70ac5222e52b8a68803300643fd85628d371abc34d488795564c5c1cf487b8872271a360c10f25f21b02298c53117f614cc60145318a6214dc6094225844a24f242fc7fb0ad12176724885b83e63d8a204c40905351b760eb909a87d343cc0f883e90db9215e0f781f11d5503b611380ed1061214e04588a08207422c8428eed20fe040c7b040c186a20304085484d830a444c08288f49097011488e4833867620ca3fbc7f711d9003e25c800e8e6f287c39b40dd81ba4b42172c2e51661210e3198b1e8993101c264448f85da123a420c1c7129520f6014893e906f071448d405f8022017a1fbc3e707ed20ce3bb89fe905f072449147318a8e1cc2002c26d00091b6636c8978860f0a941834829a3f61bfc3d582468e671ccc2bc91ca90371bd440cd3d12221203e37a8a052221203627d83868fef0bb460d47f199b227e2371c19903421b8a0b7c7d502e205bc75947ef9026060a3f6c41b2376024412092eb257e4532115c25d0456096a3eccb4b089e26ba3eacf45205205b476b46c181b612da34dc4fb058111fe23f869b0d811f462f28d6b24a90c1e183804c8f5b2de405f4237846e112422389ba8d13004c95c40e784ba096c07391be8cfb19f434444b389661eb452441258b021acc09246f584ee1bd448746258e8a189213ec973062109de13d827904fa3d9a134c26904ed125e24b904a8f9b419c82d86c320c51ec644989a113aa0c5c4d64753802a01146d0459d8b3a0a621d1c3a107463a1a0a8c1510125115e2c0875308ad1c2e9628cee8def1ec437b8bf68983130457f84c5142101ce02c8072817b10dc05e46218c421c2a28bc8f30a2e076c0ac4733a76a05543994339867225cc4a347bf833610d455047bd817210d23d8c44b089a27323b1c76303091eb626c8b4c8e171c2c223910c8f1b041c62646cf8d9e0b523c5c28926fd083614f820c8ecb2e3c17b4763821e03740c1475f93ba1cb431247598dd60d0a39bcf7312b509661548258817b10c421780bd22151cce8e593b50b0206a226bc94f13e505f60cd819302f90e56261810f0d9a037c1624389872a0e22260c4d70982286205cc0b910651c565f38aeb063630d2385c621221e31c2384c435017244c230ec7450c391c0e8b393a888cf119c8e28bcd19791bde22789c28de7133c522439587460e541d08e948dd705ec0bc803c8dc7024c30c46dda15a0fbc77c46d98a62148462846d18d9a0b12367c74f16691a6e0f9869a88ff3a4c0f9847e8d833b0c36041d9a0263fd485a81d921551b0685b847b219911fe88390c508fe43da350d12720e91a6e7538e8f08f63a5a344cc0f0a462fea33ec5310a42) (q (ReplayFast.packedGroup 6 0x42240648029086a22b2049c08f00424bc40e280b701960324036806f00520e0405083a90b561b2405486150c26024c2f184fb007a204c0908a9d0e39048654e8c45204d02a61d48417153a2bbc5e784a6814300a4065806503ae083c84492f1038a032406180a90c2a0f9c05081210fde20dc20a8150824308a40348121117230fa090c14107d502a60e280c301522bbc28980a101263114302860d171e16446d8881b268d02a60e2851f0e5e193435c899305760adc01e8293222205642fa8bd081433b5c7f2832d2041024e45c91be811f023c1d584b900da078c2dd858103ba03242f592bf0196422497881c5016e01bc0308029014237d4897864d0012106c5778aa1007a46fc40d811509764d1c04940a1811e0eac25c806d03ba032495f802125e2073405b80cb00de01844bd84230a3e1c0c0508bcf12fa1534352812111e90286065806d03ba4afc06485eb016e0084047897b03c616041d592f1038a01bc20e8aa1007a12ac2718619084600a4378897712461c94395811e811f01b40f185bb00424bc40e280b70196032403783a9011e008c05380e30e8204ac014912f082e2a74253408f814201bc03680c901960714978802103c60ea42dd8581005200ac047912f082e00244698aef223a286c05484a6811f01bc03680c9019602dc978802103ba078c1d48581011e1c6c095cbb90247409c82f8feb1dba0fcc802408f816e0284037806d01920714978802103ba078c1d485750bd642243a1920b1772048c813900504da023a050c06f00da032406580b7038a4bc401081dd03c60ea42c085750bd64224014877b023e0284015870d02462442050c0a701c6053c5dc82910d95024e014839d0c3e0e42047c0b701860ea454e8edd20ba3fac088808106d20f9c6714021a5e2032c064806d00de00842c081e30aba0a5434382b480430a54014806d019602dc844806f0042019419980a125e207140648093223a2f3c14880e30056248c09586af049206ac0ac808f1d224b7418482a710b2129a184c7432366272c56d84b911022a8c1bf83cc8257038c38d82610e860c24376891081270a54014833300ca4bc40e280cb019201b403787ef0652029c049891705260ad45ad4093a5e2029c0e28813040e024c347812b06e21e3426e83aa852b01b406590890042028497880cb019201bc31186f100d22542050d2f10eea177c53684b90e9a245c380872503162bbc459402180da032c84492f1038a02dc064806f0052098c032821b052a188c37886f501421dd401085df14da039c1d486d513961c043928dbb1546108c62240a184c602dc050429580de01b406480cb016e422413192f1038a16042c3857903c624342ae810f01431bc411480a11e890a160f885d6816f338416380cb019201b4014802501aa019405b877500421bb4150818b02861aa434d8295066e038c1428260816f01bc03680c90196009405b832f01aa0b1c18b802b014e038c148431780ca0c5c048843707810cbe01282c705421abc1ca832900d206b218bc0b7004a019416380c900520cdc1ac8633105a22140b340b781ae0094014833300ca035416380cb019201b4037855d03ae00ac1ed80b70ae64b7205bc06f004a01b406580c9058e15740158167110a0cbc18b868f0d5e00a499485e7075244e41ea815109f6248c05b84a68bcf0cbc06a83ab0db619542f3841d12f10f6e163816700de01b406580c90aba0f6a34dc025058e1dd40108a6d12520a822b9c1291132274a1edc0d5056900863578afd0d0a1a2c010429581aa032c064806d00de00a40a1868d02920cdc044802b014e0a5215ac2930536447415a857315dd0c5e06580c901aa029c163806d00de019406b8ce102570094015828d0d1e263434d86870dba042c2c88aef07aa0f6c2a740898256022218ac715062e2b8c18a8ad6862f0c5c1908bdc8bbf46cc4988a6c86631cbc1989335263a177c6ba86618b52238c15345c193ca112463544af8e124ea2175c5c122710a8e33084ae813f027c17582a291c7178449c48839ff2220c0f98e5e9107220c0008fe8910707c47fc487382d606e2424c5a91abe354c4a68998907716ac20986128faf16ac97947bf8d5e2bf23b7c0c90fad09c602682a724fe061a134c26904e236547ab475d89724e1454e4431817210c2031c0630de30704037806d06511b3636684ba8dcb0be466582f68da711344f7464785fe17a640a8dac840b082c102857f0bd20cf407845718eaa1d748ac88831c69159e36f86c684af1de412b41bfa1d607c40df44f985f2233417944a7830a25740dc444f8e5e2fc21e7c63b072e141a1b4c72106d10f368119025205213e481043cb8c56354a1a3c02900ed06e61a38abb03720f2a1a3c6d3037300a40dc83cd068e15c21e5cac7037210fc1a38abe84af1b9432386a90d561eca0dccac104ae2b1c227899f087e2afc4ca8abd079a06e428f8521158a0f2c95141b9816a06e42184257805218a42b841b987962b1431a8241079e0edc50581b9016a18a4563876f11c6133c2b38849107648fc55b825700de01b4065887284af0f2c5628629158e1dbc31a86310c5a0f3c1d78241076e282c0dc874f11c60d941b38ac10b22133c2b38849107648fc55b8257005601b4207c18f06210f3655d895b089a263a1a3c42f068e265c563844f2626) (ReplayFast.packedGroup 6 0x161c1a2869282470104482800300e2015c02a81230dd64f8409b412380822414001807100ae47ac43c82bd00aa36ac91392f5004a053c8b581230c8a190c301860b01aa241c5f84123804a107c69d8af30e8248cc9398a9d05b21afc54d8122829f2414087c003046901b688d806d0756446c020863700ea01dc67583c702a605543db92fb021e25bc131881080db0104036863700ea01dc9b884e909c2043c1e384b70d0e343a036c003000e0104038805523d600941d48513029e21e422d826300da126c271868f0daa1a3434386db114206ac32a8065079606c42c841ab804a108c1a284d6829f053c0018007075247ac0d6851307021f740accfb503d641aa0a7c003075247ac5ca406d870201b489390311f4a3b648ab85d5107d04de2148232825700a44658c4912e24a7a005c0390015048676a8eef11b23c4208ac1e703e2246a07fc75b089210e44db408387f645e4041930c81cb07c45ca40e39cf209d473040b78b560ed204dc02912ad022615882f680df2b8419b40038002000a027c78d179d00860148093187222b2001c0b700de000c02780210752410c430855f2089008604480b7070200841ec806da00e40ec815826d224d014e01b8d64804307ac0278021016e3e9a027c021016e000c0298fb10b36355c75f81370112032c064806d00de030c1c0802501c6026c7d483ef0106109c07283ab1f4a12e43c890c10ffe2004405913b104221441e28451009e014431f8d8281cb000c05b802100520ea42d58fad2712105c2af8fae81c73e7c7d88ebf0052030c7cd8081011e16ac04982bf18723ea41f7842719c62d6411c87d2811f3e6c0408fb10b36023c2008fa480a7008405b85d9011202dc02981eb200d014e0018021016e032c064806d00de00a41c0805301aa026c07183a90b564e2420b81bf03d6157c82e40e3a1e6038c3c88b9481c71ffc4058049014f07ac826409b8bca071c0488241237628a401592bf082a03949ce40938bc620ea029c0b700a607ac7f74053804206b40408021016e030c1c082fd00a62e542008039254215ac47f405380de000c0448021004a16ac15f802901260c345b88b51039e10fc59680bf16d5000e01080b709e2000c1d48089004202dc06580c900da01bc1c0805300f7401c0f58f9e80a7176420380c301360d3c03d808100a63ec431d85950b66338c01b800d047a2bb2029c081069e014c01b88c30efa08ec576409ba08e07ac7d3407b818601ec09b8fb11f363eb431d81c714d63ea4048802b014e03947908fab04e611dc07f407b818607ac6e18fef20ba071c03d82630c462cba03dcdc3118648a403d87c10056202c07288bb20ad000e01080b700061762006c5d320a645f2001c0b71546022401080cb019201b403780c30702003404d800300f6020c071831f06be20243cf809d022a01bc03680c9019602dc04481c7005604840538163052204ac45c91c900d240b2095caa32376107418a9022822b032c064800d038e026c03d802b010604840538aa30006030c18f835f10121e7c04e880310d620043c1912709e217ec283856d022904866b08db8822b00a459785c915021cfa071c021016e2e5204dcaa30052030c071903d20763e9409085950b6a045404d87970f3e1e0c410886f0b92114441388910bf61aec21290330b961c3c4bd84d90122028c49f8164822b37ac0e38aa3006a3d1c05383f51741003655180c3001a038c81e90031fce40ec2648867226e4c1c810400d8052030c001807b010601fc03e80811b123fbc7cd8d8711063f9c7f885990b6a0d7c006863b079e200454985cb0b9e17340128783036a1094550802b0b9200f4958876b022a18641d39176824340f431d903a81c70c7c950408fa5422e52044c0b701960324036806f0052023c090808921e60f9c4608a5e8113023c01080b700da01bc1c080890192032c06180e2824307246b080910c9d038e0e485450bb2038c015807b012213c401b809b0f2a1e7c405886f02423ec48238049209904860f588271f5102260e48021016e032c064806d00de0e0406a80e3005601ec04483a90bb22e5401c80c302550226047806f039201b406480cb016e0354071802b011a02442f2802100520eac2d58cc92712150474882a30112254c572875d1b79023e01080b700da01bc1c0808f0242053c1d485d9029e032c06485450392038c015807b0b56030c01b81591f623e9c7d685b30136338c3ca826310161ac42358fab093a0dec21392951f5105662d581eb1fde411c54792952099053e5ca80c90196030c2a280e3039200ac2ec807b007204ae94e8790824302dc01085d9011e02dc0108405024210041f3806f0256053c0f58fa4829f0ea4430905a8257023c25c83ab00de3432090c3e7016e01bc68683d8811f008405b808f09e2101c2ec40a18c7633e2047c06f00da03240658021011e098c0e4802901aa038c04980a1033222e439d8a950de902861318311152a043c37a40938e9e0cda047c0b70392008406580c900da01bc06180a101c600ac03d80930186023a050c13703d6370a049d06919c63b8a047c08f11863b82047cce30bb100860148333004202dc061808f012602841f3812107522ee48138feb1dba417482f8081006e16842e98ce311fe0c7474641218846107413783aa81534c4c4bd40a180da))))) (q (q (q (ReplayFast.packedGroup 6 0x2fcc45f84410485011e1f1885307b900f6223892c803300f400c808d020e1ba40818cc900064c440238aad0c6e032c12391c1019a017c17f86f50319041e000808c820700f404680190206000400186e90c8d040e04680030bca08b498880190206070496980010536041c375805700e9040e0468019019b000c9888001155a18dc065829b00be091a046c5e5045a011c01e808d0b5618341da838923aa24bc1998c86811b03342f28047007a00640e38cc90e0a04241bb808d0e4e1cb44c882f6811b332400c861d024e023497680471992006430e8127012220a401e83770212023437280cd0e0a0864011826306a205dc33d88fd0205049e01e80191992011c1bb8109019a091c0a282f6821300f405740cd819a00f417980ae819b011c0e380cd0c1a264c6ee8065262217940e3821f04360e1c16282f90eea262c3808247004613fa066c03d0bca332405b85ab071248348ea892f010b019410d8c86808f011c000803d0032011c374800300c203340428153060a057c032833305261eb415e40cd80062ab41234085807a006402386e927124c4400181c701962ab431b82070536191a023c03d015e063c01e93890b560e2405b93110032019410f80472376086439b4047858e185438086e50eea28c427c86ad2392288c1448c330a3e0cac042403d80ca00f4023821f043646ec10c88fd019a321a023c065067a087c10d8047019a1c0408489471c9d04260328047019a063c372821b1c9d03ae09482f6819b000c0328aad048e18dc0658001008e086c10f80b3067a00f400c805f053603348e480eb26de239a075c7bf1275033600c800300ca2ab412380470e02086c10f815f00060b0410c87ad082a288c274405f838e017c084404780ca086c19e803d0032071c023800300022ab40658637048e06b4034829b00bf0a4c1828206808f00f40328cc90b56011c30a919700be055c10d821f067a00647278c87024e01a202fc047007a019466485ab02ae185410d9197019a01e402f91ae819b011c30a8cc90b5601948cb81ff019a00f438392e0819b011c032821b14c1011e30a8cc90b56019410d821f016600f400c84150b0a03342a9804700f20d44123805f8f16393a023c21b008e02cc0e3816f03fe490c9bf80eb00be11aa0b7c8fd190d049e14c824f04921b8a066c41500062ab412380cb00062ab400080cd160a138466d874302be490c506829b24ad02c60b787d51dbe05ac7a8404f8c4a1fec273403d8bca071c0e080b12622049c1c2820924aa33d44d4803d0026006c8e092b5237a130c59b8249095a013a093c127038217949694127803202c439682cb019b000c000896c816302c40e085e50c2a055c96980b30382071c0668003155a18dc27484e1048e194447c8041053d02c60e080b10bca483406640b180061a242f284e105aa070400d80b1024e083216ac00300e9006600c85a90bca071c9068cc905aa0c5e45082c085ab4c44485865d043e1f4200cc5a90bca071c664801905aa0c5c10f8764862f0b542d48cc900321b1c47642d5862e16a466480190e521c8c98885e5038e0b54057858d09c90c5e10f80648033071c2d487750bca1c8c00c8064862b1e04581898d0b250c262d5809304bd0b0600182bf80520e4c01480ab88962d8a04bc0970256000c014897119120e4a04bc0ab057e1ab4095802900061cdc19d812905824b7433380eb0196032404b42bf81560afc36482db800613a215fc003005231fc09588cb072623ac16d8c888257000c01488cb06de00040958c7f05de17a2095c0010006010c055812b19d61a42095c00325fe000437484b901561ab456d876106de15e40148061025603bc14d880e857b252421641b78fca1fe442787b4815702ac001802911960ba462440ab800600a46248061119606dc05582bf23b648e2055c2bd01550afe465832b098e0af6225843a857706e4487853b17750a8e2d58caa852b3d641cb8f6284730aa44b3422980060eba100c2a31eea08e414a822904010a5614a8e4c856b32dc8a0805285473e5c14a8e4d008607ac7978059045201d214ac1f31f2d0936932917c84733e5c11c81f31c9908e6014822900ed08ce06288d4840308e47cb824d07ce1e44404879f052a030c75e80531e6a0a8c7cc82331f0202449c38200854718ec5c942958472257a126c2391d7a09062008b8884730e5c7cb4233876e08e41198f2e84733e0411480bd1ef2109c5c5423383d63e5a114cf9704663dd40218003045108ce7cb835b112607c47ab422980e20164100c1eb1e5d073e2068b88836306c427341b5889a37320d8d15f105e1a420cec185037100be89d880b0096109c017837c829f186447941378c121cf43d9412392ca10ca036c7450e9a1d541384007808201b46d591eb000e444c091814f00ca06742f28201026d0676889814f046a45ac105815310f24dfc95a92fb153606742d487ed0c2d06761fb84210eb5053e11a80650c56089a09bc20b0bda08d40fb8025026d01b6003911b0246010400181c100da33ac8de8423049a1edc15e80030b2633b2036c04100da000c69b87ea80db001c88d8041000633ac0e091bd0f6e0af40c18155033a2ab40919015229a0cfc2c9806c800f00940bc817b029e001c0018637155a06ae06a8206800f08cc003414f8052035400341378aee) (ReplayFast.packedGroup 6 0x314c22582e915190c5e4da844b1289052e16e800302962514014817f889626d20a5c31705ba0b1c001849f0d5e296c020814b02fe0612255c35506f905fe16380030d5e296c00890890b0a0b020a5c0030d5e296c020814b02fe025c20a8c38862f0b74163849f004a059c00186af14b6010c02080c915a21c5c18b449f85ba000c24f844b14c912862dd88c8893f00a460e802905a30ba41688a58893739dc2038e3e88a316a41e3872904e1012602480e487ef0f641d943d58382000c46243838056119447b437d966600a495f914486f725841ea4375809a1bfc1fb411396ee26c2028c0b1037101261ad849f000201240018b89072e0e0c2504049800201dc1c0805106f61ffc40581131f62411c1ba8049084a41346d5938286f701dc1c0849f0f21044e03b8381093e2974893405180ee12b411786430c72127c1c08001093600e42cc835f1002208401284b900c21ff46d581f1095610943de84510082031c14f81eb007216641af88010f061ffc4058fa70b660df41bd85c900a21a8c60f8113145d12b624f8001257e36ac0f884aba70607ac7d38fa9084e2e62250c91f1f95127e00083e7093e129c25080e4894f0ea458c44a18802126e24d85d881cb03945ca449f87ce000424f84a12616039607288e88943127c1f3800126162e5224fc001093e0ffc278449f87fe12760f381f11fc1126e0f381f11d990a161428aa281ab08bc95f87f080db0354036449381aa13d2248c0d5179d0bae06a82ea84e30354138448d81aa1dba227c0d5089d0cc606a833088ef0354330446b81aa177a0c5c0d50315041606a81048557035415541d381aa074a033c0d500cd11a606a88fa88c30354452418981aa0622060c0d501810c1e06a830688a703543ac443b81aa1d7a21cc0d50dd505de06a8176885b0354367412781aa049a214c0d508d1108606a88ce82eb03540ba440381aa2c320a4c0d502910ff606a88de87f703544ee43f781aa14421fac0d514d90fce06a8b46833f03540cf43ed81aa2f0a1f5c0d5118d0f8606a8a0087bb03544c043db81aa25321ecc0d5128d0f5e06a874887ab035448643d181aa249202ec0d500b90f3e06a883c878f035437e400981aa00221e2c0d50e610f0e06a865e854f035415343c181aa19521dec0d50a190ee606a864c876f035432543a781aa188a1cac0d50ab10e4e06a84a08713035424f438781aa0ee209dc0d5027503c606a80f0809b0354026438584463c921bfc0d512fd0d661ac891911b90d6622688dc86a70a3440e431d89260c7219ed10b262502660dc809912790cee0d78cae865f03540cd821d0d050cb606a8848865709b48bf4329a57e0192162cf6310ba0a547ac8043058a07ac8f08f22852b0a547b28f631d6a0284401886b09923ccc400878310121f2c31d839707fe216c724832900b2167c91485f90bf607c4131821b0ada1c3c7a281e125de17242ba858105521aec34a81a686533c8c0f58f62863f0184057431d89220802162c2c500062172162c029052a3d947b1863b17260e347ad429590b639241628043052a0f9c68642c59eb20b1414ac85b1c920a540018f6303e207ac7a28f2311260c1602c82d5808601c214ac85b1c923ad401b8f630b3607ac791805900ea004c02193871eb20a54799835f10121e7c94b80528597109c15a42c588023ad215ec0031bb900f601e8c98847749ac1d741cf8fee222c54c408b8822022a06ec8ff04761df2050c5990d2d023e0618b950bb203741cb80a1003207ac04740a1872e00e406184f101422a4c212809681bb2e542ec84010a8a000c31b8aad0cfe032406580c3058a00640e78423083a0af402080dc857b2e542a2829f183e41ac15e81d318d20ec2162d0b9172a10047f7808119124a820e7cb950bb2000c2788c89039d0af614f828103590a7e33a8f20849f0164682800323d1091e3bc91f08487083c320422d8a02499a112c489091a003c2499100840f000c03841fd870201da0e8c1851c7606e2035c0c5005a1e4c3cf877f00d5062e0be85c2826b00a41c94121a7c20eba080c417075d037606e82068077101c11283e708063c6401d8f1101171ea489c8013002a074201dc08b1d7608941f3822d1e3e16b48928015008639140908f1508ee07bc77081e91d9a00ec131827307863b5201dce45007604040994121a24a010c72285ad08a600ec2d081ef1dc21b7c77786c71daa04840c582fb134e3b4a099c5a10395040606987c10f9220943d28101026a04cc78a8ee10dbe1b1c7778ed503164d440fe8ed2845b022c75d803b08063c642d083e7050e08b424184eb108e1f243e387a510e2453c9b590168117100c78c822507ce011491392130f523c440458ed51dde062c76989a312cd062e2d088d0811708941f38a2907ce17cc11284031e3215dc2be93d1051202e406f808b1bfa15f42bc8d250dd6090c2a789411a924d6c0c5938d1e29090e9d183d70d9902e6456802901fd022e04580b907c108b69af8460844b101c1f6421f86a64c22084c6b31b65007e00f8108841b000c1da420980b64e820ffc05b0449071e00191d4803300a400c41978a8622220c6c1c50a2d05de2de88ce82df167c2834145804a065a093c5ad0d31042600887bc820f066c1de41038b522e3a066c59107a20ff2046c449088e270c0148bf680bf)) (q (ReplayFast.packedGroup 6 0x3acc0058f5280a702042d387ce80170284401886b0206002c7aa84c900a63cc402c88271e9602449c0407380e6040e0f98e4680e7010c00191e100a707ac790400b853e002c02983e702f5014e7a9805307022c641cb8f4680a7002c02984a71e8e0a34150405380160a2c7a7400b870a3d4c1528f3100b207b4322800b03c2011c7a48723071a4c7415682631d660f9c41f91270f823d1c89d82aa80170e140e681ed0c8a160c0e282211d66002c1c0810305aa0f9c30189070daa2b6c10082ac80170a947988eb3070a07b40148f5300e63d1c1cb828d01422e2402988090f96002a16ac1cd0b0616a408184f707d9080613191271e8d040e2d481c50206178c0d1861711420dd2081cf4b264a0fbc08141ed80b207b475983fd0b523d4c0e681c50402160c1ee89910bc63d2c16a87f5062a0fe47a842d580122f4a100c72917a507b61fe85a900b20fd439481ed0c22178c05e82c082072e642138f488017169c04087cf1c8e00942f1803f0396098c20a8f510206080400587ff0a79040e2d481a30206088c164c2ad07fa1844159c72900990ab630583c68207016479292ef03c2040c9ca40539d6600fc2d3835b1e96106c39780530f92072c13183c680a7169c3ce88070fc2014c2ed843d196d05ee1528f3102f63aca152c0191b564e1a0bdc03700b208047a9859b054a3d4400587950ffe014c0bd80c305aa3d1a005cf51010244ec1558f470a4e002c7a242ab88263d2c8998f48854b46e47a3839705431bd4893428b85160802146c4011d650a2e33586f5053619ac25c8f530dd24c1213bc2770995062e0c1818b142109fe055813484070264034815b1a821644101925a84e31efc150414b829608d2132c6430ee50976392872b00990756008801b03aa194a12ac62b0eee473c35b883284634c7423b422b800602ba102c7a700c907661e0861683930efc22f41c789de209a0dac60d0c0a0dea0d5c62f0c66083c22a882d12c216a41e5418b81ea03ec521418381ea03e456a410d8a3204349ca882a82fb489c022865d06a60a342a681f880bf06d402f417b8b460d8a002c775000a305a08fc28b05561d2a073c28b05f20a2c32e868b0dae1dd40e480e70552019408f80b308ea089c3808d970409039e12e80e700460c1a078c48d015d02d613f89a4808f17dc0f04007816a00143918729008e0134078872f030a16a438282f9000e142a05ac723008e0f0c05a40f18e5e444c39180470786071c05ac22f0e461ca4023804d078618d43f84047808e03c439780b522261d544c4843309ad03c605a872f2226061402386570eaa00944c9800922564ad407891bb055903c639780b52226011c3aa84330fe102d63979113030a03c43aa81c1030602d43029313038e2fa4482841a816b1cbc0e08185237a03c497d911b016a011c3aa80250e4600140bd84b108a22274800417ba44e262439784e307e221120bcc337044a0192078c657004a1cbc373869d10461ad49398184816b001401280b50b5218143128a9c816b1cbc0be84b9000a0eac40a40478cae00942d486010c4a0094300860b0b521c8c397800509c6011c01286e720da119c0c988a0808f00a40238e210e4215ea002c68b016a1c8c01280050c021fec1e14005816a0094391872f0d0a1a2c34687750e1e058c07883db009a09c423a83190d561fec2aa88411046172c937822b0dce38940be800502f205ec0ec417da7be06120bdc8ab06b6374c5b6896f08e640647fd826505fa2cea0bcc67d0db22dbc1e682c902f21214238907082f3309c2918c2e800b001433e8b6f210a41cc83f846f2015001684590bd21fa43bc80d8ffd0b320012078c0b5004a1cbc342868b0d1a047c3f3822f038235144b192ed0ec603c40aa8045202905d6012871e82a7449400a9328823f083c22a87ae81e3004c2fe40b58d0a1a2c3468775004a02d4380926f01e21b7c36a827107761ebc152822f098607040c540f1816a4ad4346926f0e0203c489584c3054a262a078c0b50d0a054c38080250d1626a407883db0f5e1c7c11840f1816a49bc012868b15ca0acc3fd40b5816a1a2c3428025176902d60bc80f10eea1a3434280b516ea0614392896302fa07040ba8711015e000c9ab81ab023e023a0bcc7750d1a1a2c34280b5030a1c94012825504e1053605d8064816b02d43ba918702f238d4889817b084624140e3814c82f71a342618775080610cc05c4179804a02d43ba854d0e4a01343f380b8816b1edc3ba9187004a1a2c346874d0eaa1ab43fd92690d5e15340bc817b1ada130c1db81a1065e17c41ef8af3016a08da251c2f303ae0cda078c0650dae0094342868b0d1a1dd43d7804d01e21c940c287b70986128c179448995061bcc5fd44698af6182c336431d93ea36d48949121083d089623482f6801f003c2448225063a3e32263c4b90dd22052256c5c1088a1b4a24fc91707e901262538048826b04d4268440b8cb20f0a0cfc7790dae0f0436f85a9004a1a1438f819e87d3019442182f2877b1ab436d83bd096d0c5e39782a718510c56397861485bb16ac1b4400b82e2102c00542858072167c9ae41ab85421c4417f414b85ba000c5568637004a0704163814b050a2c6418a83e90bc644640d589a8862b00a418a8614850b052c24f82dd000600a416383170d5e296c021828514ee) (q (ReplayFast.packedGroup 6 0x54c29b844513d5054e4fb853313dd04ee0a980290276111422588a882a704ec222844d13e214844f7413b827631bc2908c6a82771124223852313ce00a464a4095812a26ba086c13b024103e619480b8807b01142484017a08e1b0c8244011802203fc01280170b5a1a1c1a28237163602e200bc0ff105a4adc11b882d01510046008819f075213740b4818f03c200f49898c39034a1d543a3882d0b5a44940a98013002e100c3f38557021900f601488db142600f407c82e3001507866ee804524264f446b682b30aea1c4405981e51c9d05a60b4851d03c20114913881883c305a4480899b0a3a03e40f0800a82d300440cf84dd075203fc5798779257a4adc69d85690b1244940a98283002605a428a88a710ad07864cd82e30a39067e00886e90b5a1c82008c19f26164d5c6da836b002207843ba86f5053614c43c0848883b3076467341e1905a127c72741d9a62618820cfd3570dd103fe16a802501fe067c2d782a303b24f7c71081e083b303fc16a85ab004a067c2d7931d0c8611dc175419f81fe0b5432285ab04021b5c0cf81d884030b54012923b01fe08042d591390086190c2d582dd0c2e17841fb42dd80ca0fa43dc42018b5644e400a93df0c8a190c14c83e105e201943a982010afe4c749058986840316ac19c836881ff16ac07f836883c300a437a829b138a11045fc40ff85fa0b5401480ff0c8a190c2d582dd094e4f7c0f082a308120fb471086730dea2fe44e28201018a3c020f0c5ab2272005416a802505ce1c0437d872303c20a6c5a040ff8b560da416a80290c8a190c2d5913900220bf449383c30782185c37f84af01fd0bf62d582d5004a191432182fd0bc60a8c21684e285fb0b5401480ff9c4203fa175d2cf015d0b9e32286430b56180459c837e85ab009445182d5061202e2044c08907e50b561178093086e27ca14ac5ad0acd09ee13d827905290b3e35f834311ed0b2e243894e85731dd42aa804c856701e40e083a6855b4c4c16041758b5a19740ba42898c56189c31486bd1b1d0a0e89289030026363c9ba42718c4238842bd42518a4214d4592843f1625073e0e7843f11dd08ae2748110840f1db43b48b82833b16e421a416d81de147c0b6819c839b10bc21880df12c90656160866c82f7093c0d6412b88120b3a038c00100e103a6021812080eb0164090407180ea000c021807100b206b203ac07525fe03a403b804306d601d431b8025030a1044218812a81d30b146888001053501d666d92ff00863f241b58fdf225215e403a801b00ae015421c807725da03a40aa831d0fd64b7c270885902f6422a0c8ceef03e23b5a0c5c2c504f636ea091c04510f104861038074822f06ac274410787120022079c723056502b60568893020e011415182c701e601e497c93d11ada19dc8f483b3097205ec141811681e702b40798121046a224c0228065039a08840e1849082430a2409080ad1126041c15180250e66048c00083b28247444c44985ab05460094091889309720a8c163867702f6052e1df8112824302b444980f3020e01142d58025046a180c32186451b8e189444d86c1051204844798395235e1ecc09b878b111a01948d382f6824306440d0911b0921041e14783c681e74f7c44940ad80060ebc012800300520d741b385ab00320b1c6fa8d530c22357c19b83d50cd20ecc03c834309720f641288164812b02540dc4067a306112c5b340638e5a1cbc033896d0e5e1ba403185e300ce18142c38577004a097c673406380ce018c39780f30c1a041c1fd80ad088a0b9a083c02905b21ae455481950242041c149412192aa02b2083c2b901e2041c67340f380c6009409080630e5e03ca090c95305b1019e1158063004a1cbc03386050c1a289c271843b04e1019e001802900c6052c012872d0aa244bc11485ab012645240c7839f00ce0baa079c3fb04e1035e03c800b031603ca031c2ad046a035c03184170451035e397872d00c61814012860d126613a440a811080c7035c3978063098e044206bc063055a08ac11a40638e5a1cbc06b925909d21cbc156872d01ae496403182350006063c9b480932292019a031c72f0e5a0b2c4b680030242018a165c2ad0469035e27182ad01ae08da156c2ad0c02181c0128727078618942d784e2855b04443008607004a1c9c1e186250b5e2a72155c07908be002a152c11117660e8481d40d781ae1cbc01488a3105a0ee435687750e4e11d4897801900ca083c059822706fa0fd45918011003a114c43085b681af1cbc41687750e4e11d406b42a180f2344417f800a8223044418f8e7100ee0eac18f8e71008604448f08dbc851b0a3426b4111a0ba030c76e82a10b3600647f58081022240dc8ae84012541044615080191fd60c7c7388edd0222000c061836d111e0f9c82582b5084a04aa150c31f1ce2000c014905d20be18ec5c9838d2085094604c820304a21f8c45c8788853f037c14492ba851b024c8a4842e84e309c417f40e981d2343a145d2dd0b7d080675184271d3d07b653882f883c3098c41a41cd804a224c0e68417000229820e6c413082e180c30492e10c8a190c22b8591026e2eac3a68cbc819f2eac31280ce82f722bc45840a19a4645f2039d17d0a561e12005cf530142391c0058f47008607ac790805900e601d2081c3ef059502860f98f528017) (ReplayFast.packedGroup 6 0xff41ed400f80520064087833705e60ac400780f3055d003e014800900320194087833705e60aa41078153034e05840078093043222fa0b0c153001200a400c810f066e0bcc154814912120b140d3806509460be4107802500020f642f083d10b563a6c521818306f9054e03c814980ca02cc00091d4821f002469b82be801f003c1be405b83ba016c0ce41098aee161c2f1816082030e1c27084e9077a245a05bc381016e01dc2b040b7805215841c08329032902a699d828a81131e6444b406f97720442010c4bb04b500260018009005201bc2c580210452105c04483d501374b8442b406f80de00943ba80210c0a183400480290aaa289c1bd83fd0ac60192037c06f03460082037c009000602bc271802500de02a404d802509c60084004800326d202dc1b3915f26760a6416640a98152009400484e322be026c05bc02100064da40448e90815301bc25c80090042000c00c80a926d2198c98c8367267609a414c88b28153138c012809b8042181430682bd11e501be00480210c0a1834012802907fa1ca40c882a08043008411440098006026c080810f001245641ea809b0c1a009400182c7003200a4462818f00ca0cdc0c991bf041e01bc37f86fb0df222840eb84a307660bdc25c814906fa09441df841880df00a4087800922b2000c00c833700ca026c302860d004a0f5415c81ed05ee01bc0eb859102124cec1b393690419026e08781a9033e006400483d50152069401488a3004a000c0d880b70c26026c2f181c927be054a0e4c98d00dd06c6087819f003200241ea80a9034a2634037810f003200241ea819f015206944c6800327be4da20d4c10f033e006400483d5015206944c6814300521cb40bc41a5858e0be43ba88cd144612e403c851f0e1623940e482c481531d3c054419f805244bc012810f05e60bdc0d2819f0df1069608781430052228c00480030032288c1ec870b016e0ed43a9913880df00a4489806e8347000c6fd410f87aa043c0cfc0031b51043e0148003031e067c08788bd04fa02620cfc553005218542c58003075e022601485ab0126105c044410f805218542c580030a3e4b841d785ab012602260c781a88013000c1d9810f004a1c8c39485a90dbe067c04486050012064432d8e5305e902260148088833f1b7c087872f0e461ca400180190052067c2b88178833f1b7c01280e70e461ca42d4860503220bd46ee89e88323050c44d84e2821f16a40148025021e37d40ab83eb0d25043e014832c81bf2a7408840d583e207bc72240ab81be4aea002cbb7000a28e40558bbd091e2e0a002cbc5170628e400282e90321001608781a31782001406a8bc6821f06e40878535176d043e5c180ab177a28e426291e3021e0642055c0ab147103562998bb6815703540cf83d51726059405541a38a422eda0cfc1b9033e2e0c5a58bb7099e17148c482c705a62dc466f8b5e833f06e45db82df170506461df8bb7099e28e2087cb83021e2d2c8c1893f0322066451c82ed05a62f142a18b5e8323332c1684177889221ea04ac095168105b61d58041075d041e032820f0052050c19b8107222e167425541698ffa36ac02180590055059669b931282b309cc731415388360ed4673413784ca473a087c3210371041e3948106820b16848be408d888a0232023c58f008d007e00e801e819f0a3c56f40cd97720592063c025019903061a180c0817f009442640b1a6b2221a017c38f005d027e24e84f0809304144d440478af2115a020c047000202fc0018025012e01943218645013e01041278dab0ffa20c42f2820b0092182412b80cf09c5027e000809f016202fc0238001018e0ea407283810ead027e05f80030ffa025c02380650f4e191432183a90002016424f809f00061e9c3f4409f8c8a190c0878177022e149c20d809e822f1914321839308da054c21040bf868e025e11a8019012e016484482ac812f08d40328001017e025a087cf4d03e2118a081c82d04ad031e0ac81f1168502c600581f103ce3cb2023c0010162011c032810f00ee00640648117044d02c60588029008e4bd403b8893009102c601280470b52182c30186450c860e2409b87b30ff62aaa052c6570815011e1c280a501621ca43918107008e0a9c0b440b1814a0e142d492f50162178c3088029008e01da058c41b02a9029602c812100264e1c1c2824f038a16a497a84b90be61cbc19883c707ce105413180bd016218e401486450c0601dc1bf844f110a0e0437786bb0b6207d428f866b014902c6397815707fa0c5a052d1271df242b47fb90a30206109c06380a51761011e1c28003049e4bd44498059030a06440b681b9016228bc17782d7038a2d5c5d18047046105b61c292f50b52106c0b685e303460b220c8c0031b564bd41f3833f270608144c4416d849e4bd444983e704c60e0497a819f058a05b40c8419f830a098c1c081b9224e2e5a0b6c16d0d41011e0e287290e46011c12a823482d31c8c02c872907ba011c2fb872f0b5201dc0148571044a06c20aac0250b524c7430b84772671054e28184a9078504ee09d815302d2055467384930a3e446a0b4c153005205a429c844511e105a60a9802903722c2c29a868082a704ec673851f0c4218a40a986ff02d212b429a81b9000e473a0b4c7770e69054e0a9844d089231d42998c6a82a7)))) (q (q (ReplayFast.packedGroup 6 0x11ec25b8b21116a2a9466a887710fa046c10f87cb028e48a40b9406f8062003c84b81631dde0224099405980de016405a82ff00de0a7408840b5800e1a7a052c7470081028e3bc804080df12e402c8007005201bc95e92b70fd2162418181bd0226028c191856e81471d9c1a487f9109e335a037c0f9000e34ec037854d03ed01be014832900b20bfc0de809a80b3017c037808d005206f402f805909c61a4416c83290137044c18787e906064d043fc884f09f90236003813680bf001c2b2405980be0164037cce100dd017e014802502d236ac032822106ae0e140038565086a02e4211841d014609bc2f5405980b21de4235404f800e2bca026c007256d011e25a8aa9022101060148007177d00860038246802718d48d840078082011c00985a90c860084003815506d1010602380130042001c32286430b52009400786010b5e1c8c44d84e306d1004e00980410042001c02387d706d1011e0b680208027008400383b300260eba020c0210b5605b2010c1350082008425c80470c1602dc03292bf005202d43d081b706b1011e0108047004200a400780410836190c2688435034206040dd80e10201011e01484151c421342020c0210c160a8c710802909a100866738041263a18a421a819303364afc0c4800f004101066738629005209c425780250212181c3bb86ff009e0132010c0411c9d001e0b6800f0c060094003890707520e2c01480250c06182400387fb001e241c3bc81030c860e2423e815b126a0f0c30582a31c420ea41b384170fd2215c06a806506ae05c405d80bf0a662252003c0070752105c0078021004714a42af81be804300a418240078c8a190c00386030c12008420b802500be1632010c00f0c16001c20b809a800f190c20b860b0546191402387b3014a47ec1b386030c1200940108007246a19dc2c68465222605440a6802a804322341058bab004647140ae4007a3f600940078007004220340c6911d06e5017e0c2911b11e60e548d7401d80be007431084690826479202fc01d021e0a3200ec5ab1aa614bc21787f0802f138c06f4007800e003c1494007802e10ac00e8025008a001c2d5800f00be004c20981cd156a180c08184c3020d017e00b85ab2426007400387d90826005c00786e908564f84003860b169a01e42598677022222dc362401d802e00244fa4017802e003c02f80f3003a0a5c003813e80bf049c00b801d0c16004c1804017801e007414b800701e200a402f82a3011a0ea4710801702a605dc07f41538b5600941d48029001e1ba45a6860305ca05a41a04017801e1ba45a68111002e125c21389c70892157c07f84170f990236078800f003a0a5c00380af00520a8c7108013001e040c20b885701aa02340628eb102a6110460541538cf2227a046c9cf0a66272202fc0f1001e007414b80070052017c04684131c4104d6014800f12d50236007801d052e001c04680fe81e314bc007801d052e001c2d5858b02ae049c078825f117d03c6093800f003a0a5c0784127801e007414b800700121f62036c009045d0076093806d003a002419a412780da00740048007001e0a4455a401d804a16ac0078643003a0a441e3401d801e0a44300801c80db01b400782910c8619141c4934b01e7003c3058b19026a02ba036c00f052201b4078c0070ded01b600385ab001e135414880f100da0abc07984e90fce22fa078c5ab06de37740c7800f01e1001e0078161024e098c0a982af000e01e20b0c18b04f20a040054127804a098c00786430c8a054c1c481270b5e4d2a093c6450c86049a0adc00f0b5e0f1c42f412784c6049a0a9c00f2221016e95f805a829f010c086413b90ea28bc05b8c43179604ec8f1414b84c63abc72283ad1d4105263b88207170904d69ab8012822f0ccc727410f801206ca052c5ab0d2602945e940d981b20912083c14f09c5034e02c83b2812b10445cd4075808601d200ac7a32251004e9ef84a7002a034c9818861002603fc00780d5012a0fbc73681f11d41034e25380ff001e215c20280d4812b0024007808b054644c463d869d0dea025200ad3df001e07bc00581f3094e035483585a5002a415c24180d311ae0e2a00ac4a7001e035407f85ab2272041c00a8117080a418a083d23b001208d206ac0d5047d02ce51e8a9680a3061402840ad92422caa00dc01b00260482033d31709c64ce40a7401d830e03ca007c065001e4afc05c400f803a00040338893001e0b1c20984170c1610dc0568185076612e415d814a80cf003c19484d0803b08d4007c01d001e00a400c810f066e019425185bb07f637d200ec00f00520024087801d077218542c28417016e04d200ec0290032043c19b8a7d001e019405980010e8a1d3449382b102f20f6c00e82f30d52063c188826108a60a62007c029003200240878337020e0bdc03280010292003c0eb81531306019c27484be82a70aa4012801900524e8c185830d22a625cc0ad86150b560842083c00f029200a400c8009021e0cdc00082f102a6041c51183d91bea094c0b0840f0131058625f83a309821d4429d88bc820f00a4087815300320cdc00782f1029200040148065041e0094004837d02c216046fa912f078a1c0408387531f91041e032820f06fa006408391af08fd05863a1874d004a078c1e783430b560a642e3835482a7) (ReplayFast.packedGroup 6 0x34ea009c01f002601260018e4e805b39dc013c63b1ce9007e00f800f0026000c6ee818f0092009c01684b90c361294643840705ee012c517813d0d1a0dda025c11900ca083c0148005001e000c30d863d03720b1c689837c805b003c001861b037200a400282c7000618ec31e802d00960b1c25281b9035e21cc0b88d5b0675012e00184a502e20efc5154027803e00a40028165008d007e00980031bba063c02482f1032e007c8dd8052803f00a417882c7066e050c04c80cc802b07cc74440138006063c0138013002a007c6ee8049004a0ebc1d9804b00a2138c03193131636196c96f40638052073c00281b9008e0e748a281491ad101460018ddd031e01240138015076612e40048013005224ac02d8051091606e41c58325072101460dc91450b8a0e4200ac0130052016c13f4013804e007c0018ddd005200945738b1b04fe0024013801f000637740c78049075e0ecc0098249056e00544958099071500560018ddd031e01240258013004a2b9c58d8b550496000c0c7802508b24acc0a1825d0dfe0754028851b002a0f4c1b3802a804f000c6ee818f00920d5c0dc8029000a0b1c00f806504464afc13f839d00c6075c17b804726f6046442c914501ea009c1c84063873a00a40018ddd031e012413f8005004a0ecc8a2806305ee0aa4189894a80c706e407a84b9001e0b1c01282f112864dec37083d905762d740a2882b004e106200fc01f0052019495f827e803f08a41b280b9257e34dc00f833c80a7000c0c78ddd05ee065c00780490052186c2528c87080e311420f80530c7605042a38b110cca2d5426f405380061294007861b0186098c0a58f1b1961012e425829a808f10fc5ac4015805202b45094013a2be1c4427140038002005405b82ad002a000c33f8013126220b41c284e10d220b043168631110a084c04740158026000c31b80cb029e00540cc80431f924bfc1b7928b0dd215e420f811d037500560cc804325fe1ba40dd85050029004e0098029008e0b6c0bf82a4808f000c4a2822b00062052009c0430242015c02382c1055a004c16c40478086048402b8003055a1d542748046807f00ec025803f1d0a074402983571cb9014e206803906b6174c07b816f1d160e6c067838a809710345d0403f881a00e41ad802f1d362bcc142816f01a2200c2b685d10ba6098c43580fd1cfe39742fd86bb0bfe08b4144870f26a60ebc170403b83e600ba019c02f03e6103401c835b1d3610740b785d3103e3972017c02f00e241dc77784010076449c019902b035a093c13d4033800200ba016c02f00e241dc7778401005a00ec893402d805e01c483b8eef080200b401981b9058a03ec5cd402d805e01c483b8eef080200b4025912704c6489201dc04b005d00ce0198007012e00ba019c02f005a07f484b802f00e241dc7778401007600cc84c803f0b4e00b41af91270ffe200c13d87f3226e21ac81580731fe620e490681c3023d00ee017807120ee3bbc200802d009600ec211912704c61182025c071016d00ee007817b005f00bc84b8031801e0e2a017cc87005e3a1c0168eef00623fcc121822e806300b489e402f9d0e00c431c8007212e168401790771d360ffc43f87ff1012200c097880b0f3e1f2c435837902de17ec2b68eef20fa0314035809d064e4c02017c007212e00ec042802f000e425c31c8e8700623fcc296806f0fe500be0039097007618e4743802f21063bbc643881f1fe6467c9328104805f001c84b85a10c723a1c8bc88670716321c0548ff320fa021c0174033983e0b1200ec007003900b6016803300523bbc01d83c9080a425c2979093001e018a016ceef005a3fcc01980bb212e16840388e870186375c1c58c8703d2086c83e89370096014c1628089118648a43c7807d00fe1f2409681310f761e743ed809d042a03d4599408984c64eec3f94053806601c4037402d806602ec84b80711d0e00b406180810ba62bb432088c30716321c17d820f04c6096483e900f069e012c06e4033a0ee022484b859f00a600cc7438eef080228bc000902b018605ec01c82c504f6072c1d887c901ea156a044c0331d0e00a404b403380a641dc1cc8033001209047774033a0ee00cc1cc806100a6425c1ff91a110121e7c0f48fbd0716022406d821b075e0bcc11c813a80a7014c7de80bf03d23a1a05fc001035a014e1f380c300a6420c05f80c91d0e006c777841d270e0ad47f940c980a6420c05f907707324cbc84b80191fe617740438816817f109c83e405387ce41dc77780bf212e006420a8ff3212603240298e868193003c815824f058a09ec3c340bf87ce41dc2f980bf08463a1c12780c901960004162902b183e09ec84c83b103a6120484340bf80c202fa06dcff3233e3bba05fcc871d0e41dc74d8033234220243cf85f31dde10748cf881f1fe502ee0078071071502a6154834a80df01bc7438031212e3a6c83b83ff234220243cf808900f2058c44b8eee8113098c893406f808a3a1c0188c87071641f4037808906d644e41d9857514fa0824229843903c602a403c4089a12e10447778233210501be038838b001e425c49b8045117a01bc84683b324a61ce4165909880df01c445e8e8720fa012c018838b001e425c1638c87008a03bc25c80cf053e1ce484c900f0e2609d403783432676042c493908701b6)) (q (ReplayFast.packedGroup 6 0x32001c0f90052001c20f8367009600241948351010a0f92000c02901f20d9c025800906520004002800b001e006c035933b007a000c042821d25c2001c31c90631dbe41948338fed0b2e0062005c001000a0024007802901f20d9c027800906520bdc1a8806b1bfa00f41108076800b00a407c836700120ca4010800f00d5000605183290036002c271802907660d6c03080010009002e005802900220ea4364401180520ecc00580f90052001c20f836506ce013c004800f00220be401384df08f228244028b55237600aa013c02901f20d9c0058009001e244c008d2dd025203e4003841f0096013c16189150f56143c02e80788017002400882f70006002c01b84b901aa215c01f80c5092a00ea008c35b00c20bdc002400981f20ca400480650c5613dc00d807301110026004804b002201643bc802103be393a004c01101f200a40198365001200840268103005e05d409240098096004402c80af002203e4014803306ca0d9c271869125ba24542a480530f5611940ed8008802303e4014803306ca00040088027011a00e422e82f7051600da013c02900022b7c1d940118096004405280268023028c07c806d01f201cc014803306ca0d6c1948081010e01bc0338719002100e6343802e806f0ecc014403380520ebc0008032806b0ebc0144033811e00a61948032804f0be43bc8a4b05f1008e007810c8037014422084bc8033101c126919e802319c42668533077e126416380ef081100360408bb923c5001600180f9000a0f9c81e80e51db21074006881f1fcd003601b903b0c7642e408280a10a5a219c89b921b06364082001c0030022003435d811101d2015c02a8015153a47e44c24015809e006a006c111001a000c002802700460064826904114be3b6c2d083a10b6600542e4886510c61f2c435883f22fa17ec1318fe90e1e086c038923d0a7e16040fc90508047008c02792330222006e021801b00522a72011c07f00ea22b42088022804f168403880750bb23c6c01b8443065614fc140807b004e048c0054027a0d6071c8244015814e3ea2008c3a900290036001800500ea027a001c00d002239cc01c80271cd2000c73b80350016011471f8e750b2a18ec470886f0f96011c73c887906563982023c0271cd2000c73b80111ce600e431d88e110de1f2c29f4035801a00440778e3f030a21ca008c039004e39a40018e77008e16b471f8e750b2a18ec045800b006a00340b580a10106396c73680910bde10441f180110372152c095408b801a009c73480470b5a01141b88e6d02fa398471f80031cee09b478d40478116009c7348045012a098c9e88046812b38fc0138e69000639dc78d8e6d082203e2045ce3f001639e401c80271cd2000c73b82771e3639b4208808b1cde120c5cd4039804e39a4001849a804f009c0028e76804f0d6c01385f30a4a38fc73480390b3e003404a85fb0bf245ec387856d1cf239d41d280fd224e1aec56640959cd221b440383a50f2100ae003802a805f001c017406d800a3f7a02dc00512b100ae01580c6808f099c071403b808e00ea002c095000e09fc002800700d900160038005257e016a04ac00700fd024e047860f06520eac25c8067010e01bc040821709a606e2047c059075d00761b080488007000c00e40898006026a043c003061d019e0018302804b00940334085804a0b3a040c003022501fe001833480fb00941014079804a0e0a03bc0250da101ce00181bc80df000c3f4406b80060302034c02511ed018e00181fe80b7000c66c4053804a09aa028c00309d9012600187b0808f000c4ba403b800625a2019c00309a100be0128344805b000c3f8402b804a20aa014c0250e81007e001845a801f000c0e14009804a00aa001c0290012007c007802f000607cc006400f801e01a2009c03b0019003e007801300f2344447282c4801f000c0c78009001e1c04016891d0dc900b6001818f0012039c8e44009801200a60e0800311890026014800900920014016805b073a0b5c023402d806600240018167131a04bc50780988013000c727802d001200a40288093017a09fa028c02d0012000c1d280d7006600b40e28009005212840328051035606d40ec4051805a000c1d28009125e0e2a016c051005a07cc0298fef00ca00b40f990690006083c32080d480a7000c014811680a300a4002402d800600b201fc1f320d500ce00982a0806312e41df82aa8033413431d904e802b000c03b400d80320034018802f1c820054643881f017a134200cc029005e003401880191d1218ec002401980320072018c0311cf600bc0f58e510c7617cc7208033007d0036006803180623a22006ce5d190e0e2c0178e7d1c8202041a785b3001900561c080370b3601c400a81f30c76101c1c58c87076639f42d981c71cfe01442e98e5d0436357417d805303961f043e287c30fbe21ac3c185fb0b921c3c35d80631d161a9c33880951d09018e03885ad052a4c5c73180d91d01014e03880531d16033c14a81590589014e1318071050e09d416280ab1cc501460f983811cfa16cc1a784070c7600dc2cd889109b6219c434826310aa1e0c32485c90d7619bc11d8e8a801b101c31d81f3006e166c2e984c90a5a00344338263226e07ec90d820f05f608f412c8e62802b0144038801480a3002400e404b800e) (q (ReplayFast.packedGroup 3 0x104400180b103324c5c027800509720d32002c0f900520d9405180090002154c2088003262e490c0064003801200042a980032746028c00281390015000e0518009005203e4000855308220d9c001937d2486057c01180090652003c99d80110436018c4898a0d07ad00460278e4f01d63202001c003001b0014005c0a30002147c0048329003a01241df84f2800b01c400940038972028c00a80368003019400080f90052001c20f83650652008498b879b005203e41b2800100424c5c99c84590c560d9c025800301da00143d58069004a034a002c00101f200a401093391556001c20f836500120ca497083e500fa) (ReplayFast.packedGroup 2 0xca4afc01680010eee0102000c0290002224c000800901f2001c014842300b610742a985090006147c0028093002d001600480b500be00c2001c009001e012c19482c70036017c01a8779004202cc00f84290229000607c802906ca028c00480010aa6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32867 : (runProg 6 (evenMask 217) (s32867,get4 s32867 0) p32867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h22 h40 h48 h70 h76 h82 h84 h86 h88 h94 h96 h99 h104 h106 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s32867 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7567 u94 94),(R u1 Z3 1)⟩,⟨Z1064,Z4881,Z1064,Z1064⟩,⟨(R u40 Z1937 40),Z5556,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2781,(R Z6600 u99 99),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z200 1),Z3858,(R Z7708 u94 94),(R u1 Z200 1)⟩,⟨(R u18 Z1305 18),(R Z5019 u76 76),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2145,Z5767,Z2145,Z2145⟩,⟨Z2989,(R Z6833 u94 94),Z2989,Z2989⟩⟩,⟨⟨Z483,(R (R (R Z4271 u22 22) u86 86) u96 96),Z7845,Z483⟩,⟨Z1465,Z5154,Z1465,Z1465⟩,⟨Z2326,Z6012,Z2326,Z2326⟩,⟨(R u127 Z3154 127),(R (R Z7008 u70 70) u99 99),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4664 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1818,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1818,Z1818⟩,⟨(R u113 Z2531 113),Z6290,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,Z7151,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R Z7633 u94 94),(R u65 Z27 65)⟩,⟨(R u88 Z1161 88),(R Z4920 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1975 u70 70),(R Z5607 u96 96),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u63 Z2820 63),Z6674,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z273 u22 22),(R Z3976 u76 76),(R Z7737 u99 99),(R Z273 u22 22)⟩,⟨Z1355,(R (R Z5039 u76 76) u106 106),Z1355,Z1355⟩,⟨Z2204,Z5794,Z2204,Z2204⟩,⟨(R u63 Z3019 63),(R Z6860 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4310 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1512,(R Z5177 u106 106),Z1512,Z1512⟩,⟨(R u48 Z2349 48),(R Z6084 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3201,Z7056,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z751 79),Z4756,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1835 40),(R (R Z5387 u22 22) u86 86),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6416 u99 99),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3412,(R Z7321 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R Z7652 u99 99),(R u65 Z63 65)⟩,⟨(R Z1257 u17 17),(R (R Z4968 u76 76) u96 96),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5707,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R Z2881 u24 24),(R (R Z6720 u70 70) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z349,(R (R (R Z4060 u22 22) u76 76) u86 86),Z7761,Z349⟩,⟨Z1390,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1390,Z1390⟩,⟨(R u48 Z2247 48),(R Z5821 u106 106),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3082,(R (R Z6921 u70 70) u94 94),Z3082,Z3082⟩⟩,⟨⟨Z590,Z4452,Z590,Z590⟩,⟨Z1619,(R (R Z5331 u22 22) u86 86),Z1619,Z1619⟩,⟨Z2367,Z6148,Z2367,Z2367⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7104 u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4815 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1886,(R (R Z5409 u22 22) u86 86),Z1886,Z1886⟩,⟨(R u20 Z2656 20),Z6476,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3488,(R Z7352 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z7681,Z141⟩,⟨Z1287,(R Z5000 u76 76),Z1287,Z1287⟩,⟨Z2108,(R (R Z5733 u96 96) u106 106),Z2108,Z2108⟩,⟨(R u113 Z2953 113),Z6806,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4120 u76 76),Z7807,(R u65 Z441 65)⟩,⟨Z1407,(R Z5127 u96 96),Z1407,Z1407⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5882,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3116,(R (R Z6979 u70 70) u116 116),Z3116,Z3116⟩⟩,⟨⟨Z669,Z4584,Z669,Z669⟩,⟨Z1736,(R (R Z5350 u22 22) u86 86),Z1736,Z1736⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6254,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3264,(R Z7123 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R Z966 u84 84),Z4859,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1920,Z5529,Z1920,Z1920⟩,⟨(R u113 Z2731 113),(R Z6536 u99 99),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3557,(R Z7395 u116 116),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3641,Z7577,(R u1 Z8 1)⟩,⟨(R Z1072 u86 86),(R Z4888 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1941,Z5563,Z1941,Z1941⟩,⟨Z2791,Z6616,Z2791,Z2791⟩⟩,⟨⟨(R u65 Z232 65),Z3863,(R Z7722 u94 94),(R u65 Z232 65)⟩,⟨Z1317,(R Z5023 u76 76),Z1317,Z1317⟩,⟨Z2149,(R Z5772 u106 106),Z2149,Z2149⟩,⟨Z2998,(R Z6837 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4278 u22 22) u86 86),(R Z7852 u116 116),(R Z506 u76 76)⟩,⟨Z1492,Z5160,Z1492,Z1492⟩,⟨Z2330,Z6028,Z2330,Z2330⟩,⟨(R u127 Z3165 127),(R (R Z7013 u70 70) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4684,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1822,(R (R Z5373 u22 22) u86 86),Z1822,Z1822⟩,⟨(R u113 Z2535 113),Z6302,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z7161,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,(R Z7639 u94 94),(R u65 Z32 65)⟩,⟨(R u88 Z1218 88),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 Z1980 40),(R Z5625 u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z2840 127),Z6684,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4004,Z7743,(R u15 Z315 15)⟩,⟨Z1369,(R Z5045 u76 76),Z1369,Z1369⟩,⟨Z2218,(R Z5800 u106 106),Z2218,Z2218⟩,⟨(R u127 Z3045 127),(R Z6875 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4344 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1521 u22 22),Z5191,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2353,(R Z6096 u70 70),Z2353,Z2353⟩,⟨Z3214,Z7063,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z755 79),Z4762,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1859,(R (R Z5391 u22 22) u86 86),Z1859,Z1859⟩,⟨(R u113 Z2572 113),Z6432,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3432,Z7335,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z7659 u99 99),Z88⟩,⟨Z1262,(R (R Z4972 u76 76) u106 106),Z1262,Z1262⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5714 u96 96),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2912,(R Z6737 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u88 Z385 88),(R Z4076 u76 76),Z7765,(R u88 Z385 88)⟩,⟨Z1395,(R (R Z5086 u22 22) u86 86),Z1395,Z1395⟩,⟨Z2252,Z5831,Z2252,Z2252⟩,⟨Z3091,(R Z6927 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z621 15),Z4480,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R (R Z5335 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2383,(R Z6160 u116 116),Z2383,Z2383⟩,⟨(R u127 Z3251 127),(R Z7109 u99 99),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4819 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1896,(R (R Z5417 u22 22) u86 86),Z1896,Z1896⟩,⟨Z2668,(R Z6496 u94 94),Z2668,Z2668⟩,⟨Z3495,Z7361,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3811,(R Z7685 u116 116),(R u20 Z161 20)⟩,⟨Z1291,(R (R Z5004 u76 76) u96 96),Z1291,Z1291⟩,⟨(R Z2131 u106 106),Z5753,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2961,Z6819,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),Z4144,Z7811,(R u65 Z450 65)⟩,⟨(R u20 Z1411 20),Z5137,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5930,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R Z3121 u116 116),(R (R Z6984 u70 70) u94 94),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z685,Z4604,Z685,Z685⟩,⟨(R Z1759 u106 106),(R (R Z5354 u22 22) u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2509 49),Z6262,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),(R Z7128 u99 99),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u20 (R u18 Z973 18) 20),Z4865,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u40 Z1925 40),(R Z5534 u96 96),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2739 113),Z6556,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,Z7426,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R Z7587 u94 94),(R u65 Z19 65)⟩,⟨Z1141,(R Z4911 u76 76),Z1141,Z1141⟩,⟨Z1955,(R Z5569 u106 106),Z1955,Z1955⟩,⟨(R Z2801 u86 86),Z6628,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R Z7726 u94 94),(R u65 Z239 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5029 u76 76) u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2153,Z5777,Z2153,Z2153⟩,⟨Z3009,Z6843,Z3009,Z3009⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4288 u22 22) u86 86) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1497 u94 94),Z5166,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2340,(R Z6052 u70 70),Z2340,Z2340⟩,⟨Z3190,(R (R Z7024 u70 70) u116 116),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z743 79),Z4724,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1826,(R (R Z5377 u22 22) u86 86),Z1826,Z1826⟩,⟨(R u113 Z2540 113),Z6330,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,Z7165,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3718,(R Z7643 u99 99),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R (R Z4944 u22 22) u76 76) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R (R Z2025 u99 99) u104 104),Z5640,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u127 Z2849 127),Z6696,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4020,Z7747,(R u79 Z331 79)⟩,⟨Z1376,(R Z5055 u76 76),Z1376,Z1376⟩,⟨(R Z2237 u99 99),Z5808,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u127 Z3056 127),(R Z6882 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z576,Z4419,Z576,Z576⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5317 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2359 48),Z6112,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3224,Z7070,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z5396 u22 22) u86 86),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2594,Z6448,Z2594,Z2594⟩,⟨Z3452,(R Z7340 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,Z7666,(R u1 Z103 1)⟩,⟨Z1268,(R (R Z4980 u76 76) u96 96),Z1268,Z1268⟩,⟨(R u40 Z2053 40),(R Z5720 u96 96),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u49 Z2929 49),(R Z6768 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4088 u76 76),(R Z7775 u99 99),(R u1 Z414 1)⟩,⟨(R u20 Z1399 20),Z5103,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2256,(R Z5840 u106 106),Z2256,Z2256⟩,⟨Z3096,(R Z6931 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z646 79),Z4496,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5340 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6236,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3255 127),Z7114,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z934,(R Z4831 u106 106),Z934,Z934⟩,⟨Z1905,(R Z5488 u106 106),Z1905,Z1905⟩,⟨(R u49 Z2706 49),(R Z6514 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,(R Z7385 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3823,(R Z7691 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1295,(R (R Z5009 u76 76) u96 96),Z1295,Z1295⟩,⟨Z2137,Z5758,Z2137,Z2137⟩,⟨Z2977,Z6824,Z2977,Z2977⟩⟩,⟨⟨Z463,Z4168,(R Z7834 u116 116),Z463⟩,⟨Z1424,(R Z5143 u96 96),Z1424,Z1424⟩,⟨Z2302,Z5966,Z2302,Z2302⟩,⟨(R u63 Z3127 63),(R (R Z6991 u70 70) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z691,(R Z4624 u106 106),Z691,Z691⟩,⟨(R Z1763 u106 106),(R (R Z5360 u22 22) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2518 49),Z6274,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),(R Z7134 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u20 (R u18 Z985 18) 20),Z4871,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1929,Z5542,Z1929,Z1929⟩,⟨Z2750,Z6568,Z2750,Z2750⟩,⟨Z3613,Z7432,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,Z7619,(R u65 Z23 65)⟩,⟨(R Z1154 u24 24),(R Z4915 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1971 u104 104),(R Z5599 u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2805 u86 86),(R Z6664 u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z269,Z3881,(R (R Z7731 u94 94) u116 116),Z269⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5034 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2162,(R Z5789 u106 106),Z2162,Z2162⟩,⟨(R Z3015 u106 106),(R Z6851 u99 99),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4296 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,(R Z5172 u106 106),Z1504,Z1504⟩,⟨Z2344,(R (R Z6068 u70 70) u99 99),Z2344,Z2344⟩,⟨Z3197,(R (R Z7031 u70 70) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4740 u76 76) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1831 40),(R (R Z5382 u22 22) u86 86),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2544 49),Z6344,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,Z7172,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,Z7648,(R u1 Z42 1)⟩,⟨Z1236,(R (R (R Z4949 u22 22) u76 76) u86 86),Z1236,Z1236⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5660 u96 96),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2859,Z6712,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z4040,Z7757,(R u79 Z341 79)⟩,⟨Z1383,(R (R (R Z5077 u22 22) u86 86) u96 96),Z1383,Z1383⟩,⟨Z2242,Z5816,Z2242,Z2242⟩,⟨(R u127 Z3063 127),(R Z6896 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z586,Z4436,Z586,Z586⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5327 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 Z2363 48),(R Z6128 u94 94),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3228 u94 94),(R Z7096 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1873,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1873,Z1873⟩,⟨(R u113 Z2633 113),Z6462,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,(R Z7348 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3771,Z7677,(R u65 Z117 65)⟩,⟨Z1282,(R Z4988 u76 76),Z1282,Z1282⟩,⟨Z2095,(R (R Z5725 u96 96) u106 106),Z2095,Z2095⟩,⟨(R u113 Z2943 113),Z6777,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4100 u76 76),(R Z7793 u99 99),(R u1 Z426 1)⟩,⟨(R u20 Z1403 20),(R Z5108 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u48 Z2261 48),(R Z5846 u106 106),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3107,(R Z6972 u70 70),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z657 79),(R Z4544 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5344 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6246,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7118 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z962,(R Z4850 u96 96),Z962,Z962⟩,⟨Z1913,Z5519,Z1913,Z1913⟩,⟨(R u49 Z2717 49),(R (R Z6522 u94 94) u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3539,Z7390,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3847,(R Z7696 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨(R u18 Z1299 18),(R Z5013 u76 76),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2141,Z5762,Z2141,Z2141⟩,⟨Z2984,Z6828,Z2984,Z2984⟩⟩,⟨⟨Z475,(R (R Z4254 u22 22) u86 86),Z7839,Z475⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5148,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2313,Z5992,Z2313,Z2313⟩,⟨(R u63 Z3140 63),(R (R Z6998 u70 70) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,Z4648,Z704,Z704⟩,⟨Z1785,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1785,Z1785⟩,⟨(R u113 Z2527 113),(R Z6282 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R Z7144 u99 99),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z1044 u17 17) u22 22),(R Z4876 u106 106),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z1933,Z5551,Z1933,Z1933⟩,⟨(R Z2776 u22 22),(R Z6588 u99 99),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3618,(R Z7465 u116 116),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,Z7568,(R u1 Z4 1)⟩,⟨Z1069,Z4882,Z1069,Z1069⟩,⟨(R u40 Z1938 40),Z5558,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2782,Z6608,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z201 1),Z3860,(R (R Z7709 u94 94) u116 116),(R u1 Z201 1)⟩,⟨(R u18 Z1306 18),(R Z5020 u76 76),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2146,(R Z5768 u106 106),Z2146,Z2146⟩,⟨Z2990,(R Z6834 u94 94),Z2990,Z2990⟩⟩,⟨⟨Z484,(R (R (R Z4272 u22 22) u86 86) u96 96),(R Z7846 u116 116),Z484⟩,⟨Z1471,Z5157,Z1471,Z1471⟩,⟨Z2327,Z6016,Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R Z7010 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4666 u106 106),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u40 Z1819 40),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2532 113),Z6292,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,Z7158,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R Z7635 u94 94),(R u65 Z28 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5609,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u63 Z2826 63),Z6676,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3980,(R (R Z7738 u99 99) u116 116),Z300⟩,⟨Z1356,(R (R Z5040 u76 76) u106 106),Z1356,Z1356⟩,⟨(R Z2210 u47 47),(R Z5796 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3024 63),Z6862,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4312 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1513,Z5178,Z1513,Z1513⟩,⟨(R u48 Z2350 48),(R Z6088 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3208,(R Z7057 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z752 79),(R Z4757 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1836 40),(R (R Z5388 u22 22) u86 86),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2549 49),Z6420,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,(R Z7332 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,(R Z7655 u99 99),(R u65 Z65 65)⟩,⟨(R Z1259 u17 17),(R Z4969 u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u40 Z2040 40),(R Z5708 u96 96),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u88 Z2889 88),(R Z6727 u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z353,(R Z4064 u76 76),Z7762,Z353⟩,⟨Z1392,(R (R Z5082 u22 22) u86 86),Z1392,Z1392⟩,⟨(R u48 Z2248 48),(R Z5822 u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3085,(R Z6922 u70 70),Z3085,Z3085⟩⟩,⟨⟨Z591,Z4460,Z591,Z591⟩,⟨(R Z1627 u24 24),(R (R Z5332 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2368,Z6150,Z2368,Z2368⟩,⟨(R u127 Z3248 127),Z7106,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z4816,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1891,(R (R Z5411 u22 22) u86 86),Z1891,Z1891⟩,⟨(R u20 Z2657 20),(R Z6482 u116 116),(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3489,Z7354,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3795,(R Z7682 u116 116),(R u20 Z149 20)⟩,⟨Z1288,(R Z5001 u76 76),Z1288,Z1288⟩,⟨Z2121,(R Z5750 u96 96),Z2121,Z2121⟩,⟨(R u113 Z2955 113),(R Z6807 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4126 u22 22) u86 86),Z7808,(R u65 Z446 65)⟩,⟨(R u20 Z1408 20),Z5129,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5902,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R Z3118 u116 116),(R Z6980 u70 70),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z671,Z4592,Z671,Z671⟩,⟨Z1737,(R (R Z5351 u22 22) u86 86),Z1737,Z1737⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6256,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u63 Z3265 63),(R (R Z7125 u94 94) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z967 u84 84),Z4860,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1922,Z5531,Z1922,Z1922⟩,⟨(R u113 Z2732 113),Z6540,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3559,(R Z7396 u116 116),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R Z7583 u94 94),(R u1 Z9 1)⟩,⟨(R Z1074 u86 86),(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1942,Z5565,Z1942,Z1942⟩,⟨Z2793,(R Z6620 u116 116),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z233 65),Z3864,(R Z7723 u94 94),(R u65 Z233 65)⟩,⟨Z1318,(R Z5024 u76 76),Z1318,Z1318⟩,⟨Z2150,(R Z5773 u106 106),Z2150,Z2150⟩,⟨Z3002,(R Z6838 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4280 u22 22) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1494 u94 94),Z5162,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2331,(R Z6032 u70 70),Z2331,Z2331⟩,⟨(R u127 Z3166 127),(R Z7014 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4692,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1823 40),(R (R Z5374 u22 22) u86 86),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2536 113),(R Z6308 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,Z7162,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3704,(R (R Z7640 u94 94) u116 116),(R u65 Z34 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u40 Z1983 40),Z5629,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2841 127),Z6686,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4008 u96 96),Z7744,(R u15 Z318 15)⟩,⟨Z1370,(R Z5048 u76 76),Z1370,Z1370⟩,⟨Z2219,(R Z5801 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3049 127),(R Z6878 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4360,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1522 u22 22),Z5192,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2354,(R Z6100 u70 70),Z2354,Z2354⟩,⟨Z3215,Z7064,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z757 79),Z4763,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R Z5392 u22 22) u86 86),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u113 Z2573 113),Z6436,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3433,Z7337,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,Z7662,(R u1 Z92 1)⟩,⟨Z1264,(R Z4974 u76 76),Z1264,Z1264⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5715 u96 96),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u49 Z2920 49),Z6744,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4080 u76 76) u96 96),(R Z7766 u116 116),(R u88 Z396 88)⟩,⟨(R u20 Z1396 20),(R (R Z5087 u22 22) u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u48 Z2253 48),Z5835,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3092,(R Z6928 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z622 15),Z4484,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),(R (R Z5337 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2384,Z6164,Z2384,Z2384⟩,⟨(R u127 Z3252 127),Z7110,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z4820,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1899,Z5430,Z1899,Z1899⟩,⟨Z2700,(R (R Z6500 u94 94) u99 99),Z2700,Z2700⟩,⟨Z3496,(R (R Z7367 u99 99) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z163,Z3813,(R Z7686 u116 116),Z163⟩,⟨Z1292,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1292,Z1292⟩,⟨(R Z2133 u106 106),(R Z5754 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,(R Z6820 u99 99),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),Z4156,Z7813,(R u65 Z452 65)⟩,⟨(R u20 Z1412 20),(R Z5139 u96 96),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2295,(R Z5942 u116 116),Z2295,Z2295⟩,⟨(R Z3122 u116 116),(R (R Z6986 u70 70) u94 94),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z688,Z4611,Z688,Z688⟩,⟨(R Z1760 u106 106),(R (R Z5355 u22 22) u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2510 49),Z6264,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7131,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u20 (R u18 Z974 18) 20),Z4867,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R u40 Z1926 40),(R (R Z5535 u96 96) u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2743 113),(R Z6558 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3578,Z7429,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7593,(R u65 Z20 65)⟩,⟨Z1142,(R Z4912 u76 76),Z1142,Z1142⟩,⟨Z1956,(R Z5571 u106 106),Z1956,Z1956⟩,⟨(R Z2802 u86 86),Z6654,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z244 u70 70),Z3875,(R (R Z7727 u94 94) u116 116),(R Z244 u70 70)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5030 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2154,Z5778,Z2154,Z2154⟩,⟨(R Z3012 u106 106),Z6844,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4290 u22 22) u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1499,Z5167,Z1499,Z1499⟩,⟨Z2341,(R Z6056 u70 70),Z2341,Z2341⟩,⟨Z3194,(R Z7027 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z744 79),Z4728,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1828,(R (R Z5379 u22 22) u86 86),Z1828,Z1828⟩,⟨Z2541,Z6332,Z2541,Z2541⟩,⟨Z3359,Z7166,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z7644,(R u1 Z39 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2027 u104 104),Z5650,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2850 127),Z6700,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4024 u106 106),Z7754,(R u79 Z334 79)⟩,⟨Z1377,(R (R Z5074 u22 22) u86 86),Z1377,Z1377⟩,⟨Z2238,Z5810,Z2238,Z2238⟩,⟨(R u127 Z3057 127),(R Z6889 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z579,Z4424,Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2360 48),Z6120,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3225 u94 94),(R Z7071 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4789 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z5397 u22 22) u86 86) u106 106),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u49 Z2597 49),(R Z6452 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,Z7341,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,Z7673,(R u1 Z104 1)⟩,⟨Z1273,(R Z4981 u76 76),Z1273,Z1273⟩,⟨Z2083,(R Z5722 u96 96),Z2083,Z2083⟩,⟨(R u49 Z2930 49),Z6774,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4092 u76 76),(R Z7786 u99 99),(R u1 Z415 1)⟩,⟨Z1400,(R Z5104 u96 96),Z1400,Z1400⟩,⟨Z2258,(R Z5841 u106 106),Z2258,Z2258⟩,⟨Z3097,(R (R Z6943 u70 70) u116 116),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z647 79),Z4504,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5341 u22 22) u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6242,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3256 127),(R Z7115 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z935,(R Z4838 u96 96),Z935,Z935⟩,⟨Z1906,Z5509,Z1906,Z1906⟩,⟨(R u49 Z2707 49),(R Z6516 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,Z7387,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3830,(R Z7692 u94 94),(R Z190 u84 84)⟩,⟨(R u18 Z1296 18),(R (R Z5010 u76 76) u96 96),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2138,Z5759,Z2138,Z2138⟩,⟨Z2978,Z6825,Z2978,Z2978⟩⟩,⟨⟨Z471,Z4172,Z7835,Z471⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5145 u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2303,Z5968,Z2303,Z2303⟩,⟨(R u63 Z3128 63),(R Z6993 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z692,Z4628,Z692,Z692⟩,⟨Z1770,(R (R Z5361 u22 22) u86 86),Z1770,Z1770⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6276,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7135,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u20 (R u18 Z986 18) 20),Z4873,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z1930,Z5543,Z1930,Z1930⟩,⟨Z2753,(R Z6572 u99 99),Z2753,Z2753⟩,⟨Z3614,(R (R Z7441 u94 94) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,Z7623,(R u65 Z24 65)⟩,⟨(R u88 Z1156 88),(R Z4916 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5600 u96 96),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2806,Z6668,Z2806,Z2806⟩⟩,⟨⟨(R Z270 u22 22),Z3882,(R Z7732 u94 94),(R Z270 u22 22)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5035 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2189,Z5790,Z2189,Z2189⟩,⟨(R Z3016 u106 106),(R (R Z6853 u99 99) u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4302 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1506,(R Z5173 u106 106),Z1506,Z1506⟩,⟨Z2345,(R Z6072 u70 70),Z2345,Z2345⟩,⟨Z3198,(R Z7032 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z748 79),(R Z4742 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1832,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1832,Z1832⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6348,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3376,Z7295,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3733,(R Z7649 u116 116),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1241,(R (R (R Z4950 u22 22) u76 76) u86 86),Z1241,Z1241⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5661 u96 96),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u40 Z2871 40),(R Z6713 u70 70),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z343 79),Z4048,Z7758,(R u79 Z343 79)⟩,⟨Z1387,(R (R Z5078 u22 22) u86 86),Z1387,Z1387⟩,⟨(R u48 Z2243 48),(R Z5817 u106 106),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3071,(R (R Z6898 u70 70) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z587,Z4440,Z587,Z587⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5328 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 Z2364 48),Z6132,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3229 u94 94),Z7097,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4796 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1874,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1874,Z1874⟩,⟨(R u113 Z2635 113),Z6464,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,(R Z7349 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,Z7678,(R u65 Z126 65)⟩,⟨Z1283,(R Z4989 u76 76),Z1283,Z1283⟩,⟨Z2096,(R Z5729 u96 96),Z2096,Z2096⟩,⟨(R u113 Z2946 113),Z6781,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4104 u76 76),(R (R Z7794 u99 99) u116 116),(R u65 Z434 65)⟩,⟨Z1404,Z5110,Z1404,Z1404⟩,⟨Z2266,(R Z5850 u106 106),Z2266,Z2266⟩,⟨Z3109,(R Z6974 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z658 79),(R Z4548 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6248,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7119 u94 94) u99 99),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z963,(R Z4851 u96 96),Z963,Z963⟩,⟨Z1917,Z5520,Z1917,Z1917⟩,⟨(R u49 Z2718 49),(R (R Z6524 u94 94) u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3540,Z7391,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z194,Z3848,(R (R Z7700 u94 94) u99 99),Z194⟩,⟨(R u18 Z1302 18),(R (R Z5014 u76 76) u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2142,Z5763,Z2142,Z2142⟩,⟨Z2986,(R Z6829 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z478,(R (R Z4262 u22 22) u86 86),(R Z7841 u116 116),Z478⟩,⟨Z1447,Z5149,Z1447,Z1447⟩,⟨(R Z2317 u47 47),(R Z5996 u99 99),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3151 127),(R Z6999 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z710,(R Z4650 u106 106),Z710,Z710⟩,⟨Z1786,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1786,Z1786⟩,⟨(R u113 Z2528 113),(R Z6284 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7146,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z4877,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1934,(R Z5552 u106 106),Z1934,Z1934⟩,⟨(R Z2777 u22 22),(R (R Z6592 u99 99) u116 116),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3619,Z7475,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,Z7573,(R u1 Z5 1)⟩,⟨(R Z1070 u86 86),(R Z4883 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1939 40),(R Z5559 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2787,Z6610,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z206 1),Z3861,(R Z7718 u94 94),(R u1 Z206 1)⟩,⟨Z1307,(R Z5021 u76 76),Z1307,Z1307⟩,⟨Z2147,(R Z5769 u106 106),Z2147,Z2147⟩,⟨Z2992,(R Z6835 u94 94),Z2992,Z2992⟩⟩,⟨⟨Z491,(R (R Z4274 u22 22) u86 86),(R Z7847 u116 116),Z491⟩,⟨Z1490,(R Z5158 u106 106),Z1490,Z1490⟩,⟨Z2328,(R Z6020 u116 116),Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R Z7011 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4668 u106 106),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1820,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1820,Z1820⟩,⟨(R u113 Z2533 113),Z6300,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,Z7159,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,(R Z7637 u94 94),(R u65 Z29 65)⟩,⟨Z1167,(R (R (R Z4938 u22 22) u76 76) u86 86),Z1167,Z1167⟩,⟨Z1977,Z5614,Z1977,Z1977⟩,⟨(R u127 Z2834 127),(R Z6680 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z3986 u22 22) u86 86),(R Z7740 u99 99),(R u15 Z308 15)⟩,⟨Z1364,(R (R Z5041 u76 76) u106 106),Z1364,Z1364⟩,⟨(R Z2212 u47 47),(R Z5797 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3025 63),Z6870,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4332,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,Z5184,Z1516,Z1516⟩,⟨(R u48 Z2351 48),(R (R Z6090 u70 70) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3209,Z7058,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z753 79),Z4758,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1837 40),(R (R Z5389 u22 22) u86 86),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6428,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3418,Z7333,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R Z7656 u99 99),(R u65 Z70 65)⟩,⟨(R Z1260 u17 17),(R Z4970 u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5709 u96 96),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u88 Z2900 88),(R (R Z6728 u70 70) u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4068 u76 76),(R Z7763 u116 116),(R u40 Z366 40)⟩,⟨Z1393,(R (R Z5083 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u48 Z2249 48),Z5825,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3086,(R (R Z6923 u70 70) u99 99),Z3086,Z3086⟩⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨(R Z1628 u24 24),(R (R (R Z5333 u22 22) u86 86) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2373,Z6152,Z2373,Z2373⟩,⟨(R u127 Z3249 127),(R Z7107 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4817,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1893,(R (R Z5415 u22 22) u86 86),Z1893,Z1893⟩,⟨(R u20 Z2665 20),(R Z6484 u116 116),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3491,Z7356,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3800,Z7683,(R u20 Z158 20)⟩,⟨Z1289,(R (R Z5002 u76 76) u96 96),Z1289,Z1289⟩,⟨Z2122,(R Z5751 u96 96),Z2122,Z2122⟩,⟨(R u113 Z2956 113),Z6817,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4128 u22 22) u86 86),(R Z7809 u116 116),(R u65 Z447 65)⟩,⟨(R u20 Z1409 20),Z5135,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5914,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3119 u116 116),(R (R Z6982 u70 70) u94 94),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z677,(R Z4596 u106 106),Z677,Z677⟩,⟨Z1750,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1750,Z1750⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z6258 u99 99),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7126 u94 94),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z969,(R Z4861 u106 106),Z969,Z969⟩,⟨Z1923,(R Z5532 u96 96),Z1923,Z1923⟩,⟨(R u113 Z2733 113),Z6548,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3560,(R Z7423 u94 94),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z7584 u94 94),(R u1 Z12 1)⟩,⟨Z1075,(R Z4909 u76 76),Z1075,Z1075⟩,⟨Z1943,(R Z5566 u106 106),Z1943,Z1943⟩,⟨Z2796,Z6624,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R (R Z7724 u94 94) u116 116),(R u65 Z237 65)⟩,⟨Z1324,(R Z5026 u76 76),Z1324,Z1324⟩,⟨Z2151,Z5774,Z2151,Z2151⟩,⟨Z3004,(R Z6839 u99 99),Z3004,Z3004⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4282 u22 22) u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1495 u94 94),Z5164,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2338,(R Z6038 u70 70),Z2338,Z2338⟩,⟨Z3175,(R Z7015 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4700,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1824 40),(R (R (R Z5375 u22 22) u86 86) u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2537 113),Z6312,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,Z7163,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R Z7641 u94 94),(R u1 Z36 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R (R Z4942 u22 22) u76 76) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u40 Z1984 40),Z5630,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z2846 127),Z6688,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4012,(R Z7745 u116 116),(R u15 Z320 15)⟩,⟨Z1371,(R Z5050 u76 76),Z1371,Z1371⟩,⟨Z2225,Z5804,Z2225,Z2225⟩,⟨(R u127 Z3050 127),Z6880,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z567,Z4368,Z567,Z567⟩,⟨(R Z1525 u22 22),(R (R Z5315 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2355,Z6106,Z2355,Z2355⟩,⟨Z3217,(R Z7065 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z758,Z4767,Z758,Z758⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5394 u22 22) u86 86),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u113 Z2575 113),(R Z6440 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,Z7338,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R Z7664 u116 116),(R u1 Z100 1)⟩,⟨Z1265,(R Z4976 u76 76),Z1265,Z1265⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5717 u96 96),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u49 Z2921 49),Z6747,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4084 u76 76),(R Z7767 u116 116),(R (R Z401 u70 70) u104 104)⟩,⟨Z1397,Z5088,Z1397,Z1397⟩,⟨(R u48 Z2254 48),Z5836,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3094,(R (R Z6929 u70 70) u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z634 15),(R Z4488 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5338 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2394,Z6168,Z2394,Z2394⟩,⟨(R u127 Z3253 127),Z7112,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z917,Z4823,Z917,Z917⟩,⟨Z1900,(R Z5436 u106 106),Z1900,Z1900⟩,⟨(R u49 Z2701 49),(R Z6504 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3512,(R Z7374 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z174,Z3816,(R (R Z7688 u94 94) u99 99),Z174⟩,⟨(R u18 Z1293 18),(R (R Z5006 u76 76) u96 96),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2134 u106 106),Z5755,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2968,Z6821,Z2968,Z2968⟩⟩,⟨⟨Z455,Z4160,Z7814,Z455⟩,⟨Z1413,(R Z5140 u96 96),Z1413,Z1413⟩,⟨Z2300,(R Z5956 u70 70),Z2300,Z2300⟩,⟨(R Z3123 u116 116),(R (R Z6987 u70 70) u94 94),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z689,Z4612,Z689,Z689⟩,⟨Z1761,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1761,Z1761⟩,⟨(R u49 Z2514 49),Z6270,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),Z7132,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u20 Z980 20),Z4868,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u40 Z1927 40),(R Z5539 u96 96),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2744 113),(R Z6560 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3596,Z7430,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,Z7596,(R u65 Z21 65)⟩,⟨(R Z1150 u24 24),(R Z4913 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1958,Z5574,Z1958,Z1958⟩,⟨(R Z2803 u86 86),Z6656,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z262,Z3878,(R Z7729 u94 94),Z262⟩,⟨(R Z1337 u94 94),(R Z5031 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2155,Z5780,Z2155,Z2155⟩,⟨Z3013,(R Z6845 u116 116),Z3013,Z3013⟩⟩,⟨⟨Z512,(R (R Z4292 u22 22) u86 86),Z512,Z512⟩,⟨Z1501,Z5169,Z1501,Z1501⟩,⟨Z2342,(R (R Z6060 u70 70) u94 94),Z2342,Z2342⟩,⟨Z3195,(R (R Z7028 u70 70) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1829 40),(R (R Z5380 u22 22) u86 86),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2542 49),Z6336,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,Z7169,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,Z7646,(R u1 Z40 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R (R Z4946 u22 22) u76 76) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z2028 u99 99) u104 104),(R Z5654 u96 96),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R u127 Z2852 127),(R Z6704 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4028,Z7755,(R u79 Z335 79)⟩,⟨Z1381,(R (R Z5075 u22 22) u86 86),Z1381,Z1381⟩,⟨(R Z2240 u99 99),Z5814,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u127 Z3061 127),(R (R Z6890 u70 70) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z580,(R Z4428 u96 96),Z580,Z580⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5325 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 Z2361 48),Z6122,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3226 u94 94),Z7081,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z4790 u22 22) u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R (R Z5398 u22 22) u86 86) u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2598 49),Z6456,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,Z7342,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,Z7674,(R u65 Z115 65)⟩,⟨Z1274,(R Z4982 u76 76),Z1274,Z1274⟩,⟨Z2084,(R Z5723 u96 96),Z2084,Z2084⟩,⟨(R u49 Z2932 49),Z6775,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4096 u76 76) u106 106),(R Z7787 u99 99),(R u1 Z423 1)⟩,⟨Z1401,Z5105,Z1401,Z1401⟩,⟨(R u48 Z2259 48),(R Z5842 u106 106),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3100,(R (R Z6968 u70 70) u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z648 79),Z4512,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5342 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2399 u106 106),Z6244,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3257 127),Z7116,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z960,Z4848,Z960,Z960⟩,⟨Z1907,(R Z5510 u96 96),Z1907,Z1907⟩,⟨(R u49 Z2712 49),(R Z6520 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3536,Z7388,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3832,(R Z7693 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨(R u18 Z1297 18),(R (R Z5011 u76 76) u96 96),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2139,Z5760,Z2139,Z2139⟩,⟨Z2979,(R Z6826 u116 116),Z2979,Z2979⟩⟩,⟨⟨Z472,Z4180,Z7836,Z472⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5146 u96 96),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2304,Z5984,Z2304,Z2304⟩,⟨(R u63 Z3136 63),(R Z6996 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z694,Z4632,Z694,Z694⟩,⟨Z1782,(R (R Z5362 u22 22) u86 86),Z1782,Z1782⟩,⟨(R u113 Z2525 113),Z6278,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),Z7136,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z4874,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1931,(R Z5544 u106 106),Z1931,Z1931⟩,⟨Z2767,(R Z6580 u99 99),Z2767,Z2767⟩,⟨Z3615,Z7449,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,Z7626,(R u65 Z25 65)⟩,⟨(R u88 Z1158 88),(R Z4918 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5605 u96 96),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u63 Z2814 63),Z6670,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z271 u22 22),Z3885,(R Z7735 u99 99),(R Z271 u22 22)⟩,⟨Z1341,(R (R Z5036 u76 76) u106 106),Z1341,Z1341⟩,⟨Z2191,Z5791,Z2191,Z2191⟩,⟨(R Z3017 u106 106),(R Z6854 u99 99),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4304 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1507,(R Z5175 u106 106),Z1507,Z1507⟩,⟨Z2347,(R Z6080 u70 70),Z2347,Z2347⟩,⟨Z3199,(R (R Z7034 u70 70) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4744 u76 76) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1833,(R (R Z5384 u22 22) u86 86),Z1833,Z1833⟩,⟨(R u49 Z2546 49),(R Z6408 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,(R Z7296 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z7650,(R u1 Z44 1)⟩,⟨Z1242,(R (R (R Z4951 u22 22) u76 76) u86 86),Z1242,Z1242⟩,⟨(R u40 Z2037 40),Z5679,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u40 Z2873 40),(R Z6715 u70 70),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4052 u76 76),Z7759,(R u79 Z344 79)⟩,⟨Z1388,(R (R Z5079 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2245,(R Z5818 u106 106),Z2245,Z2245⟩,⟨Z3073,(R Z6900 u70 70),Z3073,Z3073⟩⟩,⟨⟨Z588,(R Z4444 u106 106),Z588,Z588⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5329 u22 22) u86 86) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2365,(R Z6136 u99 99),Z2365,Z2365⟩,⟨(R u63 Z3233 63),(R Z7098 u99 99),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z4797 u22 22) u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1879,(R (R Z5405 u22 22) u86 86),Z1879,Z1879⟩,⟨(R (R Z2645 u99 99) u116 116),Z6472,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3465,(R (R Z7350 u94 94) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R Z7679 u116 116),(R u65 Z128 65)⟩,⟨Z1285,(R Z4990 u76 76),Z1285,Z1285⟩,⟨Z2104,(R Z5730 u96 96),Z2104,Z2104⟩,⟨(R u113 Z2947 113),(R Z6782 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4112 u76 76),Z7803,(R u65 Z437 65)⟩,⟨(R u20 Z1405 20),Z5112,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2276,(R Z5852 u106 106),Z2276,Z2276⟩,⟨Z3110,(R Z6977 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z659 79),Z4560,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1733,(R (R Z5346 u22 22) u86 86),Z1733,Z1733⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6250 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7120 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4852 u96 96) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1918,Z5523,Z1918,Z1918⟩,⟨(R u49 Z2719 49),(R Z6528 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,(R Z7392 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3849,(R (R (R Z7702 u94 94) u99 99) u116 116),(R u1 Z195 1)⟩,⟨(R u18 Z1303 18),(R Z5015 u76 76),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2143,Z5765,Z2143,Z2143⟩,⟨Z2987,(R (R Z6830 u94 94) u99 99),Z2987,Z2987⟩⟩,⟨⟨Z480,(R (R Z4266 u22 22) u86 86),(R Z7843 u116 116),Z480⟩,⟨Z1452,(R Z5150 u106 106),Z1452,Z1452⟩,⟨(R Z2318 u47 47),Z6000,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3152 127),(R (R Z7004 u70 70) u99 99),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4652 u106 106),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1788,(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106),Z1788,Z1788⟩,⟨(R u113 Z2529 113),Z6286,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z7147,Z3317,Z3317⟩⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z4878,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u40 Z1935 40),Z5553,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2778 u22 22),(R Z6596 u99 99),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3620,Z7479,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R Z7575 u116 116),(R u1 Z7 1)⟩,⟨(R Z1071 u86 86),(R Z4884 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1940 40),Z5561,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2790,Z6612,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z213 1),Z3862,(R (R Z7720 u94 94) u116 116),(R u1 Z213 1)⟩,⟨(R u18 Z1308 18),(R (R Z5022 u76 76) u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2148,(R Z5771 u106 106),Z2148,Z2148⟩,⟨Z2995,(R (R Z6836 u94 94) u116 116),Z2995,Z2995⟩⟩,⟨⟨Z502,(R (R Z4276 u22 22) u86 86),(R Z7850 u116 116),Z502⟩,⟨Z1491,Z5159,Z1491,Z1491⟩,⟨Z2329,Z6024,Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R Z7012 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4672 u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1821,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1821,Z1821⟩,⟨(R u113 Z2534 113),Z6301,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3322,(R Z7160 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3701,(R Z7638 u94 94),(R u65 Z30 65)⟩,⟨Z1181,(R (R (R Z4939 u22 22) u76 76) u86 86),Z1181,Z1181⟩,⟨(R u40 Z1978 40),(R Z5618 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2837 127),Z6682,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3988 u22 22) u86 86),Z7742,(R u15 Z309 15)⟩,⟨Z1366,(R Z5044 u76 76),Z1366,Z1366⟩,⟨(R Z2214 u47 47),(R Z5799 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3037 63),Z6873,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4340,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1519,Z5186,Z1519,Z1519⟩,⟨(R u48 Z2352 48),(R (R Z6092 u70 70) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3211,Z7062,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z754 79),(R Z4761 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1838,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1838,Z1838⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6430,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3420,(R Z7334 u99 99),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3756,(R (R Z7657 u99 99) u116 116),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1261 u17 17),(R Z4971 u76 76),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R (R Z5710 u96 96) u106 106),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6736,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4072 u76 76),Z7764,(R u40 Z368 40)⟩,⟨Z1394,(R (R Z5085 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2251,Z5829,Z2251,Z2251⟩,⟨Z3088,(R Z6924 u70 70),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z620 15),Z4468,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1629,(R (R Z5334 u22 22) u86 86),Z1629,Z1629⟩,⟨Z2382,Z6156,Z2382,Z2382⟩,⟨(R u127 Z3250 127),Z7108,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4818,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1894,(R (R Z5416 u22 22) u86 86),Z1894,Z1894⟩,⟨(R u20 Z2667 20),Z6488,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3493,(R Z7359 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3810,Z7684,(R u20 Z160 20)⟩,⟨(R u18 Z1290 18),(R (R Z5003 u76 76) u96 96),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2130 u106 106),(R Z5752 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),(R Z6818 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4140,Z7810,(R u65 Z449 65)⟩,⟨Z1410,Z5136,Z1410,Z1410⟩,⟨(R (R Z2293 u76 76) u112 112),Z5922,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3120,(R (R (R Z6983 u70 70) u94 94) u99 99),Z3120,Z3120⟩⟩,⟨⟨Z681,Z4600,Z681,Z681⟩,⟨Z1751,(R (R Z5353 u22 22) u86 86),Z1751,Z1751⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6260 u99 99),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3268 63),(R Z7127 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u20 (R u18 Z972 18) 20),Z4863,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1924,(R Z5533 u96 96),Z1924,Z1924⟩,⟨(R u113 Z2738 113),Z6552,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,Z7424,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3645,(R (R Z7585 u94 94) u116 116),(R (R u1 Z18 1) u17 17)⟩,⟨Z1129,(R (R Z4910 u76 76) u96 96),Z1129,Z1129⟩,⟨Z1944,(R Z5567 u106 106),Z1944,Z1944⟩,⟨Z2800,Z6625,Z2800,Z2800⟩⟩,⟨⟨(R u65 Z238 65),Z3868,(R Z7725 u94 94),(R u65 Z238 65)⟩,⟨Z1330,(R Z5027 u76 76),Z1330,Z1330⟩,⟨Z2152,Z5776,Z2152,Z2152⟩,⟨Z3006,Z6842,Z3006,Z3006⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4284 u22 22) u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1496 u94 94),(R Z5165 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2339,(R Z6040 u70 70),Z2339,Z2339⟩,⟨Z3177,(R Z7022 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z742 79),Z4708,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1825 40),(R (R Z5376 u22 22) u86 86),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2538 113),(R Z6316 u99 99),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,(R Z7164 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R Z7642 u94 94),(R u1 Z37 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z4943 u22 22) u76 76) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5633 u106 106),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u127 Z2847 127),(R Z6692 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4016,Z7746,(R u79 Z328 79)⟩,⟨Z1375,(R Z5054 u76 76),Z1375,Z1375⟩,⟨(R Z2236 u99 99),Z5805,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u127 Z3051 127),(R Z6881 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z569,Z4400,Z569,Z569⟩,⟨Z1553,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1553,Z1553⟩,⟨Z2358,Z6108,Z2358,Z2358⟩,⟨Z3220,Z7067,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4785 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R Z5395 u22 22) u86 86),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6444,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3437,Z7339,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,Z7665,(R u1 Z101 1)⟩,⟨Z1267,(R Z4977 u76 76),Z1267,Z1267⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z5718 u96 96) u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u49 Z2926 49),Z6767,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z406,(R Z4086 u76 76),(R Z7770 u99 99),Z406⟩,⟨Z1398,Z5102,Z1398,Z1398⟩,⟨(R u48 Z2255 48),(R Z5838 u106 106),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3095,(R Z6930 u70 70),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z645 79),Z4492,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5339 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6234,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3254 127),Z7113,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u20 Z922 20),Z4825,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1901,Z5453,Z1901,Z1901⟩,⟨(R u49 Z2705 49),(R Z6512 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3517,Z7383,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z180,Z3817,(R Z7689 u94 94),Z180⟩,⟨Z1294,(R (R Z5007 u76 76) u96 96),Z1294,Z1294⟩,⟨Z2135,Z5756,Z2135,Z2135⟩,⟨Z2969,Z6823,Z2969,Z2969⟩⟩,⟨⟨Z459,(R Z4164 u106 106),Z7833,Z459⟩,⟨(R u20 Z1414 20),(R (R Z5141 u96 96) u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2301,Z5960,Z2301,Z2301⟩,⟨Z3124,(R (R (R Z6989 u70 70) u94 94) u116 116),Z3124,Z3124⟩⟩,⟨⟨Z690,Z4620,Z690,Z690⟩,⟨(R Z1762 u106 106),(R (R Z5358 u22 22) u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2515 49),Z6272,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7133,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u20 (R u18 Z984 18) 20),(R Z4869 u106 106),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R u40 Z1928 40),(R Z5540 u96 96),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2745 113),Z6564,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3602,(R Z7431 u116 116),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R Z7604 u99 99),(R u65 Z22 65)⟩,⟨(R Z1153 u24 24),(R (R Z4914 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1967,(R Z5598 u96 96),Z1967,Z1967⟩,⟨(R Z2804 u86 86),Z6660,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z268 u22 22),Z3880,(R (R Z7730 u94 94) u116 116),(R Z268 u22 22)⟩,⟨(R Z1338 u82 82),(R Z5033 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2156,Z5786,Z2156,Z2156⟩,⟨(R Z3014 u106 106),Z6847,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4294 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1503,Z5171,Z1503,Z1503⟩,⟨Z2343,(R Z6064 u70 70),Z2343,Z2343⟩,⟨Z3196,(R Z7029 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z746 79),(R Z4737 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1830 40),(R (R Z5381 u22 22) u86 86),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2543 49),(R Z6340 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3373,(R Z7171 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3724,Z7647,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1235,(R (R (R Z4947 u22 22) u76 76) u86 86),Z1235,Z1235⟩,⟨(R Z2029 u99 99),(R Z5655 u96 96),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2855,(R Z6708 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z4032,(R Z7756 u116 116),(R u79 Z340 79)⟩,⟨Z1382,(R (R Z5076 u22 22) u86 86),Z1382,Z1382⟩,⟨(R Z2241 u99 99),Z5815,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3062 127),(R Z6891 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z581,Z4432,Z581,Z581⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5326 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 Z2362 48),Z6124,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3227 u94 94),Z7095,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4791 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1871,Z1871⟩,⟨(R u49 Z2610 49),(R Z6460 u99 99),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R Z7343 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R Z7675 u116 116),(R u65 Z116 65)⟩,⟨Z1280,(R Z4983 u76 76),Z1280,Z1280⟩,⟨Z2086,(R Z5724 u96 96),Z2086,Z2086⟩,⟨(R u113 Z2940 113),(R Z6776 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4098 u76 76),(R (R Z7788 u99 99) u116 116),(R u1 Z424 1)⟩,⟨(R u20 Z1402 20),Z5106,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u48 Z2260 48),(R Z5845 u106 106),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3101,(R (R Z6971 u70 70) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z656 79),(R Z4524 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5343 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6245,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),Z7117,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z961,(R Z4849 u96 96),Z961,Z961⟩,⟨Z1912,Z5511,Z1912,Z1912⟩,⟨(R u49 Z2713 49),(R (R Z6521 u94 94) u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3538,(R Z7389 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3842,(R (R Z7694 u94 94) u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1298,(R Z5012 u76 76),Z1298,Z1298⟩,⟨Z2140,(R Z5761 u106 106),Z2140,Z2140⟩,⟨Z2981,Z6827,Z2981,Z2981⟩⟩,⟨⟨Z474,Z4188,(R Z7837 u116 116),Z474⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5147 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2312,(R Z5988 u94 94),Z2312,Z2312⟩,⟨(R u63 Z3138 63),(R Z6997 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z695,Z4640,Z695,Z695⟩,⟨Z1783,(R (R (R Z5363 u22 22) u86 86) u96 96),Z1783,Z1783⟩,⟨(R u113 Z2526 113),Z6280,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z7139 u99 99),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z1023,Z4875,Z1023,Z1023⟩,⟨Z1932,Z5548,Z1932,Z1932⟩,⟨Z2774,(R Z6584 u99 99),Z2774,Z2774⟩,⟨Z3616,(R Z7450 u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,Z7629,(R u65 Z26 65)⟩,⟨(R u88 Z1159 88),(R Z4919 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5606 u96 96),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u63 Z2815 63),Z6672,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z272 u22 22),Z3886,(R Z7736 u99 99),(R Z272 u22 22)⟩,⟨Z1343,(R (R Z5037 u76 76) u106 106),Z1343,Z1343⟩,⟨Z2203,Z5793,Z2203,Z2203⟩,⟨Z3018,(R Z6855 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4308 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,(R Z5176 u106 106),Z1510,Z1510⟩,⟨Z2348,(R Z6082 u70 70),Z2348,Z2348⟩,⟨Z3200,(R (R Z7035 u70 70) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4752 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1834,(R (R Z5385 u22 22) u86 86),Z1834,Z1834⟩,⟨(R u49 Z2547 49),Z6412,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,Z7320,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3737,Z7651,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1247,(R Z4966 u76 76),Z1247,Z1247⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5706,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u40 Z2876 40),(R Z6719 u70 70),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7760 u116 116),(R u79 Z346 79)⟩,⟨Z1389,(R (R Z5080 u22 22) u86 86),Z1389,Z1389⟩,⟨Z2246,(R Z5820 u106 106),Z2246,Z2246⟩,⟨Z3079,(R Z6920 u70 70),Z3079,Z3079⟩⟩,⟨⟨Z589,Z4448,Z589,Z589⟩,⟨Z1618,(R (R Z5330 u22 22) u86 86),Z1618,Z1618⟩,⟨Z2366,Z6140,Z2366,Z2366⟩,⟨(R u63 Z3237 63),Z7102,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z4798 u22 22) u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1885,(R (R Z5407 u22 22) u86 86),Z1885,Z1885⟩,⟨(R u20 Z2654 20),Z6474,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3467,(R Z7351 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3793,Z7680,(R Z139 u99 99)⟩,⟨Z1286,(R (R Z4991 u76 76) u96 96),Z1286,Z1286⟩,⟨Z2107,(R Z5731 u96 96),Z2107,Z2107⟩,⟨(R u113 Z2952 113),Z6785,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4116 u76 76),Z7804,(R u65 Z440 65)⟩,⟨Z1406,Z5114,Z1406,Z1406⟩,⟨(R (R Z2289 u106 106) u112 112),Z5860,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3113,(R Z6978 u70 70),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z660 79),Z4580,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1735,(R (R Z5349 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6252 u94 94),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3263 127),(R Z7122 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z965 u84 84),(R Z4858 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1919,(R Z5525 u106 106),Z1919,Z1919⟩,⟨(R u113 Z2727 113),(R Z6532 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3553,Z7394,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3854,(R Z7707 u94 94),(R u1 Z199 1)⟩,⟨Z1304,(R Z5018 u76 76),Z1304,Z1304⟩,⟨Z2144,Z5766,Z2144,Z2144⟩,⟨Z2988,(R Z6831 u94 94),Z2988,Z2988⟩⟩,⟨⟨Z481,(R (R (R Z4270 u22 22) u86 86) u96 96),Z7844,Z481⟩,⟨Z1455,Z5151,Z1455,Z1455⟩,⟨(R Z2319 u47 47),Z6008,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3153 127),(R (R (R Z7006 u70 70) u99 99) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4656 u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1789,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1789,Z1789⟩,⟨(R u113 Z2530 113),Z6288,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z7148,Z3318,Z3318⟩⟩,⟨⟨Z1063,Z4880,Z1063,Z1063⟩,⟨(R u40 Z1936 40),Z5554,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2779 u22 22),(R Z6597 u99 99),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3632,Z7485,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32867 ok32867)
