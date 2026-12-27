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
private def s29443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 61026049810447) (lf 136349911810076) (lf 61026049810447) (lf 61026049810447)) (node (lf 8929206034056095482002) (lf 1004418177973239864) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306045013) (lf 8117396146029278461990) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 109960827576452) (lf 12483584058) (lf 109960827576452) (lf 109960827576452)) (node (lf 135802102669491) (lf 13690896460) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278171) (lf 7748299118475156291592) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255135803) (lf 972878680487854136) (lf 8255135803) (lf 8255135803))) (node (node (lf 46732801187861) (lf 136352529055828) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681115941660810297348) (lf 8043744296414825070664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 81368558239756) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 945863680867319876) (lf 3252619) (lf 3252619))) (node (node (lf 990879889489084564) (lf 85767544340504) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5167996997) (lf 122607492284428) (lf 5167996997) (lf 5167996997)) (node (lf 68727060930637) (lf 765693307493105684) (lf 68727060930637) (lf 68727060930637)) (lf 3293509))) (node (node (node (lf 1597575) (lf 878297594512916496) (lf 1597575) (lf 1597575)) (node (lf 16107552912) (lf 927827290783072284) (lf 16107552912) (lf 16107552912)) (node (lf 64327403610133) (lf 1004418178778546244) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982863540) (lf 972868784883286054) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 81000833945388945089052676) (lf 16644595832) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 66524279136281) (lf 16912449620) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855771) (lf 6789167505832317108232) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 1062950674377523256) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838659603) (lf 6641530507245635469328) (lf 5838659603) (lf 5838659603)) (node (lf 1646665) (lf 9150548943038434689100) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 972870983906312204) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 134148204068934) (lf 3326229) (lf 3326229))) (node (node (lf 1826967) (lf 900818886352863256) (lf 1826967) (lf 1826967)) (node (lf 59928551661581) (lf 122605479100436) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416012) (lf 8117396136133673811988) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3293523))) (node (node (node (lf 4630683653) (lf 107214463729688) (lf 4630683653) (lf 4630683653)) (node (lf 8929061900174174208146) (lf 113261375242286) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804250415255) (lf 1004423676739420234) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 7453313361573549899818) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 878304194132918326) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550600218) (lf 918833285667848244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820749) (lf 8707691939896383438856) (lf 6241820749) (lf 6241820749)) (node (lf 1056887) (lf 1098979471933636664) (lf 1056887) (lf 1056887))) (node (node (lf 84628054252196339615170568) (lf 7527055287578597376016) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 5973286921) (lf 981902372551442516) (lf 5973286921) (lf 5973286921)) (node (lf 7047274535) (lf 990899676335603724) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 990910672257384536) (lf 3195173) (lf 3195173))) (node (node (lf 434181) (lf 963882476215304216) (lf 434181) (lf 434181)) (node (lf 130856783569098) (lf 122606687141926) (lf 130856783569098) (lf 130856783569098)) (node (lf 16040714415) (lf 945837291111759892) (lf 16040714415) (lf 16040714415)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 878297595318222876) (lf 11208417415) (lf 11208417415)) (node (lf 7852171285) (lf 113261912113206) (lf 7852171285) (lf 7852171285)) (node (lf 8120901717) (lf 1099000919389798492) (lf 8120901717) (lf 8120901717)) (node (lf 136905775325369) (lf 828760194950823986) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10134659219) (lf 927851487487967304) (lf 10134659219) (lf 10134659219)) (node (lf 1423205656064065564) (lf 8855364996966898057270) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 138553297944732) (lf 972852292208869384) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067569) (lf 1098999263142838332) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 9298077826646756917264) (lf 14698373275) (lf 14698373275)) (node (lf 99739700883462732043010058) (lf 122604673400840) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742795) (lf 120953259130892) (lf 7315742795) (lf 7315742795)) (lf 3359031)) (node (node (lf 7046750217) (lf 1117010363385823256) (lf 7046750217) (lf 7046750217)) (node (lf 598033) (lf 1062972119015325738) (lf 598033) (lf 598033)) (node (lf 7718199347) (lf 1098959680724336660) (lf 7718199347) (lf 7718199347)) (lf 3309933)))) (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 11142328850567594819598) (lf 8855247889082935050268) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369429) (lf 122608700391484) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187077582389300) (lf 945847186716327974) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 2885787659) (lf 13691805772) (lf 2885787659) (lf 2885787659)) (node (lf 135801968320663) (lf 136353133035596) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 9002677715489687502856) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980598971) (lf 882806686732550200) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980840616371454885892) (lf 1080983770423492698) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1026932878649893058) (lf 927853679062138956) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876131) (lf 1062930883167813644) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 9002983993249698086980) (lf 3326211) (lf 3326211))) (node (node (lf 270359) (lf 12080021528) (lf 270359) (lf 270359)) (node (lf 51132458688581) (lf 14965850124) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788191944845590604) (lf 801722102230433812) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3227975))) (node (node (node (lf 1335443) (lf 900827137522073616) (lf 1335443) (lf 1335443)) (node (lf 63225878454323) (lf 9150512887853136592924) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327135043605) (lf 1062972120760156228) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 9002956955159259398182) (lf 2023543) (lf 2023543))) (node (node (lf 9887797112474236461060) (lf 878304193596047406) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8120639513) (lf 136355548954736) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 6789203534629336137736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 8707773031077955321912) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282159239) (lf 8043483056850111528976) (lf 12282159239) (lf 12282159239)) (node (lf 40136939708425) (lf 9298276018015710412876) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 1098976173398310924) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 8117540281008563880010) (lf 3490073) (lf 3490073))) (node (node (lf 2214830105) (lf 900819985864507416) (lf 2214830105) (lf 2214830105)) (node (lf 130306960629963) (lf 1004418175557320724) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584211023) (lf 882786895388966932) (lf 7584211023) (lf 7584211023)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 112161125400600) (lf 13221666949) (lf 13221666949)) (node (lf 4094074931) (lf 109963242962996) (lf 4094074931) (lf 4094074931)) (node (lf 1108007568621101206) (lf 1099000918181838922) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 66528440295513) (lf 909820588183748650) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7600842263877932630150) (lf 107214598209590) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001260044443) (lf 927840484922605620) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241755165) (lf 909801896486076424) (lf 6241755165) (lf 6241755165)) (node (lf 2105595) (lf 107759119401020) (lf 2105595) (lf 2105595))) (node (node (lf 1946378251) (lf 7600869285471334072336) (lf 1946378251) (lf 1946378251)) (node (lf 118760746287240) (lf 1080983764853276756) (lf 118760746287240) (lf 118760746287240)) (node (lf 135255904018598) (lf 134148203790348) (lf 135255904018598) (lf 135255904018598)) (node (lf 3326245) (lf 1098999263142936668) (lf 3326245) (lf 3326245))) (node (node (lf 3691372583) (lf 113255335444504) (lf 3691372583) (lf 3691372583)) (node (lf 1071978770998050958) (lf 1004423674323501094) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8657969261) (lf 8117477200926966628372) (lf 8657969261) (lf 8657969261)) (lf 3162467))) (node (node (node (lf 1677860873) (lf 900827138327379996) (lf 1677860873) (lf 1677860873)) (node (lf 134702591025301) (lf 136351656640566) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973286937) (lf 666607512983797768) (lf 5973286937) (lf 5973286937)) (node (lf 141303956054201) (lf 1098976173398392882) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013723795) (lf 112163272949836) (lf 12013723795) (lf 12013723795)) (node (lf 1515681) (lf 7600977402648716738632) (lf 1515681) (lf 1515681)) (node (lf 1827031) (lf 9002920909869565952008) (lf 1827031) (lf 1827031)) (node (lf 1056881) (lf 972885277557702724) (lf 1056881) (lf 1056881))) (node (node (lf 33537319477261) (lf 8855364976076177129488) (lf 33537319477261) (lf 33537319477261)) (node (lf 129206509478091) (lf 122604673794056) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255266891) (lf 6789149498030877360148) (lf 8255266891) (lf 8255266891)) (lf 3522871)) (node (node (lf 1400875) (lf 1135039055815114776) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 122607492448306) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 7453250308979743342630) (lf 16443662515) (lf 16443662515)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 11745419407) (lf 900805693018800156) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158341) (lf 122610042732604) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320629) (lf 1062940778772791334) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476787339) (lf 1597524) (lf 11476787339) (lf 11476787339)) (node (lf 1107986675685179542) (lf 119860592590926) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12765696388745191309338) (lf 747672308961034248) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846119099) (lf 8117450199120411656248) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771907383428) (lf 702640708586242064) (lf 85771907383428) (lf 85771907383428)) (node (lf 1026932878448541828) (lf 9150512914241415659596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892515) (lf 91263491948556) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 1062957271447568452) (lf 3178765) (lf 3178765))) (node (node (lf 1319067) (lf 13690830872) (lf 1319067) (lf 1319067)) (node (lf 59928551710733) (lf 122610311200780) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 8707664924895688933396) (lf 139104127639757) (lf 139104127639757)) (lf 3195211))) (node (node (node (lf 872488965) (lf 963877532305375248) (lf 872488965) (lf 872488965)) (node (lf 102816619602099) (lf 1116978477548601372) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 122610042732614) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130803) (lf 9002983976757023670310) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301723147) (lf 981891932828155950) (lf 5301723147) (lf 5301723147)) (node (lf 16711622837) (lf 8855337970971087274030) (lf 16711622837) (lf 16711622837)) (node (lf 6241869909) (lf 828737102253850632) (lf 6241869909) (lf 6241869909)) (node (lf 139104664527069) (lf 9002956965054864048184) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13745439023113) (lf 100065222246416) (lf 13745439023113) (lf 13745439023113)) (node (lf 57730333745223) (lf 1117005965339295822) (lf 57730333745223) (lf 57730333745223)) (node (lf 958565) (lf 972878680487821324) (lf 958565) (lf 958565)) (node (lf 3522845) (lf 9003002010946742485066) (lf 3522845) (lf 3522845))) (node (node (lf 270361) (lf 102260219002904) (lf 270361) (lf 270361)) (node (lf 129756131049668) (lf 1062972117538930708) (lf 129756131049668) (lf 129756131049668)) (node (lf 16175194347) (lf 1062930883168141332) (lf 16175194347) (lf 16175194347)) (lf 3359067))) (node (node (node (lf 2617368583) (lf 117658683621400) (lf 2617368583) (lf 2617368583)) (node (lf 7852171315) (lf 117659824472116) (lf 7852171315) (lf 7852171315)) (node (lf 48934106603545) (lf 1062972121699680338) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926621024345) (lf 7969903260431649685546) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 9731956873) (lf 1135014320695902262) (lf 9731956873) (lf 9731956873)) (node (lf 137451504222362) (lf 963869282075836468) (lf 137451504222362) (lf 137451504222362)) (node (lf 68725718556701) (lf 1062924286098374664) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 111057654333500) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 7527172381168909221904) (lf 10537361555) (lf 10537361555)) (node (lf 118760746287240) (lf 1135043453861691476) (lf 118760746287240) (lf 118760746287240)) (node (lf 66528037642313) (lf 111057654333452) (lf 66528037642313) (lf 66528037642313)) (lf 3359023)) (node (node (lf 1035927981531652258) (lf 1117005965339246616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5302198289) (lf 1004400584847409194) (lf 5302198289) (lf 5302198289)) (node (lf 17248952557) (lf 945837292588253204) (lf 17248952557) (lf 17248952557)) (lf 3178857))) (node (node (node (lf 79791760533807327459983364) (lf 963877533110681628) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 134152566751380) (lf 136351925076026) (lf 134152566751380) (lf 134152566751380)) (node (lf 136354006221000) (lf 882780298318807048) (lf 136354006221000) (lf 136354006221000)) (node (lf 1121531563521802424) (lf 7969939293626715226162) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161436819) (lf 113262784577614) (lf 14161436819) (lf 14161436819)) (node (lf 581699) (lf 927851480038883400) (lf 581699) (lf 581699)) (node (lf 761889) (lf 990866691792273416) (lf 761889) (lf 761889)) (node (lf 17249018097) (lf 7748542345840383574084) (lf 17249018097) (lf 17249018097))) (node (node (lf 51131384569869) (lf 981863889644453904) (lf 51131384569869) (lf 51131384569869)) (node (lf 120410416439435) (lf 1004418174752014344) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726091) (lf 7969741118750436147220) (lf 15906726091) (lf 15906726091)) (lf 3277117)) (node (node (lf 1342130966965346314) (lf 102265050841116) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 102158438002440724053245970) (lf 1004423675128807474) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 801731997163995174) (lf 16846315699) (lf 16846315699)) (lf 3342709)))) (node (node (node (node (lf 1597573) (lf 107212047581200) (lf 1597573) (lf 1597573)) (node (lf 1433745) (lf 7896125283639350624284) (lf 1433745) (lf 1433745)) (node (lf 64327672078421) (lf 129757338239036) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641205941) (lf 8117450189224807006246) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624500363) (lf 14631329882) (lf 13624500363) (lf 13624500363)) (node (lf 31339772813337) (lf 14362001492) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139083) (lf 8117315064743311228936) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 909828284765225016) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 98966516703364) (lf 927820693310210064) (lf 98966516703364) (lf 98966516703364)) (node (lf 56630687883271) (lf 1080976068271833164) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990851) (lf 91266444738572) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 1098993765584617542) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 16107044888) (lf 1269911) (lf 1269911)) (node (lf 7315628109) (lf 1004393986301149204) (lf 7315628109) (lf 7315628109)) (node (lf 139104127590605) (lf 828743699994705940) (lf 139104127590605) (lf 139104127590605)) (lf 3211601))) (node (node (node (lf 1409392645) (lf 107212852920344) (lf 1409392645) (lf 1409392645)) (node (lf 133603213598867) (lf 9150666010240467468316) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104419557713788950) (lf 134148203790399) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577880279) (lf 7231925411090868355114) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 927848737702264884) (lf 9731956871) (lf 9731956871)) (node (lf 67624059232307) (lf 8855256909476329340980) (lf 67624059232307) (lf 67624059232307)) (node (lf 51133398294605) (lf 7748461248061741924360) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153060609606910172) (lf 9002983986652628320312) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 48929945329673) (lf 9664364560) (lf 48929945329673) (lf 48929945329673)) (node (lf 4899512329) (lf 9298140911126400680014) (lf 4899512329) (lf 4899512329)) (node (lf 16443547845) (lf 118753161871372) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 990907373722501202) (lf 3473695) (lf 3473695))) (node (node (lf 1319057) (lf 1080973869248479256) (lf 1319057) (lf 1319057)) (node (lf 5302214727) (lf 828753595129593894) (lf 5302214727) (lf 5302214727)) (node (lf 16040943823) (lf 7969876226739257507860) (lf 16040943823) (lf 16040943823)) (lf 3539291))) (node (node (node (lf 9597689991) (lf 136352529055768) (lf 9597689991) (lf 9597689991)) (node (lf 7852204085) (lf 138550545711156) (lf 7852204085) (lf 7852204085)) (node (lf 66526426882121) (lf 1062972122102333528) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445145505848) (lf 9003001993354556440618) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3422724115) (lf 963877535123947578) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860061) (lf 7896107283534492270646) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 7969876220142187741192) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 990910671452045372) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 7600977371862391160848) (lf 12550627475) (lf 12550627475)) (node (lf 58829979623499) (lf 122608700391487) (lf 58829979623499) (lf 58829979623499)) (node (lf 108807751488355205487820872) (lf 115455700910092) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162419)) (node (node (lf 466983) (lf 131948912214040) (lf 466983) (lf 466983)) (node (lf 630857) (lf 122606955577386) (lf 630857) (lf 630857)) (node (lf 7852679219) (lf 9002983966861419020308) (lf 7852679219) (lf 7852679219)) (lf 3178861))) (node (node (node (lf 900799099506311300) (lf 12080930868) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93696104730989123407855638) (lf 117661166649416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16644776136) (lf 6124985639985762959368) (lf 16644776136) (lf 16644776136)) (node (lf 8389615707) (lf 9003001997752602951730) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004497941) (lf 1135020368882270286) (lf 29139004497941) (lf 29139004497941)) (node (lf 1663171) (lf 963880277192114248) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 747678904554258444) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 8707773037675025088580) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 9298239956233342550032) (lf 121506572230805) (lf 121506572230805)) (node (lf 8634004080183119200394) (lf 1062972116733624328) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 9002758786880050085908) (lf 16846250187) (lf 16846250187)) (lf 3178821)) (node (node (lf 1053937981793255562) (lf 10469670940) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970954113218) (lf 122607895019576) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306159701) (lf 828753595599355942) (lf 66528306159701) (lf 66528306159701)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 11142112669538808283150) (lf 138548935098396) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133264076883) (lf 1004421476508172344) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528305913909) (lf 828753597881057318) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1138699) (lf 13423108168) (lf 1138699) (lf 1138699)) (node (lf 101717107859607) (lf 117661435084876) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978123) (lf 8117233999950018412552) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 990893079265771576) (lf 16980599027) (lf 16980599027))) (node (node (lf 83417800140907063963435012) (lf 138551552344148) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97926681115943859833552900) (lf 8855401035659521736776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 945837291111350284) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 9002956971651933814852) (lf 3285391) (lf 3285391))) (node (node (lf 120957017759898) (lf 981870486713761816) (lf 120957017759898) (lf 120957017759898)) (node (lf 6241755211) (lf 122607894986764) (lf 6241755211) (lf 6241755211)) (node (lf 110016824881924623630630988) (lf 9002776801278559600660) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342661))) (node (node (node (lf 1204363) (lf 878300893047848976) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 7896134290838605381660) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 1004421477313478724) (lf 64327672045637) (lf 64327672045637)) (node (lf 1117027414004498612) (lf 91266445000742) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9887797105876965343236) (lf 16912769148) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3825639449) (lf 131955757547606) (lf 3825639449) (lf 3825639449)) (node (lf 138003407790235) (lf 765686707470549000) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 1098979471933358136) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 7600761199080276983824) (lf 5838921751) (lf 5838921751)) (node (lf 4899528773) (lf 8855419052257054507084) (lf 4899528773) (lf 4899528773)) (node (lf 7852597349) (lf 93465468026892) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 7969939306820854759498) (lf 3375385) (lf 3375385))) (node (node (lf 1826959) (lf 98961684070424) (lf 1826959) (lf 1826959)) (node (lf 59929625468941) (lf 1004410478975811604) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135037413930598604) (lf 828743702276407316) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3424597))) (node (node (node (lf 565253) (lf 107214597963800) (lf 565253) (lf 565253)) (node (lf 8929061901273685835922) (lf 11677630510) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568621101266) (lf 122609103339594) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9150697582724241866934) (lf 7969822195638356869162) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 900827140072210486) (lf 11745222791) (lf 11745222791)) (node (lf 102816351084699) (lf 8043699249423435006004) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369941) (lf 9002839845076273135624) (lf 8389369941) (lf 8389369941)) (node (lf 1007735) (lf 945863679390810172) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107210760) (lf 7600842263873569800208) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7047028745) (lf 1080981565829988436) (lf 7047028745) (lf 7047028745)) (node (lf 6912794663) (lf 107759119400972) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 9003002018643323879512) (lf 3227941) (lf 3227941))) (node (node (lf 827445) (lf 981896874993221656) (lf 827445) (lf 827445)) (node (lf 122059683872910) (lf 1004413778718703654) (lf 122059683872910) (lf 122059683872910)) (node (lf 8855513644349823500462) (lf 1098959680724058132) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490145))) (node (node (node (lf 747680011046158471) (lf 878300893853155356) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 101716973740181) (lf 12214501430) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385241) (lf 129757338239080) (lf 5973385241) (lf 5973385241)) (node (lf 141303956283609) (lf 9002839868166017318962) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10403094675) (lf 1080973874818842696) (lf 10403094675) (lf 10403094675)) (node (lf 516155) (lf 8855401025763917086774) (lf 516155) (lf 516155)) (node (lf 1135028616763637916) (lf 74773770584072) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056893) (lf 129749620686908) (lf 1056893) (lf 1056893))) (node (node (lf 8043618171440365453450) (lf 927820693713305616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291179273090748661770) (lf 1004384089891045384) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 1062970465587003404) (lf 7315742763) (lf 7315742763)) (lf 3424567)) (node (node (lf 466953) (lf 1080983764853276696) (lf 466953) (lf 466953)) (node (lf 925713) (lf 1099000916034355242) (lf 925713) (lf 925713)) (node (lf 16577896691) (lf 9003074038853966594068) (lf 16577896691) (lf 16577896691)) (lf 3342701)))) (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 11745452199) (lf 7379517370382741323804) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 14965850172) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434528969722038816768052) (lf 972868784883204134) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5033271307) (lf 13825761358) (lf 5033271307) (lf 5033271307)) (node (lf 828762948696850582) (lf 138552156323916) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 67626072694811) (lf 6272640657369000624136) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846315739) (lf 7453367412465659838520) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516339626131) (lf 1135026965952036954) (lf 99516339626131) (lf 99516339626131)) (node (lf 918844288368394372) (lf 7896134317226884448332) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925351) (lf 1098959680723648524) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 990899677141106756) (lf 3211529) (lf 3211529))) (node (node (lf 221207) (lf 12214255640) (lf 221207) (lf 221207)) (node (lf 59928551710789) (lf 122609103093772) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314358860) (lf 7748434233061047418900) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3293511))) (node (node (node (lf 1597587) (lf 918841536031588368) (lf 1597587) (lf 1597587)) (node (lf 11289920813158069854226) (lf 963856087936303132) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 102762974726248130400632900) (lf 1099000917779185732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 8117540261217354580006) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 900827139535339566) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 138554572243056) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029609626) (lf 801715504489578504) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 9002920936257845018680) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642887) (lf 8855139796094808195088) (lf 14429642887) (lf 14429642887)) (node (lf 5973286983) (lf 963883575726997582) (lf 5973286983) (lf 5973286983)) (node (lf 7315693637) (lf 101159096745996) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 972888577166475338) (lf 3391773) (lf 3391773))) (node (node (lf 2214830097) (lf 918834384642424856) (lf 2214830097) (lf 2214830097)) (node (lf 130306960629957) (lf 1004421474092253204) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 81368558567444) (lf 7584210991) (lf 7584210991)) (lf 3490135))) (node (node (node (lf 107762072748165) (lf 112163272884248) (lf 107762072748165) (lf 107762072748165)) (node (lf 33538661834773) (lf 112162266251316) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553951382) (lf 1004421478253002834) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926621122665) (lf 93465468174378) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1187857) (lf 963877534855512118) (lf 1187857) (lf 1187857)) (node (lf 102816283967642) (lf 8043708256622689763380) (lf 102816283967642) (lf 102816283967642)) (node (lf 8389369885) (lf 945830694041911304) (lf 8389369885) (lf 8389369885)) (node (lf 2105591) (lf 1098986069003108412) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 810727103401459728) (lf 3959660571) (lf 3959660571)) (node (lf 13490487432) (lf 1117012562409111636) (lf 13490487432) (lf 13490487432)) (node (lf 7584161895) (lf 945866977925742604) (lf 7584161895) (lf 7584161895)) (lf 3162411)) (node (node (lf 6912598055) (lf 963883575726948376) (lf 6912598055) (lf 6912598055)) (node (lf 647245) (lf 122606687420454) (lf 647245) (lf 647245)) (node (lf 8657969257) (lf 9002920916466635718676) (lf 8657969257) (lf 8657969257)) (lf 3195235))) (node (node (node (lf 40133852274697) (lf 918841536836894748) (lf 40133852274697) (lf 40133852274697)) (node (lf 101167217918100) (lf 112162668904506) (lf 101167217918100) (lf 101167217918100)) (node (lf 8120901657) (lf 747672307484426248) (lf 8120901657) (lf 8120901657)) (node (lf 1153058410315284696) (lf 9002893911361545863218) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161207443) (lf 981896882039767116) (lf 14161207443) (lf 14161207443)) (node (lf 2105529) (lf 918844280784126024) (lf 2105529) (lf 2105529)) (node (lf 1827023) (lf 8117513223126915891208) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 990899676335620164) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 9150512881256066826256) (lf 33537050976269) (lf 33537050976269)) (node (lf 113813212455051) (lf 1004410478170505224) (lf 113813212455051) (lf 113813212455051)) (node (lf 7181262891) (lf 747678906030800916) (lf 7181262891) (lf 7181262891)) (lf 3359035)) (node (node (lf 32438747488267) (lf 95667980976156) (lf 32438747488267) (lf 32438747488267)) (node (lf 63228026216531) (lf 1004413779524010034) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 7969759143044550311974) (lf 16577880275) (lf 16577880275)) (lf 3178869)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 16040452263) (lf 8855337961075482624028) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 122610311200828) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 1098969576328626214) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624270987) (lf 14362632278) (lf 13624270987) (lf 13624270987)) (node (lf 1107986125593821334) (lf 131955220676686) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733439179) (lf 7231871349203642138632) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 882806689014251576) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 98966516703378) (lf 9663873040) (lf 98966516703378) (lf 98966516703378)) (node (lf 47834058006599) (lf 9298086866831360507980) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 882796790993436684) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 1098986069003403332) (lf 3244301) (lf 3244301))) (node (node (lf 1319063) (lf 13825064984) (lf 1319063) (lf 1319063)) (node (lf 6241755205) (lf 14966128652) (lf 6241755205) (lf 6241755205)) (node (lf 139104396091621) (lf 9002812830075578630164) (lf 139104396091621) (lf 139104396091621)) (lf 3244363))) (node (node (node (lf 1409359877) (lf 981891930814890000) (lf 1409359877) (lf 1409359877)) (node (lf 100617462112403) (lf 1134992876326518812) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426781003847) (lf 122610311200838) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130791) (lf 990883184466690086) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723143) (lf 1080971124630487086) (lf 5301723143) (lf 5301723143)) (node (lf 136351858475188) (lf 7600977388355065577518) (lf 136351858475188) (lf 136351858475188)) (node (lf 6241869901) (lf 7231952413996934955016) (lf 6241869901) (lf 6241869901)) (node (lf 9445872513900345131228) (lf 8117540271112959230008) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48929945346069) (lf 109960827043856) (lf 48929945346069) (lf 48929945346069)) (node (lf 57729259986953) (lf 1135020364117213262) (lf 57729259986953) (lf 57729259986953)) (node (lf 827461) (lf 990893079265738764) (lf 827461) (lf 827461)) (node (lf 3359007) (lf 8117540285406610391122) (lf 3359007) (lf 3359007))) (node (node (lf 270353) (lf 927851479636181016) (lf 270353) (lf 270353)) (node (lf 129757137707210) (lf 1099000914557960212) (lf 129757137707210) (lf 129757137707210)) (node (lf 16175194343) (lf 1098959680723976212) (lf 16175194343) (lf 16175194343)) (lf 3391835))) (node (node (node (lf 4764852231) (lf 117660831105048) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412501) (lf 119858847760436) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401673) (lf 1099000918718709842) (lf 5973401673) (lf 5973401673)) (node (lf 66527500640313) (lf 909820590197129258) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805715081) (lf 918841538850160698) (lf 10805715081) (lf 10805715081)) (node (lf 1126002723126591642) (lf 981883680853753908) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718491165) (lf 1098953083654209544) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 972892974139195452) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 7600959357463881646096) (lf 10537361547) (lf 10537361547)) (node (lf 1663051) (lf 9150666042126304673878) (lf 1663051) (lf 1663051)) (node (lf 8121098345) (lf 1062960569982205964) (lf 8121098345) (lf 8121098345)) (lf 3440943)) (node (node (lf 1035923583015338118) (lf 1135020364117164056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 925775) (lf 828755794152849450) (lf 925775) (lf 925775)) (node (lf 140753663541484) (lf 9002956945263654748180) (lf 140753663541484) (lf 140753663541484)) (lf 3211625))) (node (node (node (lf 110510650499207) (lf 981891931620196380) (lf 110510650499207) (lf 110510650499207)) (node (lf 134152768102548) (lf 112163608428616) (lf 134152768102548) (lf 134152768102548)) (node (lf 14564376776) (lf 909801896485683208) (lf 14564376776) (lf 14564376776)) (node (lf 1153058410315055288) (lf 9002956961756329164850) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7748434236364146507923) (lf 963883583041880142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 614467) (lf 8043708267617806041160) (lf 614467) (lf 614467)) (node (lf 1585337443753328672) (lf 9003001974662858768392) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2105593) (lf 7969903274725300846660) (lf 2105593) (lf 2105593))) (node (node (lf 85835946946058649289785356) (lf 1080943082922999824) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 129206509461643) (lf 1004421473286946824) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726059) (lf 8117315071340380995604) (lf 15906726059) (lf 15906726059)) (lf 3309885)) (node (node (lf 129205167022219) (lf 109961632350236) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438020455122562727954) (lf 122607492726834) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 9002812839971183280166) (lf 16309182643) (lf 16309182643)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 878287698908119056) (lf 1138823) (lf 1138823)) (node (lf 1974447) (lf 8043699236229295472668) (lf 1974447) (lf 1974447)) (node (lf 51133264076821) (lf 134155384815676) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104664461493) (lf 882796793409601574) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 909820593553129611) (lf 16107462768) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 66524279136309) (lf 14630469716) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733373595) (lf 747672311913824264) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 972878680487936056) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237015) (lf 79170474541072) (lf 1237015) (lf 1237015)) (node (lf 98531217821735768226848834) (lf 1117004865827668044) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990819) (lf 1062940778772611084) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 990910671452045382) (lf 3178773) (lf 3178773))) (node (node (lf 1269903) (lf 16643981336) (lf 1269903) (lf 1269903)) (node (lf 6241755149) (lf 1004396185324437524) (lf 6241755149) (lf 6241755149)) (node (lf 9298240007368016167116) (lf 7453313349478921994260) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3244369))) (node (node (node (lf 106501) (lf 1335320) (lf 106501) (lf 106501)) (node (lf 6863008549520194945170) (lf 98967723868206) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104419557713690646) (lf 134155384815686) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577880247) (lf 7748434245155675324458) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 963877534721294388) (lf 11745239183) (lf 11745239183)) (node (lf 67624059232299) (lf 7600959377255090946100) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718605909) (lf 7969822176946659196936) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054703836) (lf 990893080071340088) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84626873552489231146975240) (lf 131951059927056) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 57730333745221) (lf 9150666037728258162766) (lf 57730333745221) (lf 57730333745221)) (node (lf 134156258156740) (lf 6979813388) (lf 134156258156740) (lf 134156258156740)) (node (lf 3490079) (lf 9003002015344788996178) (lf 3490079) (lf 3490079))) (node (node (lf 1368227) (lf 1117002666804314136) (lf 1368227) (lf 1368227)) (node (lf 7449731147) (lf 1004403883113906214) (lf 7449731147) (lf 7449731147)) (node (lf 16040943791) (lf 8117450179329202356244) (lf 16040943791) (lf 16040943791)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 138551552344088) (lf 10134560903) (lf 10134560903)) (node (lf 4094074901) (lf 102266795671606) (lf 4094074901) (lf 4094074901)) (node (lf 48934106505241) (lf 1099000919121363032) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955257345633878072) (lf 828760191998033970) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5570207763) (lf 981891933633462330) (lf 5570207763) (lf 5570207763)) (node (lf 68723570810909) (lf 8855337975369133785142) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053652125) (lf 8117450172732132589576) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958111) (lf 118754235842620) (lf 1958111) (lf 1958111))) (node (node (lf 14698111123) (lf 918813494458548240) (lf 14698111123) (lf 14698111123)) (node (lf 58829979639883) (lf 122609103093823) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 990910671452045324) (lf 1925227) (lf 1925227)) (lf 3227955)) (node (node (lf 319497) (lf 136347495596056) (lf 319497) (lf 319497)) (node (lf 925773) (lf 1004421475568648234) (lf 925773) (lf 925773)) (node (lf 7986896979) (lf 990873288862040084) (lf 7986896979) (lf 7986896979)) (lf 3195245))) (node (node (node (lf 900799099506311300) (lf 13087703092) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93696104730989123407757334) (lf 131954818023496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 6789068426640514777096) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 1098976173398753330) (lf 8389615675) (lf 8389615675))) (node (node (lf 46731190542357) (lf 117660831105108) (lf 46731190542357) (lf 46731190542357)) (node (lf 1728707) (lf 1080973869248577608) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 828743699054886924) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 9002920942854914785348) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682645) (lf 10469212184) (lf 121506840682645) (lf 121506840682645)) (node (lf 8634058123378647646346) (lf 1099000913752653832) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 6789167512429386874900) (lf 16846250155) (lf 16846250155)) (lf 3195205)) (node (node (lf 1053944578863022218) (lf 117658213859356) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 1004410481391730744) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306159669) (lf 7453313359374526644262) (lf 66528306159669) (lf 66528306159669)) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 11142328850567594852390) (lf 7379481341585722294300) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972369477) (lf 122607895380024) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 8707691956389057855526) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1006739467) (lf 13423370312) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669479) (lf 119860458373196) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398212635) (lf 666607518621007880) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 101162049568824) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980732527781374738436) (lf 1080981571400237142) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 125907840344261) (lf 9150548940839411433544) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 972858889278226444) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 8117540277710028996676) (lf 3293443) (lf 3293443))) (node (node (lf 120956816408724) (lf 1080949679992307736) (lf 120956816408724) (lf 120956816408724)) (node (lf 7315497035) (lf 14965768204) (lf 7315497035) (lf 7315497035)) (node (lf 13429734148749317144652) (lf 801722101559345172) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3162439))) (node (node (node (lf 1335435) (lf 878301992559493136) (lf 1335435) (lf 1335435)) (node (lf 32439284441139) (lf 8043708243428550230044) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 1004423676336767044) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041812513980596) (lf 7969903258232626429990) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9887797112474236461066) (lf 16913031292) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8120639541) (lf 131956025983066) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675210) (lf 7453250292487068925960) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 7969903268128231079992) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 702640712344371216) (lf 12282159251) (lf 12282159251)) (node (lf 48933166964805) (lf 9298140910026889052236) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 972875381952888844) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 8117513259410799607882) (lf 3408153) (lf 3408153))) (node (node (lf 999887088542466190) (lf 981883680853491736) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 121509793849541) (lf 122605479182356) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135039063399366860) (lf 8707691946493453205524) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3359063))) (node (node (node (lf 10000343173) (lf 107214866432024) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 131953073193006) (lf 1482805) (lf 1482805)) (node (lf 999917878962176150) (lf 1062972121162809418) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2039929) (lf 828755796904312874) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 918841538581725238) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109995) (lf 8855355988668131672116) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820701) (lf 882780298319200264) (lf 6241820701) (lf 6241820701)) (node (lf 974959) (lf 972885277557686332) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107194376) (lf 7379508356586416799760) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 119310502109321) (lf 1117010363385823316) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 1062957271447273484) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 1062968266563846232) (lf 3260709) (lf 3260709))) (node (node (lf 160535408967684) (lf 1080976068271767576) (lf 160535408967684) (lf 160535408967684)) (node (lf 1071978770998050958) (lf 1004418176765280294) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 7748542319452104507412) (lf 1974385) (lf 1974385)) (lf 3514795))) (node (node (node (lf 1122313) (lf 878301993364799516) (lf 1122313) (lf 1122313)) (node (lf 134702591025331) (lf 117659958689846) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526426865689) (lf 134155384815720) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956283577) (lf 972875381952970802) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013707411) (lf 1117002671837872200) (lf 12013707411) (lf 12013707411)) (node (lf 516151) (lf 9150666024534118629430) (lf 516151) (lf 516151)) (node (lf 138553297830044) (lf 1098953083654291464) (lf 138553297830044) (lf 138553297830044)) (node (lf 8658034801) (lf 134148204068924) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 7896134284241535614992) (lf 1286173) (lf 1286173)) (node (lf 99740291233316286277107722) (lf 1004393985495842824) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960523) (lf 129749620686860) (lf 7449960523) (lf 7449960523)) (lf 3473719)) (node (node (lf 860217) (lf 1135026961187029016) (lf 860217) (lf 860217)) (node (lf 12396716463577138528272) (lf 122607492366386) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16846332147) (lf 6789167522324991524902) (lf 16846332147) (lf 16846332147)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 11745452175) (lf 819740899725983772) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045651) (lf 122609103093820) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676543674628493180980) (lf 990883183661121574) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 2885804043) (lf 13826023502) (lf 2885804043) (lf 2885804043)) (node (lf 1107986675685277862) (lf 13825114190) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12765561280206010400794) (lf 6567788562548890320904) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16846315707) (lf 7748515317645549535288) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626117) (lf 1117024662070427760) (lf 99516339626117) (lf 99516339626117)) (node (lf 8412634141899923931268) (lf 8043708269816829296716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 801731996492808204) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 8707854102468317904964) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 12482723864) (lf 188431) (lf 188431)) (node (lf 42336231399437) (lf 122609640030220) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 7969795161945964691476) (lf 139104396091627) (lf 139104396091627)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 927848735286345744) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11289920815357093109778) (lf 981870486714220572) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 102762974726248130400632852) (lf 122609103093830) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 972868785957175334) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 927848737299611694) (lf 3154255887) (lf 3154255887)) (node (lf 136901614297269) (lf 138555109113976) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956382669815962) (lf 801715507442368520) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 7969939296925250109496) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 95667175669776) (lf 14429905047) (lf 14429905047)) (node (lf 7047028807) (lf 981897974504915022) (lf 7047028807) (lf 7047028807)) (node (lf 893029) (lf 882806686598234124) (lf 893029) (lf 893029)) (node (lf 3440925) (lf 8707836091368343273546) (lf 3440925) (lf 3440925))) (node (node (lf 270365) (lf 1080963973643681816) (lf 270365) (lf 270365)) (node (lf 1062970472097464516) (lf 1004423673115541524) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449960527) (lf 972858889278554132) (lf 7449960527) (lf 7449960527)) (lf 3539287))) (node (node (node (lf 1105927) (lf 113262784528408) (lf 1105927) (lf 1105927)) (node (lf 64325524299827) (lf 113261777895476) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777753) (lf 1004423677276291154) (lf 1777753) (lf 1777753)) (node (lf 66528306077785) (lf 7453367404769078444074) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140957193) (lf 981891933365026870) (lf 1140957193) (lf 1140957193)) (node (lf 137451504287914) (lf 8855364995867386429492) (lf 137451504287914) (lf 137451504287914)) (node (lf 68725718556749) (lf 990866690986704904) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105583) (lf 118753161953340) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 8855247882485865283600) (lf 6107144219) (lf 6107144219)) (node (lf 118760746287240) (lf 1135026961187029076) (lf 118760746287240) (lf 118760746287240)) (node (lf 8121032807) (lf 972888576092618764) (lf 8121032807) (lf 8121032807)) (lf 3244331)) (node (node (lf 127005875298439) (lf 981897974504865816) (lf 127005875298439) (lf 127005875298439)) (node (lf 647241) (lf 1062972118746890278) (lf 647241) (lf 647241)) (node (lf 13577380161132323242088) (lf 7969939277134040809492) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3260771))) (node (node (node (lf 4899086345) (lf 927848736091652124) (lf 4899086345) (lf 4899086345)) (node (lf 134152768102578) (lf 113262180548666) (lf 134152768102578) (lf 134152768102578)) (node (lf 103972048106303450790821912) (lf 828737101985054728) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1153058410315284664) (lf 1098976173398474802) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013756563) (lf 1080976073842098252) (lf 12013756563) (lf 12013756563)) (node (lf 17181376672) (lf 8855355999663247949896) (lf 17181376672) (lf 17181376672)) (node (lf 761945) (lf 9002956938666584981512) (lf 761945) (lf 761945)) (node (lf 17249050865) (lf 107759119417412) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237020685) (lf 9298086833846011674640) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314784459) (lf 122604673875976) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040960235) (lf 7231871355800711905300) (lf 16040960235) (lf 16040960235)) (lf 3440955)) (node (node (lf 58827831894059) (lf 98966515908636) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033618214931) (lf 1004418177570586674) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 765703203097755686) (lf 16577880243) (lf 16577880243)) (lf 3277173)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 16040452239) (lf 7600977378459460927516) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158293) (lf 6979838012) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 7453367402570055188518) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476885643) (lf 14362894422) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 136353267253326) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 747672309632122888) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 8707746009480191049784) (lf 2072701) (lf 2072701))) (node (node (lf 98966046916740) (lf 810727101253746704) (lf 98966046916740) (lf 98966046916740)) (node (lf 56630687948871) (lf 963882476215369804) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925315) (lf 945847186716147724) (lf 1925315) (lf 1925315)) (node (lf 3260685) (lf 945866977925742662) (lf 3260685) (lf 3260685))) (node (node (lf 1319055) (lf 688152) (lf 1319055) (lf 1319055)) (node (lf 7315497029) (lf 129757338238988) (lf 7315497029) (lf 7315497029)) (node (lf 132507057823949) (lf 828743699323617300) (lf 132507057823949) (lf 132507057823949)) (lf 3293515))) (node (node (node (lf 73733) (lf 1080971122617221136) (lf 73733) (lf 73733)) (node (lf 133602945179827) (lf 8043744272225569259548) (lf 133602945179827) (lf 133602945179827)) (node (lf 47834326425623) (lf 14966128710) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130775) (lf 1062940778773151782) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 1135014320159031342) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 7379517383576880857140) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 828737102924939272) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606975724) (lf 972878681561825336) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 18143619751945) (lf 112159850332176) (lf 18143619751945) (lf 18143619751945)) (node (lf 5973286981) (lf 8855401038958056620110) (lf 5973286981) (lf 5973286981)) (node (lf 16443613413) (lf 101162049536012) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 972892975212986450) (lf 3408159) (lf 3408159))) (node (node (lf 10805813393) (lf 109956800512024) (lf 10805813393) (lf 10805813393)) (node (lf 129757137707204) (lf 1004396186532397094) (lf 129757137707204) (lf 129757137707204)) (node (lf 16175194319) (lf 882786895523250196) (lf 16175194319) (lf 16175194319)) (lf 3440987))) (node (node (node (lf 4764917767) (lf 119859854393368) (lf 4764917767) (lf 4764917767)) (node (lf 4094107701) (lf 131953475846196) (lf 4094107701) (lf 4094107701)) (node (lf 8120901719) (lf 1004423677678944344) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950812216) (lf 8117540263416377835562) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 87970662170760) (lf 927848738104918074) (lf 87970662170760) (lf 87970662170760)) (node (lf 33539064504349) (lf 1080962874132299828) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766861) (lf 882780298453483528) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056415) (lf 115455700910140) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 900799095949033488) (lf 12550643867) (lf 12550643867)) (node (lf 50033081294923) (lf 122605479125012) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584161865) (lf 1098989367538040844) (lf 7584161865) (lf 7584161865)) (lf 3457327)) (node (node (lf 1035927981061849222) (lf 117653516222488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 647185) (lf 122606955495466) (lf 647185) (lf 647185)) (node (lf 1990771) (lf 8117540251321749930004) (lf 1990771) (lf 1990771)) (lf 3228009))) (node (node (node (lf 110510650499205) (lf 1135014318951071772) (lf 110510650499205) (lf 110510650499205)) (node (lf 1499191) (lf 113263120072776) (lf 1499191) (lf 1499191)) (node (lf 16644776150) (lf 990866690986311688) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410180837560) (lf 972875383026942002) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1220629) (lf 981897981551394894) (lf 1220629) (lf 1220629)) (node (lf 680003) (lf 8855365006862502707272) (lf 680003) (lf 680003)) (node (lf 843877) (lf 1062924286098735112) (lf 843877) (lf 843877)) (node (lf 2105585) (lf 8117477227315245695044) (lf 2105585) (lf 2105585))) (node (node (lf 85837127537679366701088780) (lf 1134986279256752144) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8634058124478226456770) (lf 1004423672310235144) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 747678908983590932) (lf 16040943819) (lf 16040943819)) (lf 3350935)) (node (node (lf 837765199679471754) (lf 112160655638556) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361377491) (lf 1062972119552196658) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 828753594928267302) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (node (lf 16174669969) (lf 8855355975473992138780) (lf 16174669969) (lf 16174669969)) (node (lf 64327403610181) (lf 122608700407876) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982863588) (lf 8707745999584586399782) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 42333143965709) (lf 16107724912) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 16107044948) (lf 3825655833) (lf 3825655833)) (node (lf 138003407855819) (lf 8707610875103090622472) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 990893079265853496) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 1080943082922508304) (lf 3691192343) (lf 3691192343)) (node (lf 98531217785703672605851654) (lf 1135019264605585484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 1098969576328445964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 118754235842630) (lf 3277077) (lf 3277077))) (node (node (lf 1826971) (lf 16912449560) (lf 1826971) (lf 1826971)) (node (lf 7315496973) (lf 1004400583371014164) (lf 7315496973) (lf 7315496973)) (node (lf 1135039063399416036) (lf 7748461254658811691028) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162451))) (node (node (node (lf 4630618117) (lf 1597464) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273753084066) (lf 102266258800686) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804250415315) (lf 1004418179181199434) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 9002812842170206535722) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 981891933230809140) (lf 13892722831) (lf 13892722831)) (node (lf 67623924949035) (lf 8855337974269622157364) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294557) (lf 8117396129536604045320) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609204256988) (lf 9003002001051137835064) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 84628054144109948558278664) (lf 136349106503696) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 57729259970569) (lf 9298239990318203011150) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 909834881834975244) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 1062964968028962898) (lf 3522847) (lf 3522847))) (node (node (lf 1400995) (lf 927853678659469336) (lf 1400995) (lf 1400995)) (node (lf 7449731143) (lf 122606687060006) (lf 7449731143) (lf 7449731143)) (node (lf 16040911055) (lf 882786897804951572) (lf 16040911055) (lf 16040911055)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (node (lf 7852236853) (lf 109963377180726) (lf 7852236853) (lf 7852236853)) (node (lf 66526426882073) (lf 122610311299164) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775554777) (lf 7231952437086679138354) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5570256915) (lf 1080971125435793466) (lf 5570256915) (lf 5570256915)) (node (lf 1423171021246464028) (lf 9150503894947532996662) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 138553297944780) (lf 882780300735184904) (lf 138553297944780) (lf 138553297944780)) (node (lf 1153058960071049438) (lf 1098997064119550012) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 12550627467) (lf 8855355968876922372112) (lf 12550627467) (lf 12550627467)) (node (lf 50033081278475) (lf 122609640030271) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449976939) (lf 118754235842572) (lf 7449976939) (lf 7449976939)) (lf 3277107)) (node (node (lf 860199) (lf 138546787287064) (lf 860199) (lf 860199)) (node (lf 630801) (lf 1004423674591936554) (lf 630801) (lf 630801)) (node (lf 8255332435) (lf 9003001981259928535060) (lf 8255332435) (lf 8255332435)) (lf 3244397))) (node (node (node (lf 109960357789828) (lf 12215148598) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957927) (lf 136352864600136) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 666607515668217864) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332443) (lf 9003074055346641010738) (lf 8255332443) (lf 8255332443))) (node (node (lf 46730922074117) (lf 119859854393428) (lf 46730922074117) (lf 46730922074117)) (node (lf 1613893) (lf 1117002666804412488) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 81367887151116) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 7969939303522319876164) (lf 3219847) (lf 3219847))) (node (node (lf 87971467575444) (lf 918820090991050776) (lf 87971467575444) (lf 87971467575444)) (node (lf 8634058124478159274122) (lf 122605478772748) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 765693304540315668) (lf 15772246187) (lf 15772246187)) (lf 3227973)) (node (node (lf 8633913991695749628042) (lf 119857237147676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 122607895101496) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867093) (lf 7748461264554416341030) (lf 68727597867093) (lf 68727597867093)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (node (lf 11142328850567594852366) (lf 783712102706954268) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610195) (lf 1062972119954849848) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187077582389332) (lf 882796790993616934) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1812045835) (lf 13691543628) (lf 1812045835) (lf 1812045835)) (node (lf 100617327796375) (lf 131955086458956) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694859) (lf 8707529810309797806088) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 1098979471933276216) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980840614172431630340) (lf 1135024766928781398) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 112713432342661) (lf 9150666034429723279432) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 81370839941132) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 972885278631592004) (lf 3318163) (lf 3318163))) (node (node (lf 120957017759892) (lf 1134992876326060056) (lf 120957017759892) (lf 120957017759892)) (node (lf 5167996941) (lf 122608700391436) (lf 5167996941) (lf 5167996941)) (node (lf 13429788193594314408012) (lf 7231925398996240449556) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3211591))) (node (node (node (lf 1597579) (lf 878304191582781456) (lf 1597579) (lf 1597579)) (node (lf 32439150206995) (lf 8855364982673246896156) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327672045589) (lf 122608700686404) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982748852) (lf 909818391173873702) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 9887797112474035109892) (lf 878301994572759086) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 66524279119897) (lf 138553095848026) (lf 66524279119897) (lf 66524279119897)) (node (lf 8191345281055680184474) (lf 765686710423339016) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 909828286778523704) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 7895909104260166680592) (lf 14429642899) (lf 14429642899)) (node (lf 57729259987013) (lf 9150666036628746534988) (lf 57729259987013) (lf 57729259987013)) (node (lf 860261) (lf 97863514603532) (lf 860261) (lf 860261)) (node (lf 3424537) (lf 9002956974950468698186) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 1080962874132037656) (lf 1318945) (lf 1318945)) (node (lf 130305886871749) (lf 1004413777510744084) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 9002839851673342902292) (lf 1957999) (lf 1957999)) (lf 3408215))) (node (node (node (lf 13221568645) (lf 109964249595928) (lf 13221568645) (lf 13221568645)) (node (lf 3825639475) (lf 100067638165556) (lf 3825639475) (lf 3825639475)) (node (lf 9076798002144061571222) (lf 1098989367538040895) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393833) (lf 8707691958588081111082) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892968591) (lf 927848737836482614) (lf 13892968591) (lf 13892968591)) (node (lf 138001260109979) (lf 9298077846437966217268) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369933) (lf 74771488800776) (lf 8389369933) (lf 8389369933)) (node (lf 14093889000144529899582) (lf 990899676335603772) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1269787) (lf 7527082309176361648144) (lf 1269787) (lf 1269787)) (node (lf 14497161412) (lf 1135024762163740756) (lf 14497161412) (lf 14497161412)) (node (lf 16577781927) (lf 6979895308) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 1098997064119681112) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 1117004865827602456) (lf 1368103) (lf 1368103)) (node (lf 130856783569038) (lf 1004421475300212774) (lf 130856783569038) (lf 130856783569038)) (node (lf 7584194665) (lf 7969903248337021779988) (lf 7584194665) (lf 7584194665)) (lf 3539297))) (node (node (node (lf 1677795335) (lf 878304192388087836) (lf 1677795335) (lf 1677795335)) (node (lf 134702322573461) (lf 131953610063926) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901705) (lf 1099008066416705644) (lf 8120901705) (lf 8120901705)) (node (lf 136905641107641) (lf 97863514685490) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161191059) (lf 927853686511222860) (lf 14161191059) (lf 14161191059)) (node (lf 516143) (lf 9298276005921082507318) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 909801898499457032) (lf 1827035) (lf 1827035)) (node (lf 1056889) (lf 945863679390826564) (lf 1056889) (lf 1056889))) (node (node (lf 33537051025421) (lf 8043708236831480463376) (lf 33537051025421) (lf 33537051025421)) (node (lf 120410416455883) (lf 1004403881100640264) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960491) (lf 134148204068876) (lf 7449960491) (lf 7449960491)) (lf 3506487)) (node (node (lf 860169) (lf 1117024657037197336) (lf 860169) (lf 860169)) (node (lf 1728595) (lf 1004410480989077554) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 765703200144965670) (lf 16443662547) (lf 16443662547)) (lf 3441009)))) (node (node (node (node (lf 9518817189505810874372) (lf 3408255) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 16040452267) (lf 7600959364060951412764) (lf 16040452267) (lf 16040452267)) (node (lf 51132995624981) (lf 122609640030268) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028083) (lf 91266444918822) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033517067) (lf 1335380) (lf 5033517067) (lf 5033517067)) (node (lf 1107986675685277846) (lf 117661569302606) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12765696388745191374874) (lf 6789149491433807593480) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846250203) (lf 7969876246530466807864) (lf 16846250203) (lf 16846250203))) (node (node (lf 810733704834072708) (lf 1135039060579942512) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1026930679425286276) (lf 8855365009061525962828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892547) (lf 828753594659684364) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 9003002007648207601732) (lf 3326217) (lf 3326217))) (node (node (lf 10551816850932691550222) (lf 13422362648) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 51132458688525) (lf 122610042732556) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507057873101) (lf 801722104512135188) (lf 132507057873101) (lf 132507057873101)) (lf 3162443))) (node (node (node (lf 1089541) (lf 107212048072720) (lf 1089541) (lf 1089541)) (node (lf 11289920815357227327506) (lf 1080949679992766492) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1761367) (lf 122609640030278) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 8707836071577133973542) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 107214061338670) (lf 5301739535) (lf 5301739535)) (node (lf 16711622839) (lf 810743596075876398) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 9002812823478508863496) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 945857083797553208) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963870385950048390) (lf 98965710602256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4899528713) (lf 1080977167783460942) (lf 4899528713) (lf 4899528713)) (node (lf 7852564549) (lf 909828284765110284) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 9002983996548232970314) (lf 3490077) (lf 3490077))) (node (node (lf 2214797329) (lf 1116992771199516696) (lf 2214797329) (lf 2214797329)) (node (lf 120960038027460) (lf 122605479460884) (lf 120960038027460) (lf 120960038027460)) (node (lf 7449731119) (lf 81370840268820) (lf 7449731119) (lf 7449731119)) (lf 3277145))) (node (node (node (lf 4764803079) (lf 13086916632) (lf 4764803079) (lf 4764803079)) (node (lf 3557187605) (lf 12080283700) (lf 3557187605) (lf 3557187605)) (node (lf 5973401685) (lf 122609640210514) (lf 5973401685) (lf 5973401685)) (node (lf 66528306077753) (lf 882798992432857130) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2214731789) (lf 1080971125167358006) (lf 2214731789) (lf 2214731789)) (node (lf 137451504287898) (lf 9298086853637220974644) (lf 137451504287898) (lf 137451504287898)) (node (lf 51132995575837) (lf 74773770502152) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105567) (lf 6979895356) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 9297969740255699828752) (lf 6107389979) (lf 6107389979)) (node (lf 14497161352) (lf 1117024657037197396) (lf 14497161352) (lf 14497161352)) (node (lf 7047274569) (lf 990902974870536204) (lf 7047274569) (lf 7047274569)) (lf 3309867)) (node (node (lf 819750800901554310) (lf 1080977167783411736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7583948873) (lf 1099000915765919782) (lf 7583948873) (lf 7583948873)) (node (lf 16175194349) (lf 8117513229723985657876) (lf 16175194349) (lf 16175194349)) (lf 3309923))) (node (node (node (lf 4899151881) (lf 107212853379100) (lf 4899151881) (lf 4899151881)) (node (lf 1098979476296319124) (lf 131953878499386) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136903762043081) (lf 74770817318920) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445854497302812229816) (lf 9002920932959310135346) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161240211) (lf 1135019269370642508) (lf 14161240211) (lf 14161240211)) (node (lf 565315) (lf 9150503904843137646664) (lf 565315) (lf 565315)) (node (lf 1056861) (lf 972852293282758664) (lf 1056861) (lf 1056861)) (node (lf 2105597) (lf 1098986069003124804) (lf 2105597) (lf 2105597))) (node (node (lf 51131384569877) (lf 963849490866536464) (lf 51131384569877) (lf 51131384569877)) (node (lf 120410282221707) (lf 1004413776705437704) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846266603) (lf 7748380189865518874644) (lf 16846266603) (lf 16846266603)) (lf 3522875)) (node (node (lf 1342130966160039946) (lf 100066027552796) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 102158438020456222141603906) (lf 1004421476105519154) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 6789203551122010554406) (lf 16846315731) (lf 16846315731)) (lf 3309941)))) (node (node (node (node (lf 1335429) (lf 1335363) (lf 1335429) (lf 1335429)) (node (lf 1071952929991475342) (lf 918820091528314908) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51133264076869) (lf 14966128700) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028021) (lf 7748515307749944885286) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624369291) (lf 14631067738) (lf 13624369291) (lf 13624369291)) (node (lf 3825655861) (lf 138552290541646) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439131) (lf 7969741112153366380552) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 9002893914660080746552) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 810733704834072708) (lf 918813493921251344) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 47834057990151) (lf 981896874993287244) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925283) (lf 972868784883023884) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 1098989367538040902) (lf 3293453) (lf 3293453))) (node (node (lf 1826977) (lf 14362001432) (lf 1826977) (lf 1826977)) (node (lf 5167947789) (lf 134155384815628) (lf 5167947789) (lf 5167947789)) (node (lf 139104396091597) (lf 7231952420594004721684) (lf 139104396091597) (lf 139104396091597)) (lf 3342667))) (node (node (node (lf 4630585349) (lf 1135014318145765392) (lf 4630585349) (lf 4630585349)) (node (lf 133603213615283) (lf 9298140883638609985564) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104419557713788998) (lf 129757338239046) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712130743) (lf 1098969576328986662) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 878301994975412276) (lf 9731956875) (lf 9731956875)) (node (lf 33539064487979) (lf 819754093865517108) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869853) (lf 7453313342881852227592) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975708) (lf 8707836081472738623544) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 31337759285257) (lf 113259361976336) (lf 31337759285257) (lf 31337759285257)) (node (lf 7047028805) (lf 8855419053356566134862) (lf 7047028805) (lf 7047028805)) (node (lf 15906676933) (lf 1062950674377408524) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 9002984000946279481426) (lf 3440927) (lf 3440927))) (node (node (lf 1319069) (lf 963880277192015896) (lf 1319069) (lf 1319069)) (node (lf 1695823) (lf 1004400584578973734) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 7748515297854340235284) (lf 16175194287) (lf 16175194287)) (lf 3490139))) (node (node (node (lf 4765048839) (lf 131954482479128) (lf 4765048839) (lf 4765048839)) (node (lf 3825639445) (lf 136351522422836) (lf 3825639445) (lf 3825639445)) (node (lf 5973401625) (lf 122610042863704) (lf 5973401625) (lf 5973401625)) (node (lf 113643491687329514818043960) (lf 972870984980430890) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1204243) (lf 107214866645050) (lf 1204243) (lf 1204243)) (node (lf 68723570860085) (lf 1135006070466052148) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733389981) (lf 7748515291257270468616) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023663) (lf 1098993765584617532) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 8855337954478412857360) (lf 14698127515) (lf 14698127515)) (node (lf 58829174317131) (lf 122607492390962) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121032777) (lf 972892974139195404) (lf 8121032777) (lf 8121032777)) (lf 3506479)) (node (node (lf 8486322024707295297670) (lf 119852807913496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583948817) (lf 1004410480452206634) (lf 7583948817) (lf 7583948817)) (node (lf 7852679251) (lf 972858890352525332) (lf 7852679251) (lf 7852679251)) (lf 3342697))) (node (node (node (lf 79174032212100) (lf 11678277678) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339772796967) (lf 13422461000) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354006221000) (lf 74773770108936) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056315) (lf 9002983983354093436978) (lf 2056315) (lf 2056315))) (node (node (lf 46730922074131) (lf 1080977173353726030) (lf 46730922074131) (lf 46730922074131)) (node (lf 1614019) (lf 9150512912042392404040) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 1098953083654569992) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 909834883848290372) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 9150666003643397701648) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8043708269824413548682) (lf 122604674154504) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 8707610881700160389140) (lf 16040943787) (lf 16040943787)) (lf 3547567)) (node (node (lf 1053944579064422562) (lf 113260167282716) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410953375891) (lf 1099000916571226162) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 7231952430489609371686) (lf 2007157) (lf 2007157)) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (node (lf 1974417) (lf 9298077833243826683932) (lf 1974417) (lf 1974417)) (node (lf 48933972254741) (lf 1004413780731969604) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298276040563618513076) (lf 9002893904764476096550) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9887580933094851559428) (lf 16644333688) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8120639543) (lf 16643981396) (lf 8120639543) (lf 8120639543)) (node (lf 120410684874907) (lf 9002758780282980319240) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 101162049650744) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838675991) (lf 85771570872336) (lf 5838675991) (lf 5838675991)) (node (lf 98531217821732469624815622) (lf 8855401037858544992332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 909820588183601164) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 1098999263142838342) (lf 3293461) (lf 3293461))) (node (node (lf 1237135) (lf 819754091852234776) (lf 1237135) (lf 1237135)) (node (lf 51132458639373) (lf 1004403881905946644) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080994218402152652) (lf 7969822183543728963604) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3277139))) (node (node (node (lf 172037) (lf 107214061027352) (lf 172037) (lf 172037)) (node (lf 8929043885775664726162) (lf 112161863598126) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748119) (lf 1004421477716131914) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 7231952432688632627242) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 1135014320561684532) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550665754) (lf 7600977391653600460852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 828737105206640648) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 1062950674377801784) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252200188107210772) (lf 138548129792016) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 7047159881) (lf 9298276019115222040654) (lf 7047159881) (lf 7047159881)) (node (lf 7047274567) (lf 972885277557686284) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 1098993765584797778) (lf 3178789) (lf 3178789))) (node (node (lf 1466531) (lf 112155823800344) (lf 1466531) (lf 1466531)) (node (lf 5302181903) (lf 1004410480183771174) (lf 5302181903) (lf 5302181903)) (node (lf 16040911023) (lf 9002893894868871446548) (lf 16040911023) (lf 16040911023)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299797) (lf 112162400469046) (lf 64325524299797) (lf 64325524299797)) (node (lf 5973385289) (lf 1062972122370768988) (lf 5973385289) (lf 5973385289)) (node (lf 136905775554745) (lf 7969822200036403380274) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570453523) (lf 1135014320964337722) (lf 5570453523) (lf 5570453523)) (node (lf 1423205656064114740) (lf 927841584434233398) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 121510666272924) (lf 9002893888271801679880) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658067577) (lf 120953259130940) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 9150503874056812068880) (lf 14698111115) (lf 14698111115)) (node (lf 58829979607051) (lf 14966128703) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255283307) (lf 1062968266563715084) (lf 8255283307) (lf 8255283307)) (lf 3309875)) (node (node (lf 7046897703) (lf 1080981565829988376) (lf 7046897703) (lf 7046897703)) (node (lf 925769) (lf 122606955855914) (lf 925769) (lf 925769)) (node (lf 8255332403) (lf 1062930883168501780) (lf 8255332403) (lf 8255332403)) (lf 3260781))) (node (node (node (lf 109960827576454) (lf 13087719478) (lf 109960827576454) (lf 109960827576454)) (node (lf 101717107957911) (lf 113263388508236) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978131) (lf 7231790284410349322248) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255266907) (lf 882806686598266936) (lf 8255266907) (lf 8255266907))) (node (node (lf 46732801155093) (lf 131954482479188) (lf 46732801155093) (lf 46732801155093)) (node (lf 97926681079912863791333380) (lf 1135017065582329928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13060808272824844976194) (lf 882786895388639244) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3227907) (lf 8117513256112264724548) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489084564) (lf 927827290380009496) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1679437) (lf 122606686879756) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 7453250299084138692628) (lf 1941613) (lf 1941613)) (lf 3260741)) (node (node (lf 1433647) (lf 131951865233436) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 1004413779926663224) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867061) (lf 7969822193439333613606) (lf 68727597867061) (lf 68727597867061)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p29443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbec07383fc9fff1a241674ec39d860d147694eb98dda3ae27fec6ef05d93d5e17d83fc8e1b1eec3864d558db23d5a6a4cd49077235527fdceef07723bea7fcc0ad04113fde34482d09feb05540c14ff38afa02640fd4ff19fd23fb27f7c5bf0b761472236c43108d93fb604481f086530ca478383331dd10ca619e83291e393fae1cd8397070e3bd27f4cf7d0e213dbe179856b1ede3f9a7f2c03d1fc93f9e04781f09fcb14ac1814fab874214ac2b182ef011200f40f88fab06051e063dd87808e3f1eec38f4fe38f061c863ba872099e733ac679841119b53f86285850d0d253f7e36986d507813f7608081769fb711842794fd985de0e5429582fe9faf022437c4fd59efa1cfa7e9cfa70dd61b727e8c08f03dd1d663fe87589f8b02f406a4fbd81e2100213cc2e504f13ee601b82fe9f6f055c0a983769f6b13a42d2802d02a206927d9c3e307a625623a8c80d0ea13ec63df872b900a1caa7d3c6850d0614720e9c1bb03a53e8e34384d90d713e562d581c904110f2627580c707911f0e3e287c29edb1a040a782be9d7316c436e4ead8be603c411f41878bc614743198622830b06140c881868213094c21480d90211397e2a18057063d1c2e3a087ff0e15045e75a81170e0f079c65d46758d121b72338c6750d9619c2381c7dd0e851c063d2880d0e451be6018839d019a028a08bcd31022e1be475b8537072e3a3a08bc6f91d6e34c428f8fb51d721c0c29b8e8f1f5a3e8c3c087070e8e1df438087131f8a020c0118013014e3e6c0e28165022e367a3a5c5631f511be62bf87031f6a14ec3a586f88f3f13fc3ec87fd0f911d2e2b083851ed91be67da8eb91a6200ec0ee8dff0f3e1d2c37c873f1f651e7e3818ea50132390c2b180830036142428081ef03fe074a381cfb71f6a3ae47dc85090a0e3ec47ca8e8f008e00b472f8fbd1b3e00fc29b8eb70a3e140c2808fa703a6390c0ff8563038a1cfc3a286f90e061d2c3f681ef1fa2023c7598ea5074a1e7a72fc5d70bb23ab40788e5e9fa31a5c213860c8f3f1e7c1bd4fbd9f7214242808c0303ba37fc0e982111f793f3601d81c49f8f15842c24fb18a12141c13082511b3e397c02280e500593e567d8837f1f6a3ae428385031f9a1cfc37c879d1f8e01146988d9f071a0e7c2148ea51d663e541bd4fc79f9a1d1c383878100860bbc7dc8fb51d72147c2848507005a3f1c6cf8429066e0c027e3c7470e0e1e041778fb51d72147c0738ead08223f1c1804fcd8086147c0e24fb180860bbc7da8eb91f6201146cf8fa10f021c1c3a38f9a9f63010c7dc8fb51d72147c2848507005a3f343c087070e8e010c7d84fcf84ba07127e6c2ef1f420c0c6cf841101ce3ab27e5c5630b093f2634c85869f8f0c9c74d4fc58a6e010c7474fc385fe3f062c48fbf8efa1f763f987dc9f7717141104fb980ba3ede0ee8dfe9f6b14d475b8fb51f723edc29c8e8f008614d475b851f0a12141c2808c03038a09140ee81e71bfe32ec02e8fa703aa074c72182111f7a367c1278e5f050e3efc01680ed1f7606927dfc56305de147c2848505002a090469882b5074202240f882ff1f573eac3a54fbd8a12141c022802d1f0e3eee06980769f7314e419b8e8e9f4f142428081dd1f4d3ede29c8e8f00860bbc29a8eb70a3e3edc7dc8fad05fd3ee629a8eb70106006c28485010ef21be43a581dd1bfe074c10581ff1eee390a7dbc3a11a613ed63a387070f0214e4747804305de147c7da839505fd3ed629c8fad1d1d1e7e3cf8427082a3acc2498eac8f3f1e7c3f68f950c1a1a5c7594fb38a3e3ec60e2825d1d013ebe320812d051d3eb619b8eb48f1f1e3c7d5c7fd0ef13ea62e385849f4f37fc10581d29edb14dc75b8eb50a3e020c17985c71f4e16147b683629f4f0ee474d4fa58036004c03d4fa385de0bfc01e8d309f4314bc020842906053e7e2f8869104813e7620a80db02113e6e298826103893e66320812d088d3e5e0d6818f09e61ccc40687bc9f2b11ec2498ead05ea175c06d83f29f2704243a2871d8fca1c7239ac491031e1ecc40287349f231e3c3fe87109f1f047c3158f8d828619647c4c7290f8a1fea08cc5730a3a009c0fd41138d0e12a2040c119002a044a03fc081002201fa2c5c2f91f11161e2c584f70b0d3e2e7c3810e9f1315f404c83789f0f038c07081a48d7b13ac1e4c5c107910c2e17b830a8d771aec36486bc9f0b06fc1338f60878b13ac1e2478b8f761e2a7c1c20b04413e063fe878e9eff0bdc18847858df21e127b5c2f71ed53df63fe874a822f091408b4f7b8046045a7bcc7870f213dde2b181ee9eeb1c0c3cf4007800e00047b9c53f06391f4e1d583108dfb1bf43e9475d8e061d723c3c6fd0f0d3dc617b830e9edf0d8c3ca874e9edb1e3c3fe87d89ed714e41884f6981ca045a3cac7070f291d6e3ad874d8fe61d322d2c127025600b22d0c5a50a0616827b3c129024a00b27b2c68702ae12a2313c26301ca08fa310c6270a0a18827b1c46308c2113c4f04f6181ca17a411f4f5f832606640c14b21938e115c5904f5d82a6055c1bd4f5b8d9e1b3417c83c89eb3148c32786069eaf05e40bd81a49eab06540cd81829ea70cfc7644f519ea63d4412c82471cd13d4e12a8f529ea33d447a9c25d0492398a7a8ce5b04a23a1a7a7c3e312a13d361ee89569e9700d401f803b18d1) (ReplayFast.packedGroup 6 0x123a865c19b0955432601e82ff218f028c862c7190f05430e37e877aa1831bb485550bf830a3d540c180d5008a01cc84f50bd817a3e3a85dcf87022942e60228fb9005942de67b81e5198542d602290b39f7201da858cfd109e542be023830aa15b15f41e250698d0e41a284ac1ad08c603ec84a9026a15716d4854c5970ba5429e0228114a14b140c2898622a1471ecc3df50a1a0f20c02160c14b0581427e0a8815300590b0616c82c0a13b055c0c1509b9c2e060484cc5e72001425e0aa8ff6a12b41540a250938a72188a848c6cb0da21ae2847c589211b1c643f1508b8c721b72844c68d059e17b62f686dc840f16bc1035087836e3fd2842c6fd0e81420e36b8216a1031b4c168507f82960b0633d82c0a0fb15cc0fb507b8a723dc283cc7490f05202634884ac84731a340ac823905a51cc63988808a0ef053c248507580ba074a839c537061141c608f8142a0df055c255506d83360352835c679092141a61b384aaa0cf41743818588a0cb0dac04d506382c21a44255503b81f605da81bc3c70dae112280fc5b70ba5403e1e482209ff31cac3924fe5829a19e481a4fdb8b5e08227bacf750efd202e3f6880a9fa31fb43df4fcf8f961ef27e1c09101320f127dcc05900b60692382c7050e753e6e0c787ce9f1f16d41e34f738b6a174a7b7c6e3099613ca75cc0f10be6090240ac6a10a521a8a409c2ef1f8520463159036901f06ec807480d88ba3e3a402c6e71fb504660de81189007139c81d47ff87423f92342c6851d711ff60478f6e8ff306ec80f431185f20c423f9c2e71ff11fa61778fb88f8b15ac7e847bb85e23dca3dbc03f1f351dde2988fce82130104084420785ce081a18dc2f106350c7e178831e84f70b9413d420985ce0822101c2e704050d8e1798362840b0b9c10242ff85de0bfa181c2ef06050fc617a83f0863b0bc418e43ef85ea0fba39bc7770e6d1dbe3bb876e8ed31ddc3b4418f8f8a063a397c7c50e5d1dd63e287b68e531f14394400f8eea003a3a4c7750e911c663ba87188e1f1dd438747058f761c1238bc7bb0e2d1e863dd87a08eab1fa43aa47a38ff21e8a3d4c7f90f511fb640288028f6720143d947cb901a1f2a384c80d0e111ec640687b08f4b20343d2476b901a1daa3b0c80d0ec11f963f287ec8f5f1f943d747718fca1dc23cdc7f30f351e4e3f987928e271fcc38947998ffe1e6239ec7fd0e791bde3fe86f68f3b1ff43ce46c7902a1b1a405c80f0d8d1f3e40986c68f9b204436347cb90161b1a27fc7cd09fd1f263e584fe8e7b1f2427f473b8f9e13fa0c7c73b031d1ce639c818e8e6f1cf40c747338e6e063a384c733031d003e384800e8e0b1c1400746ff8dfe003a37dc6fb001d1bde37b800ea0c314a47e7505f80923dfa15fc2e3057d0b0617182c086c30bcc1b0436585e60d921f9c2f507e5413e0de904e8fa70bdc3e9504b89ce412a187c2f7061d044e2738112a00f06ec8035017837a405a809c2fb20253f9e2b58fe69f6f0be47db4fbd8be63ef27d0c2ef1f4141762968fcc9f3f06fc7cf4f6d85c63db272fc2f11cbd3d9626c8f6483eb06f40fa41f9837a07e20fbc1bd03ed0c3617b830c894b139c252430985ee0c221bec2f906f90dde17c837686eb0be41ba4627837e189a7b0c1bf1ec10f0e27583c2878313ac1e043c789d60f1a1fcc2fb07f107560dd81d483a306ec0e841d78376075a0fdc1bd03f508ee0df823a847f06fc11f440185f610021fdc2fb07f5073e0dd81ce889713a4225444989d21122223c4e9088d090e0df8242847b06fc11e4241837e09020fec1bd03f90de617c837886f70be41bd43ff85f60ffa221c4e9088511162748444895b139c25644a989ce12a2253c4e7094d12ae27384aa9ebb0be47ae500585f640127f9c1bd1fe53e662748f989d5b06fc756505b80923daa82cc0452016043a82bc13f20ab1f04393c7f90e4d414e3b387ab8f8a1eaa3b1c7f90ec541460aa817c9c53182c18087ef8f021fba68dc16b1a3535be6b78e28a09f083404881f88fa714dc3e9504d8b1a164c28e504b82be044a061c0c3017e00b27d8cfb1204d0c061778300a093143c01081d29f670f6c7d9504787a62a52822c3fd08ea1072821d02b0ba510768218407084210746db5043a08610542088db8a08737342148efc9c2f1a1c26c86b687fb0bec1fe4d6fa08635bc2148e16a08710542088d6ca083052c0bb503f882a3bfa81ec429082a3c0281dc15f016e069281bc6e7206e0fa43d887b3101a20143de87a71fb6062421c50398dce11842629027035a1f1c0bb87318eee1cc281bc14f0d0240d61f4848ea0671a24166430f808e0c3a818c4e908e140be6b88e0b02d6345a816cf071bae10947a0502b8b6616c428e50298f821fde3fc87f6a04f06b426284f2a04b333c63b816b190931a6812902702de05c46345027990605ac63a502598fa31bc0b68ccca0470174810c04500ed407e10581f6a03b377478784131e753f8e1778041020e3f8c18043fd8be60ff280dc4e90c7a1122714cd791c52104c70f50199766314c2098c2a9d9736cc76b84131d950ff607883fca02f0be42be851ca02b017403b4311874a0c42809c0e707fd404600c802100ed403e8019006a01b0114088900b803a01da804c4e908e9401e02e81d4a00b139c27483f8a007151c2a286dca003)) (q (ReplayFast.packedGroup 6 0x313c62b840313ae12dc4c0521593ca130c4eb49a598ba139c4d284b11345267625a899ca4273174908824509ce2e4c0408baf02da260c2588980a423065c0ce8182a41f065c0ce817e9f83139c275837523da2e4c2ad8c63186a0bc4295920b1f821ffa103c0b5040d47a627484eb23d2272a906d1ed0ba5482e8f68b930742318a904c42908263194903d1f5189d481638986fea40313a44cb51e987a6277a8e6c2fd239a48048f451ff80ba47fa901c40523f62e32900cb9303ba079c5bf8b6100ba01148ffc34700f947a65be8b93239a2e3c20f804123d2149418087830e922e148fec25b234547368e68b92a3f713a427391f6a3f310445c651f58bce40128f8c17d09bd47368f4852509d2139c0f28b8323e2091402191f516fa09a41318b97170217648e68411171a47de07383faa39b13a48e68e28a3eb2e1402191f504ca2e5c21483010f061d243bb51f581ea13a4138866708e947c68f881e716c147c602181e517062e148f4852509d2139c8f88b7d04b640243228667172e10a471485d70bb22e345c091f385f63ef28f8c1e517062e148f4852509d2011423a86450cce2e5c08a825d01ce2e342eb84111c5147be3229008a3db139c27591eb8ae20dd28f4c3271711479e25a8a2ca22b1a440b082d08bbf177c33d822c9427130c2fe880520521952507d1151426283a4c3c9871305479637886728ceb1bb433a51e381d63d5a836c19120d90d96045838f06c90f5e045856107ad478628981faa3bf449c1be51dd8de219ac8edc6d70ba547661f8800b063d475e3cf8fa8a3a70f9c25791d2a3ab1a1c25251d3894a11f41c78b16a3a315cc2cf51cf841643ba8e6c64508e93e4e12d816b1f2607128e5c57106f1472610591c783f2142c0e951c58afa0dea7d4c39d1f51470e1ce80cd015147060458391014546fe23c91b70de21b728dec4dd02ae13928ddc4dd09ca46e60ab84ac8df3002437c51b788f218d423951658ac2171c8b251af811615848d751b58d2a059427143338a7e0ccc027831ca30b14fc1999184a36709f40ea51b18d121ad28d7c39106c546b613e823ea3571e843db51a98da21b2c8d3c61b0d69469604b809905a14436320910ca347010c0e24c71807600d463851a181be092411691a1038943a613390e8a3431d6439f519f81be17841f9519d8d62466e29a8624a333003411651978ae2168a3efc6670c4102363f287de80a30234028800ea32b039c08851938a064646289861c9eeb0c047ba83f0a31f141428985a286cb11f41b2518d866e0bfa8c5c7030b09461602791848f5b1cdc3d68956a313023c2b5918787720d8a8c2c3b90639001615b80049ef33de41b1474fa28a1d3c38b9146a307179c7ab5181a0f20bfa8bfc78b0e7545f628585a28e671d8c399517b81be1bda8bcc5010a16167a8bbc0e5048545d67c4813ea2e714d4358861ca2e3144c30f516f802245b600e8114a2d708f411d850d003a075a8b4c0890145459e2be809903f945961c285849643158c39e49c1964244144e051638ad60d8a590c42f08aa2c828b0c0111efd4576291825322b9457e05a818ea2bb17648aa47a18f421d1a8adc5371efd0f5e39f87470e863e0438b87dd06c6028c1eb8584a2b3022c0535157892613728aac64d0842182a8a9c7670e5204fa8a8c5e70c39453e07885f30485166e2b8859a861b011c186514da282028a002c003000a07c43ad822ca2971d5439c5149a11a029a8a3c089014d451615b91438ac63fb28a0c7130e85414e8299122a27f193452b513d8a6e0eac184513b809e0c7a89cc539061d44de2f080df07e144d60738114a26714e4898c345061d44be0e2860b0fca1d12896c5e72025447e02e81ce92af117488f495392ae0f8c1e9895292af255c1ea8af48bdb17c42f6512b8cf61a8a894c1b50305449e0b086910951436e37190daa24b02dc05c802c857f052c33d82bea24718bc091827aa2430b64537511f823e18ac21c476d8ec61db288ec223223717dc138511987a6264a88bc53306011da63b487c6960f3d9c0168233051d2bde58383df07a62bda88ac3df079a289a509c3d3142526de226846708d6115422189b6a2030a8408e862d04f52c1688089db08be26ea4f0c9e11609444e0b781711a0944468878aa7096e280a887c4b5099627f24f0c46913c14436096844a930f12d44c3510b8362050a582d10b160a11ac4db510b88aa115c4dd49e188ce114c4f051098c561952532c11d023e2992883c15102f944162358b2081d703bc07581a48b03160455644c9898e13242598a36a20711a42318afca203119c23089b4a1ff011408850fd898e13242608a32a1f71ba484a496b87ba0f2c4b550f982aa069287bc0c51f1d0db60ab836d09552c1e58383cd167542b60fc85b9215925de87b897707aa2cea87bc3e307a625aa87ac5c1018e0f1a878d0f1155141960609064a1ab048c86a50f380920452878c3e3127943be2b981f8a0ef1a0483b50ed87960f741ec8952a1d705547ff50e98bd2188a873c19b209e0b42872c0f9035205da871c7290ecd3e7e3688f9f051d4386092828a9edb08947b650df81ca08ea86ec12d0891436e2798fd10d4143663b486c6a1af0bec17c84a6a1ab18bc13c50d386de057c2554ff9a19e050a0b9cff902e543460ad81a4a19f1c9c39950cd829a) (ReplayFast.packedGroup 6 0xdd218ac0570a860c72099c4e709d60c5c18a86f70e7a020c1ae855b06fa310a084c0fd0602315c3c187190ef21e7402891f5189e02cc5af86cf09d21b6427384eb08ae11ac5958b41168a19cc4b28b47096a317426e84e106fe1dbc0b28109188604cc5d78269064a1ed45f985e107e104ce33c86e308ae06c43ce82f501b604cc1f880b10bb61cdc1dd86c692cb02cc22b84e908d62d143ce805123ea313c30b8ad10f6a0fc42f08bf3064a2ebc07c8a2b032e06740be432580a23d8407283248f6b01448fa8c4f01ae036c06f8baf17e63d84192c11504fa01145e581db16ed03f62748321064a11cc62b405180a20dfc5c98387073a310c8f68c6281ef40142828f7e80a3014461380f701fa1bfc62b86d90d9e19ac3da8c43016625941d284ed18b9259627491048f6b30d405984e909d60ee4598845d16551bfe274834508e5177e27384eb077211f451240fd9726014461380f718ca1b540d186cf032e2ddc07e8c43130603541d283a7019a317463186b30d2e25d207ed21716ee2e4c0288c2701ee068c0cb84eb01aa03344b140f798ca02cc27484e70bbe2ebc07e84150842109c07b8c4f18ae317480283fb08e6275c2828015068a318c1888b93186a2ddc62182f1009e022c1dc86ff0f2646ba2efcc65034613a40cb91fb189e10342038c5d18ae11cc1a28b9301aa30d45bb80cd01ba0ee438e8c4281bb13a427384eb12ca0fa44b3405198ca278c0218c650a5e0c0c3bf87e500a2175c06e85df0c16097c60b4109930204223b7c489029e310c4c083a917be318c7d58b928bbf02cc63280510bae14bc18187790f3a037406d89a507e112fe0d886e709e640a432c410997be451c5c940dd81660374322900908d6315a06ecc6500a2175c06e852f06061dfc3f287830e32181c3058109097e318c34c8c16897f2ebc34a8c5d06aa091425f8165010112fe1d48b9322b2310a084c4e709d611f425f86971886318c2b8837d1726020c053405181ba319429783030efe1f943bc87590f0602cc5af84e909ce313c17d8fbd17e626fc2ec87210a5e0bbc129810901b2183430581a9029a177c116822b097e123c16c811d0f6a1ee43b1876f0e6e4404028907e81bb319429783030efe1f943c1872109d2139c06e8c4f05f63ef45f985d913ca31748fd8baf04a60424265860c93cb31943bf87e50f061c8429789e50d2a13a427382fb1f7a2fcc8fd84e1175e059408449e598ca13a427382fb1f7a2fcc2ec86070c8a2d0423a89e481bb319429783030efe1f943bc879d0166175c1f783f301b6037490d92190c0e2696322845d1349486e05986cf0db20a54336845713494866059920b823e06c422b86e32413415c27940dd98ca14bc18187790f3a175c1f980db01ba003405983ef023e1dfc3f287830e322d7c36786d909ce13ac59689e50362115c80486450cda181c14a84cb027e1c8c3848b93015e02824f1c4290822278c5d74325864a30d28bec50122f9481e06683b912cd48060cb819d09ce03d40b6817f08fa103c5164fa187562d3629b905e93d30e3418149e589ce1b3c36c8c570cd611545a549d789d2139c2148415184e313c3e989d3802a0fea4e6c30320f2468a4dfd1fb175d26c627484e709d60ddc1ba80230a2610024c3c4e7146612dc5a6498189ce13ac04c857d06f925f62f482408e3b0e944c1471b819a2492081c69509c102ce0598c430e3630d2059d2010166313c08189bf130e1b6c36784e70752174c4c083e913a51c6e90080b3189e0ee4081c4e709d627341f489c881672e4c27390050a2613ac27483fb00460df462182f3186a47ec5d785e718ca0ff45f9825301ae14144c380b30d2a13840b2897d18ae26fc1bf80390116040c38d871d0dee1dfc0278fa116ee44c4613497d93ca481c05984e7130e1a542708197033a05f436c844d0d9e25f4339920113ae279405989b1182d275e273844f13ad26c613486d5033a0fa44d182d713620abc7c282ce93cb113436786d90cd625f24f1d1fb189d274e1e989e2937f02cc34a898706ab139c26e40b381660d544c392010daa1b3c27384dd0716270c4df83e9189e40142f386b48717318c1c58c271306310c1c88b929307139c275837706ea004c2818f7e8717482c1c58c4292ff0f2c1e989c48fdf26f41ed89ce81670d544c386db0d9e13ac3f78baf0166136c2e989812412309c1d28b931886485c4bf816b182d260627589c907a62762059c35509d6274c36d86cf07a6174c4f440b1816202cc37b47ef86aa480427391fb189e1fbc4f283e913b91fbe4be898709b6020430b87ee92fb4804274847518ae3d8c4c147ef8daa1b3c35a4355930e25f41aa837f075648646138b9309b61ac401e91fb0102319462782450a5e175c208860d0fde0c0a1aac4e709d60d544e683cb13850d568f68c4312fa480427591fb06aa0fa4627497d975e26048f6897d18850d564df83551391260e22a89da92fb305c5d78197033a139c2758b9302fa05ac4be898306aa25fa4c0c9870756309c5c9921909b6482460b816b130148664c383a9188613ac4e99217877230d290ac4e909ce47ca909c39f060526760728114930f1b5436789870d6e26724d2d00918ad267662e899d18ba139c90a498798ba139c90989a52422485c4c384b70996279290bc4e909ce185c309900508ea))) (q (q (ReplayFast.packedGroup 6 0x270a19ed1fb019a0e7c211803d0a4a0c0c3c18719014205c4607400d8266278c1cf805107de00345b7833d0346065c06683af01aa0d2c4a8400d8bb60fbc6248b5b0266105c4f1839f007a0144292840b06061dfc3f287790f3a1e1427e84f905de003433f8481185a0c9c58a85ad16460fb42198435016212d4303864b0f9e13c40c74b2389fa13e48ec431787da0c5c37b4b15985a01945ad844d09d60c6c18e843500a60ebc4de84f1145b433c09e400d873e00f4292840b06061dfc3f287830e321de43ce84e709d6467c1f98beb001a035c51683af161928b60228b150c9e2ffc1318a2c87df04cc2ed89e3073e00f4028852508160c0c3bc8f81011611f41b083ef077230ea1f7c4fd0266105c4f1840b073e00f4028852506061de43ce847d07e60fbc09080d71f02022c1b0877f0fca1e0c38c89c31646181c34d81e716d12c8e32284e9069611da4e1c08b089a139c0328045162a191c32783af138605041dc87230f4a10ea58ac60b048a28b6087816507aa02824f1d1fb183e30841c7847d13c5279629f8c1c93c7307c27384eb183a0ebc1dc8b0c93af082c0e749658306043a20bc1330bb6014436786d90cd6105c60f8c2b1846193420c87b508fa47ec61047b589ce2d2a20bc6d90bb61b3c335813300a2149401e841724261de43c289650f6a19340ee8051068e30c45e38c3f134a46145b9496580a2316c19d803d0a4a105c90987790f0a1b64367866b0f6a30ec4b28bcf068e26944dfc1e716f52696022897580ba01f24b2c4551cbd24a623e84551681105e211841718b51ed63da8c4918b6105c8fd84e718a61ee623e8b4a8f6b1b5436784e708462d2c25a86b716a1177607282408267176c099438b89d20c8423b4133807631848fd8c4d00a2148c620808b02660e2c5a68c2508220e3427484e709d62c5458b8b0906060fb41ad89650ef10e2e8fd8c4d00a21b6c36784e909ce317c1c885d30b8e2c8c58f83e9163104ce63083b323f6313462081a3032e13ac2ee8c250a6e04cc62a913101aa0e2a099c4070265177617e83ae8bb701442ed85dd0f721ed461283af125125967c082f312ca0d8a494c38d007a014429291f5189a022c17984e909ce13ac4948b15162e2c2418183ed0ef2259637b8317186524a61c691f5189a13a42738a8507d22a0a3dac7b901160e3c1d789290a4a00f43da833705fe1e0c38c84c5014d1ed61c787b492530e3c8fa86d5032e06742738c2108fa474c26281831435249e2b9859c8f7347d461e8c41183e0e7c20583af0f6b065c0ce84e7162e12dc0c18a168bbb416c8fa83b30bba1cd43da8c55189a04cc62a8463089e30cc27484eb0772272a099c4e909d604cc61947b5a3ea1ed42768c4a8f6b416c27384eb08fa1dbc20187b518620ee426183e31672165c59b47b58116416c1bf8c31077200ec1b084c50f2e1c64050476f88fa139c2758b2d09da0ee46184735987e1b1e2768c408bbb47d40d184e9032e13ac89980d50d8e2d6c61e8c4116de30b42ee80cd090211fc258896312de13bc27883bd077e10cc21a8f9a8d8f068c0cb913301aa47d427586c7189a0e2e5ba838b18651b1e0d18197226603548fa84eb0bba11f45b88c2f019a0ee425889628bbb065c0ce84e70bba060c4fe45dd89ce131454d45dba3ea068c0cb819d09ce2eb45d3817f175211f42b38a2d0816100c5d18bab22662d8c06a80cd1251159e5d681711741150e2938fcc864b17a4072826704810c66606824917862ffc5f5827d1f09042629991a281fb0ea48f640b383620c92028c10918ae01448fa8c4f01661b3c0cb819d0db203f462e831908062ebc248867304d2060c04040fd8166042462b805101fa309c8fa8c4f0e3a310c61a840588620ee4202449188d613a422b8b448913065c0ce84e720b647c2202c4e909d60d762318b2a8213014407e8c270a7247d462781a3032e13ac899810916ee30d45d7804906ba31741888b9301aa310c1c5c0cd077203744b1435d895e03f4613805122662ddc60b91f5189e068c2748197033a139c5c9818301aa03340b8892712520fa44924319821213b462b413388620ee4595410981fa309c02880b309d244cc23a8b770cce04dc60240fd982e14cc021805123ea313c084840518ae13a423a8667180a03f412a8133038a1d1c3c082ff06fe0e2a099c533008601448fa8c4f0212102c62e80fd09ce1ac426e837f23020712084c533008601448fa8c4f09d2042423a8667180a04cc06b80db01be2ebc5f98267022a01140f18b76826704cc18c43258e6e0ef427786c68633139c2758b2d07aa0f4c4b8821f169104ce08480fd06021de461a805123ea313c2738319026612042448c5d18861dbc7e0869509b904ce2748475077202cc0d8879d0f0a01448fa8c4f05ea2d7c6218981016204cc1f884fb0baa178418f8bf3064a177402a8734864b014427484af096a12dc5a38a2b0c2e425c12080e5241d04ce17a83eb02650c6608480fd06021de461a8051089a47d462782f506321bdc1928c4313022f7c0448b92864b022c5c9431980a247d462784eb09d22cac21983eb0166047c0d882f516be014c18c873d0ab60c9439b818f0f8e1ee41ae847d0ac231742798c630dc61ac4599435d8cfe2d7c6218491130213bc5ef85670f9d0c9627384eb0902122462e8c430ede) (ReplayFast.packedGroup 6 0x1d0c38b8102867701441ad83190ac20e4419d833d07610efe022900b02290cee29084e709be13740b2869506761f8c2c4433d86b6417412280510a4200ec18c83910ac2022c17984890a7202040b284db014e0cec31287110fc617542c2854b0e790c6601d805106b60efc19e831920b90cf6028833d23f630f429086db0d9e13a43a387410f021bf40f38b6f008a0fb460f8539226630b47b88c3f0ba60c8421885c713be15642328b4287db14841d0918c877f01446248c0d23f630f42eb85210d32418412e87450fca183430484070c8a0efa081c7dd014e16240b28102871714845b791650fb21f847c08717235e0f548e0435b80760d6c5bc836583ce01421adcc45008a0d6c8b68051008a022c03b807d01960e1c05187190f060d94614852523190d968fd8c5109d213ac1a28c3718b210141dc843113950d6e04582f323f63144028824506b6098c5fa803b0a86037c39f87470dee1c5c026836516f2011403b80cb070e028a1b2c04f186d0d6e12291fb18a201440d086d9180e0d6c1338c19051e2fd4293803b0a86037c2f091a10e7e1bdc15b8759009a2f84115827713ae2f321adcc07048a47ec62880510d9e1b64633866d0a46175c32785430e8a1f94305840720123162090c00d0242002a117c57303f504860908fa123f601442738527007608bc35884dd09c20dfc0b2833b0f06463460f8be71812022c12480a72282150a19dc03b0e321d24053854301160c660f281dd063108be01d80510a4e3e8419d8c491856022c1c6822f0f061c6405180cb03ba079c5e7902316f50cee01d80510a4e04847d0833b045e1e0c3a4854304ba09445f2433b8076014429381211f42307c61089e517ce0bcc04580df0bc209442a1873f0eb21bdc39e822d0ab615ac15a8bd70ff22efc02b8c1c845f0cec1178c3d08223122117c0510d9e13a436c838d045e0bfc335832108e50cee1cb8302845f0e3411782ff07160d6a117c38d06760bfa090c03b00a2149c07292151f420484117826306ca07740f38bbf179e2f145e18b65071a1044045804513d2043c3c181650e32029a1b2c5e923390d6e6118c3f18b6312c20889e8845f01440f281dd1775048601d852701ca48540df8fa1034613a40ce84e709d6048404d81e503ce08bc5fd8c0117fe2ff45b382ef071a0c9c045804500ba0bfc01687791132223418b8894845f098c36a819d04fa0b4486f41218d9e065c10590ef0036073c13e82ec8167431417f400b801a01445d3813301162e940598ba30a4a00f41c6832705fe1de43c287591f020ee418e831506c6002c0268b9909fa156c2b58b9b04161fe40e782b504ea08bc5ce827d03ca2e7a06ec197033a139c8f840b385e6014409986db0d9e13a427384eb070e0ee419680b307562ec42e985210ac2171c8d78af5166e2cd43c88f810f2a0c1437e87d90e762cbc2ac85830baa0fac2fc86450d2a401430e8dd2816713a42758b0b15d202cc5b183451756113c58440b38346065c2758065019a03544ac400d80a2065c0ce85db001a2eb45d3817f016603745d28bb3175a2e8c2118523007a484c3bc8f81071e022c0cb819d02fe113409083b906c1048609984230a4600f4909877f0fca1de43c282f316aa13a4273847d09062ea417d8fbd173a176409086470c961cf42b2835b0f9e1eac1b2843708720c9c02a831c86cb13a427584b7144504ce29f8ba482431764303869b174103765d98bad1746108c02886cf0db2139c5d5866b0c9a03745a540b39766014436786d901662eac335864d08321ed406ec4b7146102ce0598ba908fa03745d284e709d60cb41dc8af281bb068c0cb84e709d60d145d28b6301aa481a059c08b05e613a4273900507f6141406b913116c62e9401883b9009e1bec3c38332801b176c0d1819709ce13ac099800d23f602cc090836507de0d1406a80dd185e2dc41dc80cd12c612c44b340dd8bb604cc00680b302420d941f783ed081a03721f7c4e908e503760d18197068a30ec06a8b7b0772033406e43ed8bb604cc00680b308fa04841b286d50346065c27384eb23a62cb41d98537226203541ea897086cb47ec36786d90cd613b42738c5b189610343dc41218266176c00680b323f647bc27484e70242316c629840312510486028864d189610343b740b3824202cc1b243bfa01230fa059cc4923f630f42068b5b03461b3c27481970db2139c275866b08e60d146168b6f01aa03344b1891b12e225bc1df811f0cfe120421980b286cb13a43638475187d048639a91fb187a31242eb80510a46103417a833d00921b54367839b0e761e2c38681210a6e1acc62283b30d2e2c72090cb5b034613a40cb84e71ee244c41908b6f01aa30b401880cd12de013c199843508660efc0388971090211fc059400d8266176c02891fb13c60bbc292803d073e00340908c3d1892102c2eb83030ef21cf419ec53f185904861cf803d00a214940458121073e00f420583650f1e0c0a090c0510a4a47ec6298423060630bc3bc8f81230d003609985db082e278c1cf803d00a2149417791fb089a139c27584fd001a2d7461e8c530116108c18187790f061dfc38c87e5067a2dc461783270242014c02a83af07722c344de8485096a13c43848f590e46050a090d1fb185e1e1461e808b18a613f427c86f7063e1eec06b812106b6)) (q (ReplayFast.packedGroup 6 0x7428685d50a26093c1be8c4906ae08ac13a81d486af1d7c3ae878109fe0bfc1388356871712041c58505200a14e42a685370e3a13f420a8432871712041c59131008e13ec3e9871d082e108420484fd23ea10ce6248b970866319a20bc527187e2e3c20b8c5889fb149c5c68c3d082e31421c5c4e909ce13f438e838b23ea0fec00a8f7f0fa60dfc0f380f51e962d845b78b7b16f2149c1eb87b6871703d47a5871d03ce2dc45b0841516f612241d5838b16f113f62a584fd081e079c5b8454d8a9a318420a8c4c8a9b109c2078c528a9747d427e8427137d13f60f38b7489f713ec8fa84fd18c2108462a44fd884e106c62d44fb89f6106c2078c4a89f731342048c54890b04e44da4481890216b2241d1ef0c1512066058b890902120c2868527001613ec01f8f9323ea30bc2098409183a30c421a848489f713a427380d701b6100461744818906143c61d84fb0901124624889da89f713a427385d70bb230bc7de8be8890315942408bc100ba30ec27e875904c213ec0e7803f0a46120c285813304162f642a58c1d09ea30c48aa87f10e921ddc605454b807e139c27582ef08521cf42b58c2d06ea0dfc18190790f6d13f65e085230ef21fac2b2803f04c2455461884f5183a10a418085570c15120e2418be90bb61202241cbc100ba068436c822309060a3c0ea44839782401c83a8565007e093c29381ff17822e241058bd90112071439f8f7d0eb207bc27e84fa826714fc09984830a962fa2241c53d0a8214fc0f38b6d0bb6120a2a5c2491815120e5fe81330a7e095460541338a7e15040998c31090627945e085ad09eb0d140238974855b0ab423a44838a7e153424184290826160c61d4483890614fc0998c3109ea30ec3339009186113ee13a827d17d2036411544f58a9a010427a84fb0a95153629f81331862120c27a84fb067647ec21a8043185e30ec208854b8a9e153471441338bbe14fc0998c3b0c9a113436c86cf0cd6152c4ed45df8db2113436781330cd6152c24845db978201748d941338a7e04cc2c1d1f5185d04ce2a584e90266160c22b8ad08b07152c2c1853f0b5b079c5b64583890614fc2a084fb0a7a2f04803805d236609d45f480df04561d7c38f8565020f00fc08341338a96120c29f84f504d204cc06d803f18163e4c5c445678db61b3c2e9454b8a7e152c2b38c3a8a9714fc20384210a9630ba2b3c53f23ea30bc204856580162e222a5d1fb067512161a286cf0db244cc3369030890714fc240c1e517f911fe36784e90db219b423a43558676002c1aa8b90886b199c8044359867647ec0058b8d09d60d6419d800b032e0674273835517122e1c5c8905b074e2e2c1dc847d03062cb426285de86b3002c8e6435789ce13ac1ac835715950fbe3e8855886b70cc41938c2286ab47347d08b86867b1484590433b80162df2192c0230026044218cc3d5152d048686182fe8017002c0288319067a04845d8833b064a47ec628433b8a7e30da192c32503ce2de2192c4e709d6149c1aa83250ab60dd41be802300260dfc01d81dd179a408c065833b22d10d56044803b09ce13ac388873f0a86079c0ee824516f22f340229023019645a404f837f02ca3dec1bb432585ea3df439e8fed0bc2175c15a8bf5064a319a090c33d06320144293856306aa04cc0908ba900a21b6c36785d306b504861aa833d00160c6402882f90db61b3c2748197033a139c7de89b1173a0dfc1f78ba3074a2eb40bf85c70ba604844ff43ef826600ec29382ef07de0bfc1938ba487df158c3bc87831efa1cf43a49143045241721adc2f509d2139c2e391d715460fac5524355867a002c1ad835487db1e0c38c916886ab139c27583770046004c028839d0ac6149c1aa87430fba3ea21aac5630076149c0cb819d20ba09141f685890d2a0d544b243ed8fc21c5c8a38165021d0d6e19e856300760144293837f06b605941f6435b86fe0cf42b1803b00a2149c1ad83eda28e1c643f18fa886b7002c18c833d06b6158c01d80510a4e1b5436784e707de1ae460983ed096e2a9a1f7c37f074a30247d48fbf23190fb6273910e86b7014436d86cf0ba60d6c2e389fe86b7158c2938fa90fb21f8c7be874922860b5482e433d8016260418c80510db61b54367819d17362f8419e835b05a22f542e985c713fe29bc16c82d50b0e1c0c82e435b89ce0dfc1d184df17b90cf60b2803b0a4e260436a8197033a060c1688bd5067a1d1c82e906104922f8c1928bd0867b260438b8781067a0dfc1d2918d17ad0cf64c084e709d60ddc1ba80830a06029c82f83a117ad0c6600591ed06fe00ec0288527067a1e0c8c68318867b139c00584eb0ae20df40118083002647b41bf80fd0076014438c8749014e150c1228165021e159a18cc4e7001613ac2b8837d0046020c00991ed074e03f40288ba3184a0c6419dc7170e8e150c122811486330dfc01d80a702e23022090c4e7096e2a92081c3b90629003618190c5014d002e19d800d001604841ad83190722158404582f30076014429091fb02064174122833d07de10cc83083ed181d10ce2908c3b082f4594201c3b90fb23e048d743ed8bae0fb21f7c3910ac214842a585850fc21c5c8e080cb077d0fb629091d6867b079c5bd906116d10cee006800b02420d6c18c83910ac2022c01d80510a420cec081c4e70e8e) (ReplayFast.packedGroup 6 0xf0a2fcc64121b9177e2f482650c45176e2308a128b5b18b413c454b8a96254a2c1cf2b1e8211f479a456782ae12a22a7c68b0a9d0ca61948ce1064633622b2c199032605fa2a7c15707ea135c254454d8aea0df22a5c3e107be0f344b444ff87b20f841e6895889fb0f841ef83d912b913ee12d82491b1911fe08a817e88db11fc27d846d065a337227dc4fb08ff0ce423f44fb88da3352244c323066e3c82242c3d51499120e2418251049e370a241cd8904c239b2240c4811cf609846c7448184a2093c6f0447f86860cbc776446d866e0c8c671443584c6060220fc5ed0481105e25b84f2880b2144429851c87e3118c2628dd487d70fa425e8dce874716e428e435f8bd218721adc04313990d66375866a8663139c8684317836a3f120d0c1b705d9065e8fc8b86820b0e141dc8b0e81ef13a427389d301ed02c624082f1032e067427384eb034202c48fa8331171e312c005803901ea08ac1ac817f18aa05b41ad810506be30fc1bb91ed010631641d180a71436285418b871086bf11f41c78a1a86b7002c62a816d0db61b3c2759201144230fc1d385d307a628ba1acc6db0d9e13ac38e8489075630fc1ac8c58866302c48fa84810db61b3c27584ed06622e34626800b0e3a12241d5822b187a31441acc5d30772171c597433189da12040588431066203d400583591722159c38e8b8b080a47a2198c481016213b4218833109d213ac19d822b06b60eac595856707a62d0a1adc33b045613b42748197033a2e440bf8a2b02d6304a198c489066213a42758b0b0db61b3c1dc83d31882483458f433189d213ac1e58a8e820b13a42738a19096628d2058c1a10162002c5c7810501620cec8fd800b066214940d0848106b62e045c692030bc2037c21880431ee909d62189136820b12040d080b106b20cec0198f8504fa47ec1a386d90d9e19cc1ad810503ca300a082c6db0d9e13ac2e981050ca62bda082c6db0d9e174c2748c01180e10c42e38b0281630cc40d0848106b609d41a380b10456149402083010ef61bf409981050ab213ac199c3d314e9041690a86d9136d02c624081a104ea0d1c199833104560d6c292804106021dfc3d787830e421de40828fe3020a08ac240824f0161041606b835f07d502c65ab879d0f0a0bc409984e909ce47d45f6843108da0c6c18f8b0107e2192405880550cfa041213ac33304560cc429281a109020d6c13a8bef01b2093c7f1427586660cc411581a109020d6c29292151896036c13a8fe287d7036c06c8bec86bf13a427385e708010cce0198333034213a4273835f0bce100400a91fe86bf06841af8c4b01b60cc4020822b0a4a06845c78f9318210d7e11581a109020d6c1a384e907d50cce11581a109020d6c274834d06660d7c1f5c45715f10d7e0d081e716e50d5e2f491ac86670684240834d04560d6c4da4331866247d46104331866212040d08c23086208ac1ad84e9068e2be2198c00b170d097e0058b60834307940d0800b086a2e0a0d0c1a10456149c0f3803f23ea097c8998c2118122e1c06d8f9284bf2dc406d825e8343079421a81a084bf2da47c98b6083432e0c00580390a4a08ac0d080db1f262fe20d0c481064e14948fa8b8d001600e411583010f061d240d041a38f4a1fd20d0c00b0a4a47d48fe8c0e831f2cbc1ea89728067107c0198bcf031e2f1c804866703ca2eea019c22b090200cc5df832700861494180877f0fca06845e2818f178e175c241825f177900ce0d08bc509f608ac07a818f178e120427384eb066244cc5b2803303462f0c1dc8333165a148423e8bcd08662f220d1cb6501ea068c0cb819d0e3a2f240bf8b7f01aa05b438d4333809e0bc409984e909ce13ac1dc8b2b165a0ccc1f5878d0f0e003c1af87c8866306845e2822b031e2f1c24082f1026613ac5e785230bae0cb41ab8bc307722bc41a28b6506620ccc2ad917e86af120417881331302260c5da8b7f074e2f342b191d6866300cc240804f03422f142eb852309f608ac178813309ce13ac1998b2d0f1a1e1c00787c901060d7c1be8bc2834308ac0c78bc70902068427486d909ce13ac17d83e71f7a0a4c8fa900507f611fc2898023052a0df45e183b916562b7c317812320a610e20c7c48106620d5c0c78bbf083e08ac20b848516c9063e0c7841f80162dfa0c7c0430a4a0d5c240833109d208ac180877f0fca107c5e2843115f10416198810508da19440a681ad031e0ef43e7441f89d2139c20f44fb89d2139c06d80d9178a47cc5db441f85f63ef48fa8bb722ba2f3a1abc357089a0d1a1abcb7f083e002c07a8357179a10ce1d580dc86af002c115843317861204274857f06ae47d45e285670862171c5a143578902113436786d909d619ac1ab83b9166110ce226841f0e3a0d1a20fc4ed1791105e023822b09020cc422686cf0db241ec335835715f90e2e3db8fd50f890d5e5e7864d178d09d612d8c10845708ac8fa8275083e104c625843503ca300213ac22b23ea0e2c6108409184610d40f28bfa8457149c1c5848105e204cc27484e709d60d5c5df8c2b04c2105461082fb1f7a0fec8028be701ae008c00e850d0baa144c1be8c1f03ce2dac803827503a608ac3ae84ff041615ac5eb4357807e149c1c580f509020bc409984e909ce13ac214832720322f3c17d8fbd07f640145fb80d70046)))) (q (q (q (ReplayFast.packedGroup 6 0x1ad44f38ce38c2640aa670c6d30d9a3ff405486b499b300a40df903302c533561ed83cb15e931c630b835895df2bac2308aee98cb084c0e882ab1ff9318e6de83391909317e0f381db1bd9317662e8ccf066e331262ec34306723b2262bc45713912fe60df8bf8989f099435a40f18be603c2622c5630112423c0514c438772389a620cddf1e7a3c44209835a8a77186c29d4c378da61b3435c4b8982162e2261acd37070e3aa2619c337065a3a2259bc2a1166d30be36d80eb07f5285636d8a14985b373c2088dba984f0f4c5744b4f88ea2d3c26f4c2381ca044260ccbad183206fc1d14c19846e2eb2102c27b0eca081260bc4db0fcf41b489443f181f60fc22e6c7e70b99304e35b82690309304636686d7168b185c33649db968a115c4ed4c0f86ce0f0a5d6d033175a3ffa327c64f1e8130360c9819f01a90d2617b834895971b4c0ac8acb05a51cc639886a298172b2c1214be397c62c0a603c5fd08c2130c86d4c0592920f344a24aad823e2ab48844c0389a240ea600c2a708d627925ffc61304e11d963aa876497fb36541278e5a97f71fb434f4bf9959600b2078c0f107fd254687684ff12a12f3e1188bcf059d2d3e36986d7169d2fde76d832d1d992fd601d8d0493670f7c4d94b4989962d224a9c15512a60b3a565c6db01d22b2a5f9c479022d2fbe28885170b85275e4eb846b08aa277a5f6c5e9047d2fae17c8ba917d302f41e14be584a236425f1c3db07a62c425f0cbe106860cb46704be199de0cbc78e4ae38c5618b45714bdf8a022f7a56cc11f023a2b62323cb730c8d2f7e28185c29753143c5d44bdd8aea0de25ecc57703f12f5611290d497a302540d249d588aa27525e7c199051d2f0e1508bc28c9f193c7a14bcd8dbe11ac26384f292df25bc20b4bcb896e05347cb4bc985f6449c4854bc78aee07da5e2c11f0c562dde23282a716ed2f0e36f81a908ca03ec2fe8b36901719e440549b387a626ca5e0c47908912ef607d90388b5b16b43b387610f861ca43fa8805027e109c32a445f88c6117c4c74bbb910a220c28e4bb5976a448a5dbc1c922452ed6871910a974b1b8c5d24bb187c22d525d7c50d0a26170a59bc11d0c5a2cda094c28f051a04a40e947ff859a1ffc1674bad82ba07e24f2c6e301f2132c4f24b698c5a28d256fcb6915be266a5d5c54d07612ea628a85c2974f052c16a8fdc974b06c423180ff098648225d1d05509e52e860d885da973f15b42ce4b9d82aa08c41674b9b837606fc1464b99a052195a4f2c1a909e61f043df87270e56279409f4b938da61b3435a4b898db605e4086912503492e0e2b6859e874716f41d14b818dbe17f432a4b7f8db63e1c0884b7781fe180c59b4b7385f6110a5b6c1bf05f617cc28e4b6988c22b7c4ca483d907620f428e4b67913e228428e4b65846a0a3a5b1c463036203ec82b9026828b03fc2a986e508ca180c0a2465b92ca26244ca810112f5195e32d86c10cad2d7e0ab83fe96bb13542554b5b8c0a04042164b57839235ba5aac937079a24ca58ac449162a110a5a9c09103f12b1e5948603158d2d468718278969f12b40cc844a8e631cc40bb4b4b8c0a295a5a4d0b122552d0e5a183d9079a29fa244c4891e260cb47774b4394ea0f2c5394b4189b61ae259dc4d920dd2ce690280a692870f2c4a14b37a2ea1952559c3d507ba2aca599c12d052528be091843894132ccc5178a08966703e407d8ad4945f03fc5174965966625944f64b3381f203ec5274b2387c62c8a596c2af0cd92c8e1e9893696431b8c26184f2963f0fa421c4b15824e0ffa23fc02302a611fa586c19905252c2e08e85ac960b12ac252815b1ead2c0e59d83cb164d2c06315843a95fb047409f4173835205cc09f4af988ae2d0a579cf87025d2b9631682a10cb12b7e231846b153d2b2e07681a4957318b408e8f8c955b3e240a14a8f99ea339c1c88c76947305840ac83fe946b11ac515c6e702863e2432a4a23825a0a42510c01d00f128663b0827a942b03ac1ff4a13a12a2a324f4c98921f6293a4f3c6d30d9a469a0a2c65b0ff61ca40a0c145031205024f2c18b02ed278e130842906b5275e4f3845716a526b656683d512990a6e14d8a5715720a844d3429b93ae0a9c14d89ac93af2b9414c89e693a7016c22546b389aa1aca4e1c9c313ce118c5a7498380c2260a4b4c969079625724e6c11f023a2b8a4e1c46b08c227624dfc5ff22111cd639a8b04937b28e42628b4e936f07e44dac013003601f24d8c05d00b60a4a4c1c28303a925ce3b1912292e303fc09f496f8d023f3a4b3ca4f154217fc54f496581fe27e2054c66708f1029605480030149254e131817c92530f5454947e78fee1f9a429c6050c062ab2428c0e9047d204e0da817c9023006c0fc47ff812a07e23e4d12115551f162f091a087af0e141eb47b98a56204a324c6390c911ed601d8f928bb71b7c2ed47af8062470a3c6c5211f511e2e22a8810882f06b420b435b8a660d6a3c3c03d13d11dbe01e92128ebf14848b2475d85ce457a39ac46b22051c8625e8fe48e370b9c7ca467f8a6619fa386c04318e10afe16c82be86db135c1b6470389aa41a237dc2ef0ffd1b1e2738f648cff010c17f467d91160f3444146538a6610941ad465181123dda325c49306f5192628d85190c8f16942244609836a42fa303c36b0182) (ReplayFast.packedGroup 6 0x26645338b6915510fde1e9855315290b8623a8bef09be0b84401811b087e0fdc3b9839d072a32b23b9c9bd16062c6450e8773138926f61e98a7e87ef0fdc1ed83cb16062cbc4e78773144d0fde5448c410dce154c58c8a1d16c62712170c4df08ea2f7401683f7169d050e1ef83d9079a2c3a012c02505be1b4c36681430b320b842e08beb17d20ea435b86130746160e00b801f00f9122676d83371d890b8616f8025028613c42cc837f0dae0b84638829500ca091410c81b905560c045d780d1061e1cd453185830d6213541388b1507f226f42448bf7208a0d6c51849bd95ee2ac44dc8a050dce0f4c84a8af08b071b5c6388af70e6a0dfc12285830aae40b41ad8f068b0726e450783f114ed13c626d8ba8828700942b682df0d9a2e0c282861b043206e41558bdf136a034487781431c2e0dec5f4414385be298c758402585c20b7c0398075043206e415882ab17d603440a18c99004904660d681b1130900962de856d0da61b6c36686d70d6e2ea430d86130b3e306428e8119004a00a4278812f034a33641b38b0489e3112458a81990e05050e180856d052a1b4c3668bdf175e2fbc2cf83471eca0e9c35b8ba917c22c142fb8c2f0286275c7b184ef87a62cc423589c88287019456d8c0b09e213bc2c189bd15c619543fd872902862bec4ec458387a628a42a985831aba05c45124a29966213145144c999eca0d1a605cedb03ba382a56dcadb1e812bee262898495b707747154ab195622bec5ab8ada85c30b845fcc2b108f12dfe02387d294c701145bf430180ba3a22170c2df089a0a5403282450dae0d14039821903720ac41558e8901a20b842fb861b0c261ac41348b8317520dfc1d78475140e112c180811b14c62a7c4ca81b116d128c650689f8940f1b6c21f8a15093e0692180c3210da61b5c225819909520c047778c99141a12c44fe430186423bbc18047738dce2d8a180cda91d8e103c76142e185be034403a807304323a245f582b1055606e41a2856d052a1a5406586d30d9a1adc180816509b6136423a859f0a0a142450a8fb501060b8454083db15390b861228a0705c21dcc3b887170e8a0424656803b013d281e7098e0708223822180c6d30d9a1adc16f807517d601cc2b6830107860ea42cf8505140e2dfc1384a078da62fe48d28c0a86031b4c36686b705be01d40398e8917d60d141908695048a169c36b8bdf175e2e0c5bf84d504e211d450a8bf91816112c0ae811b05a207a43bf8301140e3c84506ccad02d633d2503ca0d140e3eac51843019c26381c29783008eff35bc70f8f9303ba3f02180c04306021dfc3f28d891c113f0679f84131bc13e4e208842903ba374270fcd6f19ea077481e8f129c331e0c3a481089c133b540ee8e089c273b940ee8e129c0f381c0ee8ec8985f1b4c36d8c2f1f2603ac869851b005935b678981dd1c3d33d66b681dd1b79338668e81dd1acd32b668981dd1a85326670c81dd1e152e2636986cd04d21ad216fc21f05bd2be664c81e703b638ca4e6c54503a1050e4e6814295b32b644ec844f13bd2b662318af88e2b443423a42df85be31946474333866629ea16fc2df0c2e1b4c36687150d690b7e16f81b90e2a338461b82ab0da61b3435a87350c260a5436b8fc517122d0c26a8b1515b10b7e16f8f7a992f33bc0ee8c96989f1b4c3668577178e313c5d64ca7870a0e741ca8d3c98230e741c28d4c85bf1c5436986cd05be2a3e30b86b48e9f3f5c7f4865085bf31948368715186e0a5434a824501961b4c36686b5171209941348fff1e9608640dc8bc701aa3f1405b834b182234146098cf505be40946538a8f195a1d3c63b42df85be0e747c64cf58b8e079c5548a9d133227fc64ec6e72129304e6098e3503b633d2609c1e703ba3272608c3a517b91c567bd86d7182231c45c4871497531b4c3668c12971306d4606906d01aa3f14409818301762ea45f78b888e2b0a540dc82ab0e293eae31681c904092f8636986d70c8e434c58a471598221c5436b8c0d1f8a11244f08ad997c226e457b8a0f15b21b9c5b18a7698231c547d58c1108f13ef65ef8b829f570ac438a84788607108c18149b9936626e2613cc2715d93ea604791629f2b412c8e54eb18da61b3435b82711d62137a676c423081633b264ccc9903ba33c27c9c6db23c53dd609684748e2b15b434a8245019641b46328f750c361ac42cf912906fe06e47fe8fc501aa0994134904f0e2a31a44ff83d313ed1c560f382df9e96341462f8f8d22d21c543b882df05c20adc0b58d8e9f1b076c68c4f7b83723ff27bbc6d30d9a1ada7bac6d30d9a1adc1a58f6587563d8629b8b828e0b015c3824c6b98d6077463b4f5987a6226a7a1ca9d07a62a3279ecb1907a62c2279ac2f7069531962a281b918c93c860848533008642826cecd971b4e10446ce4eef821241e433f4ecd84e6308c1364eb1a22a302a746c27304fa09c2385c03500e21c2c0e24c8f9d1a323c0f281d91935323e6478cbe9d1b078c0f381db1c053a262a281d29cb71b4c35a4e298a8a084c0e94c8f83ba323a713ce270852104c7584e279d2e1054746460d8bb218326f6c44b08e9364665381dd191536262eb860c9a0b341466781dd192134160ed81e71c1d1e3e3c7836299c7185c23c4a1187be226a505c61b19c528165088a0516ae282a4f3c6d30d9a)) (q (ReplayFast.packedGroup 6 0xbfa8b1c0bd016e0de24a1cab31285457e1cb8d34a04b409469d41f1856e46640f8437386e60f128aec3d5139d2cce3208b329edb124c078476d844a3db43b690d4a2b315e424c837aa2ab02642be81f8a28f17ac1ff512f88f6384a895c5390c4944862f3910f89260ffa6c2c25104ba09846c245518aa2093c12d8e688aa336cc1248d9288b318ac22c85508e6704743998a6296831bbc5a04eb183ea030475851058a06144c312476f88461dba881c0b119b1422e274908aa1f717b412150ed899e2e9a4bfc21103a51cde0da818085cb0b9408e87368fdf25fc3f750df83320b3a7c6c1e71f19437637990db83720bb2563c1f503ee008c563468f8de61a3a869c5010a1a1892408c1d1039e142c40850d18de60682841c6f32105433e0ab84d9030543362fb86b6a197136c35d4bd183ea02445e850c5855e18dc3394e27892a0fe26a9c52d1aa536767138d9c958f142c2898241025117fe2ff8b4b158d430e078910c90970d1485748499096212401650bf87d2255a6a2c39b07323512812c3871da13c461cb839d1e213d0636b83010521347668a84111a3939ce2b8837a95e72bcc0d24d639ac634b41c08d2e9ac70e5c1c38e8a81430e5c01e82ff218a02825f5c3af17d60ed2612c395184902ce19b83970165357e29985271d25027e01d81c52282027a059c0b30149354e01d9024982330446af83871e5916062c08aa8971306f45c44c618c6e0a3a119c2330515315684f817c948f07245234c4d807205ac0534c25872e0e4c6b14a199f0e429a3fac7f5031228622c4c5630b11285e50b84cb16392e4684691468def022437b4033972200ec0194bf180363d025bad0c70fd11e3e1c0878f0cfd00ce02881e703ba2dd4058803318c22fc4626822b04c2354c2ab864d1e42315427a8c24989b002c5c84bf18bb2175c5f8921518990fce06d84150bae0fca6c5ce731b2610446c54e738852104c739459b8a6e166a858c4cb035a436a3d9c4bd21991e9e31a84428d7f1b0435f83e90872123c3d987a6a14316fc36e415b82be056a81cd03908e9423e7d780f11f3140e681c83c6a1070abc0d0507f82c21a4416750798c6a11bc2244fdd9fba0d1a834c34b08f141860c9817ca0a714e4184504b82f204427eac2f90a6a3f527eecfdd1efd056e0ad802ca08b1114221819f0dae0f1a81dc3c107861b5c81cc19f089540c634384aca05b0f041e186d3219540961eb905c9013058440450198afe0ec2347c2b105d91a2e345868f0a3940262da83c4a00b1a1c35b4fed817a0f1a7f4c0491ee13f9636b844a9fc7005c01481109fbb011c1a74fdb808e3dfa398c0fb0e613f562b8851c9f87173c36e47918f321e427e0c5b51f6b1bc42e94fab8de23e4e31a866a9ecb00740884f63868a01fa1f7c78507dd3d0600980769e7f07fc1104ef985be0442762c0cb00fd3b0e1d38f7e95d316d47e190ee92a3254487683d515d13ac65e391670789396e30786150745387e31b86dc9c2702648e24e0b8c6a19b2704c5ed0479354e298912e969717f45a545eb8bde17ac36e4b1b8c721b742f7844a8bff2c7456085ff16351e6e3cd877c99b317942f186dc8cf319e425d869e994f02d47ed4c9d8c6618c428e4c998de60ac40d04c718c56117432c4c65a3823e448d74b01823e11745804c4f8d0e1a0c3688c4188de2c52619c6ef05622d12617c1b501a93066307835897ef1bb42e94bef8c6a11225f5c57106f92f86281837c975714dc7b84ba98816108c79f4b898376085a5b4d08305252d9629a91910b390eb617c82f70a2a141c2ce83ac9677179c1fc45518aa21962598cfc11e25220e441888500592c2e280850b0b392c0e03d8059078d2bee024830a95e315bc2ce4adb8da61b242e940b181620142558d1bd1026139254ccc331d260c8c74f478b89621e2a547c63b16c9298e1508b0a94631a1c59d4a238c82288a1b6c68f06d928a63588272944b07940ec8e2c943b0e741c28d2e85c3329c1704a15942a0e541ce8d2c942b3a541cb8d36940b1b9c279438d9e0a356c1c68f2893b70fb417f4025804a3dea4eacdff03ba3ad230dce0103ba3aea16fc015003a01f2012c21f004904667b189db08d62752012c0250b82046416f8583140a186c3098beb07450fde4ca846914ed0096502861b02320b7c1878025186e26d45a184d5175504660128c3705be01d408c83f717d2281430d8310940f265422b8a98937b113c231899689e3147441e845711250fde012853b140a0d1c08c85bd0b822fac2dc86130a3a185c01282df017a2e2414a806517d206e436b8475140e112c0cc8813113e20f44478c9d10b9046608c82df00ea009414a80650d2a032c36b8c65137a31c450285f70c363dfc1bf84f104320aac6278a1515be0fdc2968d5d1cae00ec62243f78b8e299c4cc811d07ed285656f8a139e8a07747174a058d9a009472d49bd82320d1a401ca7f07a62a1a3b9c90512120fa447f42e185c20e1c1cb8ef885c335141c08d5282330b7c03a8073004a2e2408c81b51726185c23a821917d62fbc068881302a63ed208cc0250da61b34547802505be0d1403a8073186e2e2414a8065048a1b4c36686d704322fac1808baf03720aac35a80d10bee11d4170837f09aa2854225811b0ee604642e483d31326284c4fb477398820fde1fb81198232) (ReplayFast.packedGroup 6 0x1dd4279906b03120ee421d482fa42e484c8f8882e91cf0bec8868895912a22843c58898897312bc86b84b8914b06044524823900a06c442d42b98a32141c0c0861d056a228442c802b0042009c28a82f70a1e0bec0a588231206131437381ad09e61ef43df872b11ce22e40fe88b511da090c46881d7057205dc07a8b5685730bdc17d82bb057238e471e84111c7523b64118181117222d445081ad10b21b9c48184c509e61ef4473867705f20bec340890b095a066c0c887bf0e562e9c45f8751055623b415d82ed1eb6081c47c48ed90460604450890302962ef442d48e78dce475417187cb11ce22e445a48e78b5e16ac47c9213121d208e411889090d723c490b882e90470b6445081650a32141c0c0861d00560bdc00c82fb0bfa044476545a9a07623e2269c5a909a6133c48145a991de134447441818b5248640c0821f246d1f1e91988e6830316a417d86c72432060443583dd103506062d492192062066c0c0882b05f20f541e188e685cb0f741e5882c8303228437382e500560bec2d486c7003204440c08f0520620644343921909ce0ad445088590a320be437782ed052a0aac121901106922d3c36e8629204e1f043fb911b0ca90b9601582fb0b521b1c00c811103023c14818819b028e486445088590a32141c17c86231e122d3c23a83c5221a1b9c0d690270f7e1f1c39590ed05ca208a0c0c5a91e0a12bc818819b028e0b8c4508859105e06043738f9723fa213a44ec2f705f20bec77a8f250826372235ec8a105f61af2444c597076116a62d4821f113a22241ee881e913b48c42d4c89d11da16a41e988f5242e0f8c41948f787d228ba2d4c3e311ee485c48685a90b5622e445646bd8c5618b435e490d921a0f8c47b83d3242e0b8c450885911e21e2c463862d12de486c43648f791420be417d882f0f1620c41e9903b105923b691b88f711da0f8c41548ff8c5a231247bc8a105f20bec1e588f707b623fc484878b2076241291bd21711ee0f2c91952358b5216bc459523387a623b247bc8f707b6239a6dac3b91b6948c62cb82f705f20ec26dac2f71b8610446da4dc185f20bec6e283b91b8148be1ea83e311c2484c471522d879a0f7c47b522b8dce105a82ad055140922a617182e7115148a60d481af1035475617d862b23a9489e03e846ca44b146428385150a1e0bec315862d080a4434421522385460aa452b522189d2069422086dc979b06c45e650418dea068242ac2f905f62152479c2d92081231e17d88c7221a23ca904c2fb2411487e17d811f023a48728eac62d2439373617d862b0c5a47525fdc85911052ede5fd87be96e70a5c5db490185f20f4c5f488e08eb717843ad48e5867e3bb242cc9011b9a11345b988592442487c23588e4a4430bdc1a3884690b311a42268b7308ce21626e6c8fb0a32141c28a850f1b9924062278901109d373623184049b8f241410f88309b7316ac47b4c81852a0bb23c3c5330f0d06760ce86dc90d30bdc17d88691902103c2128efc90d30bdc17c82fb1b72371c6e68dd508fa102c4344fe78c6e0a32779c8b9115d1d6e06f82b7045a1d6c7f34dd982aa0b2a69fc323066e3c72441c88306420d24010801900f921a647e8f0521ae21a4481438d84ba096c6ec4389871a0e24779838f1a7d220e013802b00420064441921f85ee0d1a1c4c389073e35321a4c2f706520d2286fc231051a0a2c36890de910b076c716434986922212791c2f705f20bec77984111e453c2617b82fb083a3c246ec84131e6d4876468910d120d486e90c802705ee136c5f5521989aa3c1290bc2f917d140c617c82fb2061428e2d182e08e43132c0d686e3089e1c8485184f2a4270be48fc48b9843222e26c2c473236e112a2a8cd850aa1483e14281d4a41b167c170485590aa20244225209904a4434418520783220bb2902c7632201243637386e91219480e47c83cb11dd48066098af90d3a34128ffc1b71ff922e610d8cdb05ee40441a5854a90830bdc17d901110b601a467942e5916e22e442080af05c94756432910d10e13c1617c82fb23a921a626584c310dd01ae437806b10d133ae2378b738c6a2dca66dc5c105f2031c1e24c839e72104c6ed4c8185ee0bec7998f0508263752035c8390642008417b8019103601e40358c8119d6336c2098c8299d7103c2058c7e99030bdc17d8c8119d6109466b50d782ae435a25cc4cd0972242a8fcc5b50781060617c80ad015e060221ac6ef036e10d2480c46b08ae47e4480863511f547f617d811d023e1af28fcc44d08ae2dcc47d4435886a06828f9c23118c147c61f188fe8d7b232488688fa830323c435e88ae82a305440858180a3df17bc1fc51ed88de3eaa8f4c5350b3d478e12e8550a3b31abc35486dca3af0ea41e2479b8f360f928e9cda31d26104c75751cd8c3219c28e2c09706f9470e2b6856f0db94706235811d0542442a600c2db180136362f38624934f37641288d8c930b28244c28101134d46c63758672a34f124c2704929925224ea8b8c50322e14696093916ca3471b5c366867286e703041b951a18c1e185428e519d87ba2532862c6f3218902fe05f80970349466631a86410565464637791b0a31b07e40fa857b059d461e04c83b0a3030e5c01e82fea2eb0e746894f119e22359478883951a8545b631a8446a2cb0d7c13540418082))) (q (q (ReplayFast.packedGroup 6 0x21143e087f70572228442c85190056141c01385150a1e006417d818b0dce0ef62029225022244341de865511721bbc640819103f23fda1dec84f0bee210c01082f70a1e0bec45c81d516ae20fa0c5c18110aa1f0442c87a9114218ac21c818b0f7a1ec4246848f0ad211f421b842f077a0c8423a885905f60ee43c7808b1aad11f642c842f05ee0bec23a8efc877b11e45fd43bb85ca00ac010802700322122035c02b0032044403543ad85ce3bca15cc89108fa121c20983bb05720eb41de85190a0e18740c0802b00320be417d84e110121a7c46a83b90222370a243c3bb05720eb41de85190a0e18740c082f905f63c641dc86a087770eb445085fd10ea0bec17c818111be2024485814d08fa10a4208802b00320eec0888dc0877721d417c84d311f2241c66d8be9078622d441b80ab05ce06ac42d921f0f590ae61d6847d0a32141c30e802b05ee006417d83bb090e102c15c44878056006417d8f3b084a04446e943bb8056006417d8423082210a40888dce875b0b941dd84b9090e435c1de85190a0e187445082f905f6130c78f8f3b077212ec9098be920761dcc1f183ad105512ee3d583e911e912e617b82f9075e23ba243c3bb030222842fe85a911bd0eee23e88a1095e0eec2fe84110852216c8ea885905f606c490f88050f821c9c3d4813f08720a8490e43bb877a1464283861d1142216417c82fb07763cdc78c83b908ea10bc81d87aa877712e426e83bd0a32141c30e88a107761af41f484ba877712bc17b82f9077230e41d8857f11320eec24383e9099a47543738fcf1045133617d86df0cf220043e5862d07aa0f4c904821f1b8e443446744b985ca060417c82fb0c0111f6172818105f20bec266847d0c0211f41de88a105ee0bec3e785fd121612e477383b911f2485c909883707c6243a25cc5fd095e105425c47cf8a32141c30e82f705f63c0c17c8ffb0d7a0fa445084bb8976484c3d544bb914212ec3d5c8f9118e16bc42644bb85f20bec90b903b097620c235ec2f905f623d490b9213207620cc25dc3e30ee511f626683bd0a32141c30e82e505ee0be417d90d7097616a47878ffb1e0611f447588f524260eb22d4c1550a32141c30e88a10bfa2f24894883709622102266c3bd0a32141c30e88a105ee0be417d84cd0d7a12ec3d585fd10ea2f2425e8eff1dd60fa41dc85a9120d1eae17b82fb1e1e3c0c23e887309a22f2225dc5190a0e18740c088a105ee237c46d85fd09763c3a35ec5190a0e18740c088a105ee0be417d8809205a237c46a85fd1ff5133628c85070c3a228401582f700320bec2668f030bfa21d4088885b01f636da266c5190a0e18740c082f705f20bec2668ffb0d43138440488d50d3f485c909882707c62372269c2f905f610bc81d88c711f221b45e1884c899b0ef428c85070c3a0604450802b00320be417d85fd082a237c404890b07d2241c81d88f9022236d21dec5190a0e18740c088a105ee0be417d83bd1de23bec2fe840d082a237c404890b09730fa448382fb221a234442c885b104606c490f82a120ad0ef628c85070c3a0b940c082f905f6133425c8f270816134c1de860189ae202446943bd8a32141c30e82f909720bec793840b09a6104c78b8c4710b23cbc17b84dd076215fc45082f905f611d4886903b0c02228436f83bd108623340d886791fa220121dec8a10dbe060431685af109a21541de880b0cf116be31685ae8c03216442d88d10dce06c459b44b99142216417c82fb0bfa18042118f2308223c5425c83232302216c23a8779085e4434411878511a21f0472f9204899b00ac00c82f905f61334208842902223712266c5190a0e1874015801905f20bec79384130222372a25cc2f905f610446a542e591220b9425c85190a0e1874266921306fe060445082f705f20bec350880909ba480c26985fd07023c3a172c4cd24260dfc0c082f905f61a7c350880909be425c17280270a2a08740fc46a18796235234fc2f705f23fac34f86a107023502350c4cd24260f2c0c088d50d3e224401585070032227426990e921d6044234fc4c11121134e17b82f905f63bd479284111e6113361bf85070a2a0bdc17c920c89730dfc26984cd097221d221dc2fb11b2443446041898da21ada0c0c18903020dfc283851505ee0be485142b9822240720c4c1890572217a0c4c1891122435c45088a50a32141c0c0861d056a00ac01385150bfa130c21d88b9048607f473c8e59056e3b820c4c8a511420bec0c488e90d42443447f869e8d43216423a88828d3f00ac010802700320bec88688c5109216be1508ba0831312bc45088a50dbe19ec171885903121af441788b911e222bc2d787cf0f8613cc0d88994831312bc26b8189056a00ac28c843b048614540c0869311422294283861d0d3e18b443f469f9172135c257869f0d4222c42d785ab11ea484c484469f8bfa1b7c33d82e305ee0be43e5880120321a7a350c8b905f20bec350903b246a36e445646a18b4e053c257867b24261eac35082d710f51a862fe86df180e1a840d988070eea41ac1dd821f10591eae27488590042009c45c86f5043e1b7480880c9069209c42208d548313225445088a50dbe19ec1718859031110ee45088a50dbe19ec171885905f6443447381898d7a23f447d814f105e23c40c487cf0b5e3bca0c4c7c30f56) (ReplayFast.packedGroup 6 0x6ec440867b0aca11f443c82251be1159610e81c90b560b9c25c889f107618b486c91008a1f1594287887c8acb21f410e80270b560b9c0df81bb1666228c41d888111261b8433d8519113e18ac3e687f70aa60aa46384519837e06ec28c441d837606f420e8de6804f009c10f889a8a1f06fc0dd81bd059a0b2c3688b0c897706dc84e4027843a0b9c0df801f037606f400b850f1146207428386e3015a06cc03b84bb0aca21f40e4811d191a322c12482b710f2220425c80271bb2227c44b885d08d62f2a2b2c0190a3606fc284851703761444599889309e214545b38519855e3f9a28ac11f0dc60aa43158a3522161a6c5d1450f903a01a4283c51b0a12145c288883c89a707fc7dd44cd944a275225ccc99097112ee0dd8d04897306fc1588fe304d5123e43c888105aa217223ec87911460b5c4404435898a223a10ec87708fa087440e8877086a0f54445448d8dda42a2243ce0503ba3afa23ec877086a3d64445443b802e14247b844399f1a31aa21ac0c70b822e2220ec1dd1c950eb60348140864f0a3414586cb00f10be68ff8fe2804f058401342f785560682169c6d10d96481c16742b98c5a047439387630fee04fc531865504f703d488e427780321bc482141a398e2068c580418b8cba198c36e418187c6252a0bfc6d70d9a19aa091c3e307b624d203dc19503360c440bf406f8c661522033c04700f5009e0df81bd0d220b4a010d06d02f9006600c83e3103e485c1e9888c803301bc033818b004e21640c0801904ee22e410f88251062208440c812303922ed200cc18100de019c0c58019043e20a200cc8b90042143c0ea82f70032087c412807b1042072464a8c9b064e324a0c0c18111c601bc1d688348303062c4678067004e216413b890510ae18bc091910b0e461d840c0827a80df032c808806e8303072445c88b280df3cd491780190042032c03d82b880cf019479a806680db1da4891406780da00840c5850f03aa01bc47188471186087403388ab039206040f38e228303062c46188e3043a22ac0e490bd11c20be420e8c430a4a060220ec2f705f20ee470a41818392009c0c086450a7e15643e88ca70f0a1d4c4b9831e80df019415c406d80de01b442344058de219aa0c5c181055e062a036c06d10310ef61de8cb280df01bc0348828875b0be41d643bd864632d21ddc62f11ed009e013832100420bdc00c9226875b2fa49164349898a2e9a172c0ab0789009e1728027108e0bdc808834a85f71ac42d142e5852a0eb215cc2f708d9009e01383bb05ca0eec42c82b906920bec1de910d08e50ef6013821f053a233a1ddc2b91e690eb686e818085cb0f7c48042b9804e034c10f8515004e0be45f482950302141c15c859d0dd60bb215cc2f705f20b841d887c6804f4044013427799d60602013c859004e0d220d3c6eb1689009e14a80270317060437988b9031501e60c982ec804f0a540c088b921a2009c4548079030211bc42c9229053a230446588251192229c432811f00d202b40a580fb145901e645c90490042006403c8295191d062e1768193209201aa013c2951172060437981a1004e0bb40c9829d20922324035c637052100ae37184f2804f0a5401381810de622e417d82f9101200ac01082f70a1e0064088818b05da0ef4270819300d603ec6dd8c8323e6075c0ef8d7280d7216401580190222009c17d82f91012138443481810de60bb40dc81a7117221d4430887300d6206c590846f0f821ef443887a90ea20fa408f84390d8a18bc3f98865038e437a0c5c295004e0bec17c88090316443415188bf10c622f439088ba8317146414a80270a0e18940158019022222e401082f70a1e0bec11f81d71ade062c14c827710c6362c07d8d8683171464015823f052a009c2838625003204444688865116e181407d82471b25009e0c086f31172009c28a868905da06440fc82d083030eec17d82f9030220241d6818b03622284373885900560bdc00c82b9022221bc6e683bd100a1f0439387630fee196432a841d08ea4434432910103c2470215cc89103020ae487582230316228442c840505ca216428c802b0a0e006417d8623022a08fc38a8f0885cb06040aa82b921d61a241728b9d118a136c21a440583621b9c316811d0b5906061d6818b0362228437382b905ca060442c82fb11ae234c43384052432136c46d84b1100a1f0439387f708fa04fc07a886908ea10bc2b2843b089618b436586d1219a195223ec2b9086f0a548ff43ad91421b9c0c582b905ca060442c83ad11ae234c81392190f82236c3d4840516c60a8485f843a880b062c0c0811d023e10ea1d6c2fb05f2202445086e70316216445c83bb080a0eb447e91fd115e2f2c05680b510d5101645086e70316216417b909500ca41a41a443bb83160aa4450418b87760ae445082f705f2062c2a9888910ad062e42788a10dce21640c583bb0572485c90d8839204e1f043fb92250cb20a547bd418b8302211415c818b004e145484b81f919b620641ea884c83170ae41dd921903160ef447e84b710dd0ef625884c510e5062e15c83bb243222840c583bd10b21b9c40290270366206a1dec8a110b223f4915886e8317213c1de818b03020fa442a43bd880a1f043fb88a10dce0ae442c85190056141c01385150a1e006417d83bc880b0604422418b8302)) (q (ReplayFast.packedGroup 6 0x14a400486db0d9e13ac02885d3065a1782004c3850ac20ee4190805102661cec33c879500120d8a3c3c2ef016230ac3b186d50066260407e8bd718522e1c2b1805102660cf619e87d90f191dde82e803b22991c76058844d100d1bee27484eb18ae2caa2f0c5c715e910ce04580890eed0d963e78c59187e354c5c7425f86ca1f3c36a803316c2097c07a85e116d61c745b784331aa62de2219c6d5086600ca2f0c25f16c21f3c2f08e190daa00cc3c386fb16de03f45bc45e18852104c5bd91f516e108b62f0822c9017143431142ef85de0bc460e48078d9e13a436c866b02311f3e05887cf1836096c0058b968f9f097413087ce9003008c0fd47cf80162e12087c045021d001615b80048f9b098c13e82b28f9710c472f47c7819a2dd225aca53096a2962306c53104a218323bbcc1f13022f5a36ac6d5016301440ee80b08dab1b3c36a84af0d6e1ddc3e587c7130d1f2e25884e7098a130c51b47c78eee139c26591e681af13a427380d701b60fec62947b38026008c08a47ad8b2e3ed23d5caa1096a2a6a3c9c4c309622a9a3bbc4af24211dd63ba84c309622c923b9c773143e12d450d4775963a12d458b4773896e132c592476f8a2614142cf47638bae1764610921517cd1cde230902685a70ffc2f386830d6d01e615582d3179e0a3c36480788e671bcc03c8c608e5f17447e1472184c22f9238ac58f0b2a11f2382c5910b3216b21aec45707a60d72362c2b11ef5113e22686c507a627644e1844f22da277a362c44d1392113c23089cb22da274230cc6190c2211f235ec0e504ce045233ed1150485049e33e812708891ace34386b28d43135c0ab87368d3f466c3354691937a281a0b0c1610d22449c1fe82ce8d3709047a8468b836e1bbc0ab86c709b2426a340c0c5005919f622185f90c7208fa33cd17f0639198e34386b48cab1b5c366866c8c5f012489a401980324682304c0190d15056e00c815a8c03006462a45ef8032427a2d6c019193916ae00c8e5a8b53006450545a58032279a1d1c0190745166e00c86088ad30064892456580322c1a28ec0191fdd146600c90b88a230064826450f803240aa27fc0191fa5061e00c818689e300647d344b980323d9a247c0190b4900b600c802c88fb006428e445988c625c221ac6970b0d107619b918086e707746d1434998be3642013c02707610be631a846f23c90af668781dd1a690aee23a834e828b06b40a242b9835a0d22119c0bd23ad08263728458840b13fc4a842018bde389a0f6c68716b907ae01d8776839714bc3b741c3824a08ca0d1c3a70b3505de3188c18828f16e41b940c3803207fc10e80c2828b1b8c5a4413d8352300a09dc321176102d616d89e4815b0aa40a24027876a135c1be401f8a1e009c44d8205003e08740df81bb037a07246f38df1057a089443c84b90aca1b9444f40279136009c0bb91ff052a1bbc102801f043a06fc0dd887d1666420c17b80ad03da07ac40b8893113e20ec43c86e50aa6383c73381a30396070c0e08229044e1c12056c41d003f007c05a8887004e146c28485170a2219f45dd90c11421007e00f8177004e02d444384db225241b4032818501ea3d7c10e851b037e142428b81bb0a2220ec0d880ad166621f40e4829d023a04ec3918761220241e45b340ad803220ec00f8177004e02d444384db225241b4032851b0a12145c288889309e202b205ac01f07b60f2c23e889a815b047c0bb8027036206fc0de90331102007c10e82e70376136c8948f5f030a051c0ab80f5112e04f434087230e4e1c2405a888b2182226c2d586e90f9a18a431780ac831b02f41e240ad852621f200fc81d02ee009c0db90cf23fe08141048201113e225c0a7821d015a0b9c00f801700ee063441d4201843a02b414a82e7037e06ec44f889710fa053c5998893040220ea104c177040a007c00b84b9210601dc43e821d037e06ec0e48879107608940348c8c840b06fc0de8027206622020c6c1af0e660adc0c6420188ba047c0d780691ff1063610e81bb037a07240348c8a82ef08140bb885d035a06fc0de8027206622040a5821d05ce123c15b82bb097220ec44f86e708d6063414a82ab10fa18b415c873304021f320c6c027037e0be4135417790ba06b40df81bd004e40cc4408205043a06ec2b485191be20af410f81b911363ff42d586e9052a10d40bb87570412063428d85090a2e14444478b63107905de3ba872f0f861ba40d681bf037a009c8198881029606ec1ed8e0d02ee13cc44384d5111e225c20487b28a33087430081bf03762ccc449821f11361ba428c883b113e07640ed81dd101915a642e81ad037e06f401390331102081410e81ed0b5215a410e85ad0c03072443e45ad837e06ec59988930a3220ec44f81d903b60774373880c8ad3005c40e885d037e009c34a8029037637c4688809d110e165c708852d20ce091412785688b533cfc10e4205840a143e013821f103a1bbc1ee83d5110e42ac4454205837e06f40139033043a07fc110889b037216ac7fe8205091e1072102c295043a12e4155883b113e21f40e4811d0c5a0812283c7931f5111f685e888a800b178400287c4804f08740df8029037606f400b80270a1e228c0e486e108fa3764166885d0cee1594283887905b603e42b4c10f1ad511f601388a30dc2087428781c9037e) (ReplayFast.packedGroup 6 0x233629a861c919711d41a348c9897200b402880ed0525231e29a88b8918b056c40348c38046472a460c9d308e522fe138905104850e4e65e81e71d75048629281210ab10e0e1cd8383072634f245ec0dd022120e60d2883891773e3463948b988661872195c32b1a7e3ba41968f0686570cd419588e48c73123c323901b0c721c5245bc63d0a9122d66fb81dd1d2522ce29b830c916316dc18043bd877a0d0c19c8e92915f1b2c8ed4385870a3542339c66d226619ca456c2450c411e461c3879091571404286861c86fb0df424d83b49153025c0ad837c8f370e543cd8fd88f230ee41f287911f5112fe23584be914f15ac04783b91ef2040a452c5f90231228e1dc91af0f220f92450ca1d1869227e0fa812f09fd22767088cd103c23b8a44dc43306aa09c244cc58d0b2613c443a428f90be0a3a44bc11d22a6440244ac0491755224e3728658912310cc311488f8b5a19aa446c3811a9d222e2f5859c8d2717ac3494889825a0142443c441068d220e29a91710b39220622b80b490ff16642c8885e8a2f145c284859c825f006c097487d89223d5a43dc36b078921e6504898513b118de379863690ef01840e7487590be02c2439c6eb080d21c609981d490df02c4099885f03a9049e7568126884b10942054429881610a480e486da11618f423e486b88f2382c239486980321952433c3d312c521960758f5690c713948d383b090c3218421284271d2d218674884291d79108e2118da090bf18fc31d847c90b33ecc42c485b8af202c242cc3dd12d1215e32f8665016104be011812e8cd3198433480b090ab00945cf484f8b461a0c23e484d909e2134667484f909a0cbc767484d865a0d0c66348498b5a19b2423c10b0ad1211635b86d10a9213c2421c5eb0bae168a420c6430bd520fe2a3920e8d6b1bac35a483d8da21b24336418183022b5241dc95f12b617f44b04839825e014217dc53505f520de74382611b2920d68f286710a6a16b2419c059078520c629c8d8c905f20bc418891502022442418c0fb01fe2482417c91b129603e4492482d8a4e14b46b2482b9fe245a20f9c1f3005904ee09d8b549053056c254482387be208a413c60909492096074812e90470f34570413b82760f5453a47a1891e111237bd1690dee1c4213ad05d0f4209d2410c2611db9207e1aa823e82bb05741e6815d07be2b32251c4a30af20df2250c4a103391a7634e85868957182425541fd859207f240ec68702c5206e045877690330ee4632436f82b60dbc04d4817934e09841278e76901f0dbc253415d957a0f4c55d415982ba05640164807812e0dea3e7c56901a91f1e88a80f084633fb45814079846201e23cbd0170ae60ec2061c0c3042d1e1e105915480c3018402f80508ee7066c7db8f5d0b720f1a3b1c037072e1f1a39dc0d300a11cbe16180508e3b011407b440b8e3a102c6e984231b6d102e205840d1b7d1c766168ddc8dff1a2435b46fb818e3e3a36ec46b0dce2b947c491c08db7025402846378c6e2cb236cc67b05b242c236ac1b720a11b3e02885ef01ed1a1629a919b220a178c2f286750b3919e631a846f0ce5002600490b28ceb0024397418b8012062a2f6c0091c1102fe00480be8bd700248e145e18012451a2ebc00923b1148e0048af28a33002485d44ff80122f42275c00921f513a600490a089cf002450c44c980122c6a20fc009083d124600485ea8867002466c44078012387a1b2c0090ce90d8e00491be86ab00242f6433d801243e2075c00901d50cee004851884bf002485a422b801242220d2c0091f71065e00486848267002480141058012203a07ec00909fd03de0048f8a81bb00247c340b180121b72028c0090349003e00481bb0d4a1aac2c8900308f9002e26487728013003c0058008806713e41b14009801e002417e803316fa47ec0cb80b1172d00ce00786d500660d545ca403380121f3c1ca835a801f01440ee80510456002400787cf06b5003e004839707022e2c0048397072a1b5401980fd1729002612f86d50066002402387d3001d035e4b58b1107aa257a007c0f700121b5401980dd074a0d9400780d7080e03dc05886cf0db20144335864d0921035e00780090daa00cc06e83a501621b6c36784e909d630ec6338c4908620ee402885d30b8e2cd2007c0090daa00cc06e83a50162041461d8c67172e312462982f10772022c8fd91af0df62ecc06b87970072014400780570455041607b80b10d9e1b6408291fb00a20cec335864d08421242082c0090daa00cc06e83a50f9e314461e8d53171903de00486ff04bd037607b80090d9e02c436c80dd0cd61b6c2e9805109d604142e38c670c9a2f8a082c0f700121b3c05886d901ba19ac36d85d309d2275a07bc00901ba014409986db0d9e174c05884e709d603dc62d8c311896316417885d70b8e041461f898106ea2f6c5c7855b06790376425825e80131b540048b87086602c461587cf00a20d5429180dd01960bbc604438ba29a150a177c16b013d037636a800900a20d5406e8787183e02c4615822103fe0e2c5eb820b03ba2efa06ec0090daa00cc1aa80f501ba1c7460e800900a20cb45c3803b0f0e307c1c3843307722d643e784e709d6165c2a18a91152e1cfc3a386e30f0a1c5c3dd80a700aa014c5e54009983a1e1c60f83b905de02c461587631852))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ede00f85b10b6621a25dac6e3176e00aa5d9c91f07aa27da474c01f11d23ed25d8c71701492e9e0d9802a90c3158c5d0442390c2365c2118da69213242463648d79f7e0bfa145c28d0516217c0cf857111ad2c1e0cf88d6904b20943974911836606b448849af935e2c1a5d0c52d231607125ceccc304c231ea5cdc49107f1091e12c8247195d2e5e136917704e52e562308a569357032406e47579d4e193475545558aaa2aa2103c757040d0a7e14f89aa971f03a411f4b8d8dea3dca5c4cb8918d92e2e8c3802c9713079c69a4b878e0e0d3c1fb4b859dde3a4a5bed11913312d6e54482a9132129a65ad893c93371284028498b94d2266c14f898a96f7217c1484b79a3a22e0c10b4b758b822dc6063821695bb0a7456e49158416204403c81f7122a07d2408c20b10212dbe0088f6496d7217c1464b67a1ea08825b0c5250a563afa5aec0e90485012e183804a96b70f5454a4b5993a6466a5abc21704412d561078bd8956b12bc4b849a9931201a4497418d87460632383cb550e0d0a5e55a8297054626a24ddc21f1289268691189bb054a26825aac1e303ca33ba5a7d22313360a944c44b4985460a5c4c54ab5956a0a744d04b4581d209024d7d223054a26ba506ca0d1c0d2cf61d183c081b3036406d8e70893f127c1ff4a8d94920f7c52a43cf951a0f3c54e49e793ce29da4e9c51313a5283e4d980f9141d122624483351ea5218e0138862965b3b4440d8d3a96333bbc58c9141195a33d4626808b1dee077470a4ad9984a3514786839d1a812ace2e98f7317b92506559894092f3149c2ac9085163125b64bc83d307c625b2227c04502f605e4004435d95b20d742274b2b8a6e3f72592c1dd1dbd2c7603a8b1181a214624b0cb1112c105560aa817c96372c6c6a0816f19fd2c6e0b8816b1b752c6650381c4962f1aac3528874962332b40ee83871ded15362a683b0961f06648304b0d879a2a4a48cc91907c64572584c25b02112c1e4cf8a569603430c23a497992f20f5459e4a6985520a745344af587962a4a579c0e9005910a621f8346884f22dc278440f8e2a16cc2a4440b8852102c213840e933f0aa44cf4ae594fa154c53d4ae19b46093c7304ad58a6a17ac352859c9207216c1ba464b8c96144c88744a18942240a566cbed01d303b40748050958b216c1bd49af852e26ba47cc6ef11f12a9e31289cf975e10ca42dc57510b526e62a98a54936726e44d983cd139d2a6e1808fec95230e8c7f645798aea15e43344a798ac620aa4aecfb312ba0f545874a658286309a531cabf07a62b124d6c9ad07c60f4c4a44a37828206c45d14a3587962b32203c40710e1247600f80fc923324741e98918945f0a8c4c849c58af615dc42b499f853e267a48bc91707c62712516cac507c6251a513c58b22a9281e0218a06943f1bac35b4a1d9ab605ac6ea4a1b804a175a50ccbdd22b202c250bc4d903091e5e28585030a261e5a508c4751f5e3db48864a0ba2ce162e87a858a940f00ec01f8cfe93cf0f7c54e49e587be2a1a4efc6d10d9219aa091c123150d276e709907f22cd1b764c38a8913221b7452f45f58dae1b4c2fa83a290c7218c1da49d987c624c24ebc95b07c62c6247dc6eb11f5274e282859c9257289c1ea892a8ee30e8c1e342dd8e8a1dc416e49cb807a276a4e4c537074e0c324decfe10265269e19688a6932f00548054987950e154c5444985930a096c1248d8e930b399c1278dae930324e41ea8a8c8ec70ce43b1400f8b32003a3a5c5210e950bbe12d82ee92e713445ad445983621162300c01f0c0123f636588fc90ab087c42a468d816e035211bc68d046d23c62b888f0901f06b47b7415f82be203a4b8c6ef0dfd1cde37387368e670abc39948d38086445a38ac01f0e2917c62f888d28927124c1d2850306f6008c4b7c50507fd25ae00f847c8a2b115428a40b38a4a02ca2b2cb9b0ac9169600f85a492d324d41ea8a7e92c338541c38d1292bf143c2a449519caa3c6c71588a71e5124968af8e929243096c12e8da692370324028488d96120f544ad437d86fa0ec2212c14b21c90a3e14781bb05150e0e1c1888c881f103c2128f02922b142c487c01b03a517ce2f98a391d7108de11b82cc921b007c2b4490b8de219b2484ccb30742330227dc4fb1b5a093c73249078922209a482c48f088d206e1c8881a88534074214903f0815238687e88e0920703ac2f048e1942e130c2628a1e911b23847f5888c8a23164c376851109e2422a480c50f016121b643680b0828b0b640a248ff8b6e273247ec1bb0da2217c08248fb8b5a223c35280b086ef025c1bb445f80c2074a0aac15702a90fde22f83f691f31a1c05848f794ca04fa442c4790bf11a4e64b81e7110905560ce81550d251d463a88ca688a723bc2298469132d166e00f859a91a3234447ac1e503c6333a059c03d0165237e46f81e503b2383a478c3a722c523be4c7845714f123b60ee8e048e0f1c1c75a438b80760e2a475c0451df123a62d885b30c321952473c13303a123968ee861504ed15362e98f730a99126624c84dc91c70e9c8cb48e19fd6350246fcdf503ba3a1246ec01f0306061402285ee91b733340f38ede91b30b1483e48d78332026c25c48d58bde148a035c06b08e9234e16380ed0485234665881e71d09233e2c9858d0ba216b442486a50ce9) (ReplayFast.packedGroup 6 0x17ce83e8971124d17be6158505200117364ce8f508a9f2c1c5bd41df9b3a20040ef8d6e88832c8c49441898dde211205fc0bf0be6031c00f82210a9e14dc1d58307074e11d487a8ecd055617341698c49089606240a8896d12ee24a422089188b9b245449089268a9f031c2f9822121ea25dc05f815106fe0c8449489190aa60aa42a785cd1eee062447c8beb17e20d2a2e6c6ef0b321644122844d06fe15fc00f86a908ea21b45c285a70556173431689d88a9f25dc48c82a91252154c122832112da2e14155844193b22f0c2a743ad85520eb2169c199033e301a0a8c92b07c605420b7c72f02e205bc67d4151924624aa05fc1b708ea17cc22680c7003e02fc14a82ab08820eac1a28307074e12ec0c28f551ebe05442f7806305a603d41e181c7089618a40c4854f21e225b4494889717021fd44ec44418be611d405f82ab036e031c22084bb030a3d547af83af02a2060c1698571129a4712220c0c709b6274c22088be8a9f244454e40bf8be6031c00f91ff034209cc58582210d96042c05f85370756153c4b040bfa1ea06dc22084bb1ebe0ebc05f8bea92c33d7c560489792520f8c44b491187c624e244bc9131262225c49e45f392c2244446580810be611d2561c475218615422f9c2b30aa2088417485f32219258648882b3036e11d4096864112c206147aa84bb01ba2b0622582d3a026274c37782d292c3031c1d484db09ae274c4b09013221925860db86d51852441c12083c30aa226b2488c91108ea25840408837119525860c28f55210e06dc8ff81a10f6608bc06e8b0b13a608843668217022a09040088faf03a9244606383a91222258404088371359258606383a912220eac4d68441106d17be2f78182929b3f941e349218b223ddc3778c3492230f0c0ca83c10d9a0bb2465ca5507c624ba397cd951d0605b4695464381c2112a063c0c71896031c5a684750c8640341a546438b421bbc3b78e17202611040c48f5f08951106227834a858f2f945618ba8858b15cc5d6907c818f0b1406391d10a6e0d1a162c2c704e2232c8bc876f0b42031c37782ab04420ba4107820d058a306432184410e5d031e163827111960aac0638858917f441c45f40c7a2f21dbc11082e90792031c074867d12410b1616280b08247048c1ee83db1275232e13982c68bbb04645df42c7858e177404042c78b421dbc5168551106e2164159827f05021bbc11082e90b82031c16348898ae641f45a98b8f1759201e0d8891081db08fc11e80ed1fed17ce5e883fd0be6083444444c189822b022eec5a10dde06dc8678b690bba060c35b88071fbe21622eec5a123fe0acc37782210ede3e8435489610bba2ccc46545dd8bba253413f90e702f52da65b482b316e1268e5ca8c3913452da65878c29030a1dbc2d08b71036e1b540be8b450442054c1178b69050a313610985d696e347fc2d0463b8a1a18ec0944921a3d639cc2e08b710036075241bc259124220da625cb4d068d096612b825504b236ca3abc7571d49208675e8eb30c9a3aea11dc0e904750e361c6882098934654576c7c704e1241e2868906929b0a042f54821904236b21a0c94d06822af2033c05d00cd23160cd88c5078503161e480c4884310242108ed689fb13f45764827904e129c0e6815a985747dc0ab8c2a988f05fc1e04c43a35a14348d94a21802a288261fc1b711b930f606083c6929b0f7c1f0894c895b056c256446788ce11a44e3487b805a030443d491d80de2472598cb310309224e44982b2987706dc3004c3988d6295a576caed07b63d3246ac10d11a930d6213886c9663045407181829437286c3578b30986305ec5b74a6599aa2992616c27d22d5188e4e78622818b0f0c1e080c51d1130ae80091f70a1a12aa48dc0610506246a42cc85912b930a60cd819502f9309e04991ca866b0cd41944c2584fe0a04163c2c7033a0142610ccf703b638da60fc1e703ba327a60ecc8503ba31e2340c2491ce90b2e00f83670ee20b2c7f045c38b8602c2060c0c10d012bb627e8f4f15d9306e1e380c11ce5306607484ea83131b2c0c4492387a6248a604c8ef0d252c167ca91ea91870fe47ab88c31609097612e8d04888f2cc4223434187c6251219ac341066a0cfc66e496184220a0c0bdc17b02f2014245dc2af08f1224e23a86e596662f4488645c38266170a1c0c961072e0e0445d45cd8dca17344494c078136123a163c051058e2d12601c68723dd2fee29985310a4e3c4a213c6d3084d26f64de81d284bb092412e8bed995e2f9e0f38e7a9587079c5614be599e6079c5f24ba997523c042068f1297cb3d2478584111e712b4e7778ec6958733b466b840d19bd2b0656984b31581130626084b115852f8e3658b3097b7055c2534bd996de073a5ebc6890bd912860e88877139a151c0cc819b0942112a5e8c0f1222a3ae22f8c1d110ee17c40994bcf87f22ebc5cd4bc9847a2ebc2f642dd9e4232b45068e071ada0b740f54bbf977e09741248e76977f3b741288e6496631b4436b886c900f15c440347c78f8e453a516cb3114592ef60bf881f0aa12cc61ed919c933704b4320899b2219235e46b8584903b0744099868903a2073c43b81330036007440e4801966240f46e884111b790b162bd82c5100213aa256c60909590b2e0cd82ca8a9f0db42a7847c8db7024436d4bbb86ca)) (q (ReplayFast.packedGroup 6 0x22fc1f4900d1b9e3bfc07f8eee89430f6c1ee89ff087f087c48f44118ae247a20bcc32903722a5428c415394a22964905898881cf0bac00f832901ce1f34158841102f2054c0ab859b08f2191c3d086d70bc1104610c84a10f9a0aac88f826904c60914194801f01ce15a421781650372032c19d8051010626d419087cf087e0d145fd841113a232b446987790f0a1e745458d15226e3432545c1dd1cbe351a4e8c245013f032c04f441197f6027c6708cad1a3a10440ee8d588f9f1284073801f03720cec0c183290ad201443e787cc89df270c4e8846109dd274627783d308c627423e7c11b056203d414a87cf1fda0f0c8228607004a455a3e7c4af127e292454547cd81ce0ca408a44a18652007c073810b83721f3a073c2eb043206e410f80dd0216039c07280bd01a2443425082b30f9a199c237825d02b92a567aa8080949311ac0d89055027d1f3619491351f320acc8d2811489ff0ca4164c1b90a31067627f82c9033a15dc3ff468185622b7a194c045181a2a540228219009200445568aaf15820aac2fc821f093627843498edb06521f343408a489583073c55bc7350d252abe5568a95008a086400882af17de073c2298692955b2a542398a95008a0864008847905620abc3308667039e112c756825d15092a56022804906952a2e10f8a9507a62aa2542c21f1519291e5238a3a950745d470e4a77843e1002535cbdf0c45299603f8b8694c703ac8904a358bfa2e64590493389b60612400ca7b07c624ca1b2c19b06c91446400851083570a140e84175835602740ba45c380c220fa251c283050a014425185c2943f1b9c50f49ab836a060c085810d121926564ca89ab14e5287651a9113143928d66d68d3902da3b6250fc6e91551283e3758b9317ae1ad24acc44d15be256434849e593ca27ca4f6c21f141d27961ef89fe93b32b2c01649ab87b629ea4cfc69715fd00860da8020932b0f644f243cd879a2cd20fecf4503fa3572161c27f058601424acc63506b112ae0f68b0b09550a4e5a28292927f087c5be4865887e2192486c90d02f524765418a6b15122a143c58a80903704645df86a88af70f2c59741fd90363caa0cec095033a15ec0fe48938336224a48dc1d915310f3e1e78a769187430c7d748539696214c52c48bf898a130c50147218e4239f41278de2912703ac449489983ce321a42dc5391fd1170e42d85c2872722641c9489390ca2ebc43e480b8a02202a161c095058647845a248038a72177a36fcbe308951aa6526867d87a629522aac0e90aa9189e16289268aab2e3c5d7881e8a2b076470d449b95ca155c2aa437789360dda275c6d10d922b521fdc3fb0c35138e53183db146900162b18004889f14dc8e8440190060f6c57a43fb83b238ca1b2c19f01e6030218cc44f20b10b766bb83a119f108fe18c893e824f17e4093420191862c120c4cbbf0c4e0e32036cca70fe62562005c00b00da199c1a3406d801601b43758201068e002c1a582af03120efc4cb806d0cc208fc11090f5031e0b746018f5707f6287c26a876e85bb1dfc626840a847f164c10d85cf223e2472036c00b0de601b4100c46f1f2501b6005834b03120d1c37982af077e265c0328295089a1984100821b0b9e01b443e881f081615444ca8ab7155e2b444a581af0392448c871907084030efc4cb89d316163d5c11f90070aa21dfc0c0406d895e086c33a85cf223e080440f877f0aa22adc5578ad715a2252c0e4806d174d083e56483d512950626158800b868e002c0c48221003e083c87a8858831302fc005c5cf0ba2002c29a801f031216342cb86a510da11d47ee418980161744463400b8b9e0b7400585930b1a1bb400f836505660624354887486cb0d2c16e800b0b2e017441f867506ca175c3438bf1132e0acc61f82e9043639cc0b183c112350b761a3800b0b261634376801f0b9e0d2c155821b223e055661a847480170d1c1a589970016429c0aa834b0016086c5f890ef112505561a5800b0566086c5f890ef0b9e17441748065052a41d4142827d00ba14348be813302aa154416e80c91336295c5278a59125e29444c489ed16961b7c0d5851485bb143428082cb23f1002e1a58bf105d2265c155800b2042011412f90f701c604440ab8beb1f6e0e0c4c88a8b14be2a242d78a8080170d2c10d82ab223e09145f890ef0b9e1744174899717f60c8444d82710cfa0b7438a8e73117e138c1c1800b16322b4a16ec5cf132e174413884eb056a226c10d911f048a0c8445b84010efe0b72420c2ab108125de6b081e718e913a631f84e8841f0bac107826912ed083e29a82b31106164458b820f0426224a4bbc53504ca2d94352859117fe11f423a863d09d1258e008801d187925861b888c88eb70b4c5f74019803216b427441cd839a1592351c75b1a71031e37180c70d4525361e583dd12c524ae1e58948925331f4491c1e71b5d24865928e0c92333b7476984151b5924468b282729133078c0f28cf0912f024c3b8475b9a4a34846ab875b1a99219e1698444864b0c944d58110908b0124766414382862992071c0e320950a96152899e8e970e743a548018b7a22da251c09709451fd637688988a2b117455640c783621452002c249000902fe11080c7017e0e9c314c3c9088102fe05f8346845f421c0c18153045d063e0c783e310cd) (ReplayFast.packedGroup 6 0x13441cb837f00ea1b3c39881dd1bed1cc61a287d31d651b3e08a844d068e01d48ad44d186fe049403a915b124904561438125022a121c1ce82bc8513171c476411580ea01cc06880d3051209140df80e905ae04540cc81590d9e25f441b4115848a0b444be8115106d0b5e36482ec851304940df828701a603440398075019603a4016808305ae032c14442d79d7e0e2c69b428985121ddc69a428987160af2143c0d300e60b5c1058915238e1b6c40882ed20ea0a1c14486c90a161ffc56342d7a1ba049406584d10e6223741bf8955068a2b7c7408e431a623ad475b8089007614b42b1838b10560b5c6224955876a0ec4508834687c7295c1f18a50923f3fb453b48dd80e638a4068887b843e0f1c200473181a6087c10c891e8dc30d141d581190b03237445e85228acb05647fb44d180e608640e743318b8e228a092c29521ba04920e1c1e51e21049614a80d31ffa007c1988219052a034c068807300ea087c5a7898b133201e4092893f07b6070c5ad433185520cc4911436f88c63ec415c4331852a3dec19882b50432034c068807300ea087c00f829d15520dbc573812507b62ca40e183d3167d0dbe10f807500e603440698295043213441988f7b003e2aa415a82d90dc2262c092856516b616041b78a9e8acb08644c58331056a0a5403980750386411a198d223131601e453841c39d621cc2092c0230386049419885650d9626f2398c02d10f60dac5838f4089a30a5491184d11316288c348847514491346500829500ea086488f807320ea151c2b2802301a630ec4aa895a86df19ec0d4814b09a21cc2097c12f06de310211ac2350c75256e13682731d9a0a1c48688dc92ab099c14a80d321ba08641768ffd0d96262c4558128923f41d47fe8b0a8adb04bc36d41ab8da21b2c09981aa85f71ac417d918f22fa15b48b988d38a6a15bc0c5488992aa0f745754883983647aa427cbe3088515be2b7884e89eb13d448f8ca489eb234c4448e4d110637a402e84f51ca208640e788a5855e229248fc1e71ca5234e4698e409113394c44481e71949222668f8533111246043c18749110637a40dd805d01a603444698e411c92086458481cf1afe0a0c15583290d9d234e0f28e5291130cdc729488383ba394a432c16b018d217629a8af1173e215c44147658eca44023a6c57316a60fb60dc80d4813f39ec04f83ec8e7714dc1d3859e85df14dc898409f9cf6027c0f38cae813f0bbc04f820b1c7a07fc39d8d2885df39f417781e51cc51cee3288f7d0fb21d2a04fc85d0e9a34a401d8e7b0a4e2f9c657911f0c6e2d3c731809f05de38f473485511cfa150c1ce80a70e85027e5f38caf00ba21746c98d290e7639ec29391c71cd215445f8816b013d21765f6874d008a408c0698b108e9b09c41228d290e7639ec5f38caf00ba41d481181cf0a02142c065821f05563dec2ce8e7d073a0e2a39dc08b011239bc3c38e3c85df1cec177807e8e770bbc0058e7b008e01dc02e83ed83ba37ca177c0cb043e39ec1f6832101a2034c69482191cd2149c01d85f30a861d1c38b8781230239ac29b86271c7a02248b482ef06fe417c6c945f3848a139c2a843ed87da22cc1d38e6f07560dfc29b80471cf6087c4ba82190be639b46f989a71c790fb673d80cb1cd6149419b89b51a5208648778043072e46041f68e3c8e27034439d40a781121d3438987dd2286029c16c85888bc32b1401185e0901b02c40c590a5030d1f3e226908f02311f3606083c28f8706d403a80730c011e9625c8b968e4b0f844ad46598e6a2fca061c0c30441186e432805081fb07ec285857701f9136633385de882f136434386ef0d6d0f8e4c4861b14aa1c941f183db07a624bc5258a4d0aa602f4315846b03621b9c406865900ca1fec18b8c0f0f86031c20b8a528e4b19145a7461b843e24bc1ea83dd149a292c2da862b131206c4322848d14b22d3c2ed8a4e84731bc411c43fb8c3607941fd46fb9a0a10e457c8171018d1ba644482c3058903de19480f68cdb30945c74523830a287406344a18d62231a19ec5c7066e235a184cfdd06110a4e19e829284bf06640db817d00b6067c0cc81b70a46039c12f448b829a40d221fc5b7173d031e21f821f0366031c5d94299823a0a6422c443f93fe06cc1e980c713ed08e633685d30c6218cc38a41b393f210fc4ff83e3123e0f4c4fb84a113ea06cc11c84af096227f41b3902c847302f411c83c2887f087c2da8bb284730d9c4fe85c122aa0dac1a9897b036202f42da89ff0dd2217423184f30f7a1ec483b89f1047201d403980d313b108e61b389fd0b6a27fc37485c10b7a16e41b5834b22aa0d4c4bd81b10da62174182830713f211f423184f30f7a1ec483b89f1047200b4039906d05a106ce4f989e507c210fa063c3c10366031c4ff83e31fda247a0d9c4a113ea0e9c7f6891f07c62e344ff40c7843e247c1f084a112f627cc1a3821f176616d448f81b313e627d4226806907820d4c1b389fd018e27ec2378a0113f21b9c15484b1100a28dc3e087bd12ca1c9c3d891c120ee27bc03c89f0818f087c5d989f50df627ac17385b507820d9c4fe83c70156247c034844d0366047c37a87cd14020aa483887230e4a12347b987a50e121fb450191110afe255c24580c68f9b087c37a842f13fa27cc4fa8fb513f22e6c2cb83a90696))) (q (q (ReplayFast.packedGroup 6 0x3c747168d5d0076028c38887170f0a1d1c18a81eb076e29ac7a340f1814e01cc0698e2901ba000c1a280d1056605fc56684e7130a0d1410c8989148e38b42318a4e814f037400183450432032c12282b101e22b7c76d8f4503fa14b46ae905d22aa00ec3a180a71cad03c629b885481bb01d403980d101a6000c10c834501ba07b409780f102b608ac2fc82b303e61b4c5e385770ffe098c4a981cf15be06cc0ee902e8457086406980d1043e062415582c30be626e452b41f381ba04bc03a807301a2034c0018219068a07b4078815b0516007c17585f90566073c11588b704e211f407481f318310a2e1828a76845701d403980d101a6000c10c80dd025e03c40c481f781ce22f20c4c01f113e15b40ac88252319056e00f82eb05620abc0bf89df0cd619b48cc889f02b20b3a097c34501a22fa41e3817f025d03c606e81ed00060d1417580d301a2087c078812f056205fc33685f30d5103c606e81ed00060d1400f8075043e03c40ad82b1055e0624354415b83da0d1400f80d301a201cc03a81f710ce0b4c075805102b60ffa0fbc21f000603744c38075003e0d14078821901a6034403983210dc20a2c88f82ab04fa206a0f6c0030a26086403a807305d6087c06e8345003e1414447812f17d22ebc0f681f70922213c08c850d20ea034c0688321130e1b8414541ed803e0564115412f868a034c068807300ea087c56f833d130d0376001834505d6086410f80dd025e273c2f390450d2104be06e8539068a007c10c80d100e601d40f691550d222b7c2fc8bef0c6a123c0978f7e83db14e403a8f7f000603741a2869115be2fbc31a8443162a0ac40cc81ed1061037614383450432032c19080dd22aa0b340ee8e2f1c42345c1988e2481bb000c1a282eb0432034c068807300ea087c1b089cf17d23dac00f8607074a00b406e852286c30a1c1a28539003e034c068807300ea087c1908771059a0a2c200833d874a1602166c003043241d488f82ab055e202a145c0cb03ba38bc7108deb1a2e38942e38790850f14e4001834505d6086406980d100ea087c0df87d317d2273c02b82870a4609a40bc4287843e06fc1a2801f00ea03c6348875b15bd015e493862704ca1ba2029c83f20ea2b540994003824a01d4001805300ae0d1474d87d309da3a7202bc0f1024a0c8402b89251cc23a4c74281bd84923bba050c03b22d1015e0ee8053050e04946fc4053850e049400180571c06149c5dc8d0f01e2034c068807300ea032c190801f051606f46fd838701160ee416683471bee113433f80a10ef21dec3c28f810f321eec1b083e500a601542e58bca859b000c0928287043e0d1429b8dff23a20eac2768e00851737bc7018d0f043e032c6f28089022a14dc0df828b17d237ec1c383b90716298411287fc822b37940448e030a4e04541cb8df680af0a1c09282bd01e2049402b81dd1cc1015e0018287024a034c068807300ea087c1908057037a0b341a2853723a20eac1fd81dd09da3ad216bd1a311f50b366b182cd0cfe22d2166c7790f0a040c13ac1dd1d4d06f62b981bd013245547f98a27005a43d41d480eb23bd06fe2b8873a80af049402b81dd1c89015e14388df01120a1c09280cb06420adc02b88b5072e00f486484f71055015e03a800301e20a1c00f85370516034c10f82d7059a29bc52d81c907a628f45ba8a6c80070a1c092848700060d140788287024a034c068807300ea0c8402b81ad9cc207746f74057857a0e7406581bf05e206b404480571c06171c290853f071600ec059822914f1015e04482f100ae00ec3bb86f7044e29e20dfce9f03ba37e20d6c0cb035a380c6f28dff0b8e06f44518dfb013200b406e80eb1ad237f4127840904e906b606581dd1c8a3ad40de81ad048a146457041ad8eee4174041873f005a1e1407587cb1d5d000e143812500060af2059c5630f3e3f2a001c12501e20a1c06980d100e601d419080030166020c03a807301e206f40d68159043246320d6c21903e902ce50a821f019606fc74a8e93089e02cc05187190fc61d7c745821922a902ce0de8a150072365c06e8b8b150d000e50a80cb000606fc74a8e5d1c7e3a4c3a587d91efa451473f4003843e032c00180830116021c04280891c8a37945e984f51c7e391c292854105fe02cc2e3833d0ef61e6c2ad855f0aba007c37e81ad076e22a4016855900a24384373811b091e2b8c7cd444f9d2a171c74941bf96c2432208ad0c9116903c609280d301a201cc03a821f022a06fc0788d6306fe113c45040f1822a0a1c092807300ea0c8407880d101a6032c26841bf837e026457944d1837e0af4074802d01060264243803b01461c4438c87850fc613447018e9f02063a9a268c1dd0ebe37ea078c1bf050e049406980d100e601d419080e9005a020c0788345057a22d401e80cb0d9d03c608a8075037e01cc06880d3024a03a40168095013215cc143821f068e14dc49391d103da03c4427856d10be46c43e789d4822b0a1c092807300ea0c8408a84d10e620d1415e873101a603440df80e9005a020c29b80cb0076229c7018df91bfe14fc051838b0e2209143c2812707fa37f4218831b07723b0c6fd48a78a6e07747228e9f114e3b0c7534731916a034406980cb01d206fc01682bd010600f4367d0c70cfd13460928287057a045409282870736) (ReplayFast.packedGroup 6 0xc4c1048a928663087c0018330858b087c00182c506630cf42398330867b26cc477845b050d0cc675a83311d350b1610f8003051605744d982b108ee278457b83330936148c14384af0c5612fa145c21f00060a2c4d980ff079d0a2e00180d1043e0a2c1628da31b320cc61968332858b09140dc84e6851709140f6833105d6087c00181430432034458786a105162f3c1ae82c4866309140dc8003043e27b4068871d0516114c166c0d104320b1637982450372087c86e82af0aaa13ec3338550851711dc4f0849b1bad0a1e1ef83cc84bf031c45f84cb1541090629b88e283fb321419b8c7e839336a419b8dae8313000c1a5415b840e36fc0e481fd0312056a0fec1fd191108ae7d48f910141081e6f081fd1912011c0ee8d7900ba062403e41fd83ce37820f4d08d1f9507266f081c903ce32220e4c21f031201fa0dec0cd1031056e0e48de103d20dfc33f87830e3207f40658d0b0142360c1038de3037a372c04c91cf02b5081e2e38a7a83fb072440041e98392342c1cb8a7283930cdc6f041bd86a607240de8d788393372c0c480c51b860ee453a41bd83ba37820c4cde1037a36fc0238003031106f60018de105fa06f46f1800b03ca369a0decde103ca369c00183211bc2265c6d981c90022342c1d081bd03ba3bbc04f8d79048a310a0e4c0031bc2062603b805d02b707746bc4159801601fa0a3c3a114e504962da836281e3007c28840eb9b4600e469a40e987c2301206ec185018d00ce7c08785009e0ee4019831c8187123c36f40ad8b2a257c38a409b8d961b4436b880c812f068482086cd0185003601e800c8107349c69d87c51ab101d609383fc80e725a41ee83cb126d015e1c88fc701164522029c1e51169009666182511951000e001801f01a603440398075004a014c15588bd01ce03c2029c0d316390096056808300060bac10c8125043e1f0c063805700a6025c28689d30ede1a0c83a86b7075200945f4809a804b009444d409780a6015c001801f01a603440398075012e159406e82ab16ba09c206ec00305d60344069807300a601d402b80dd0be61f0c063812500ca072204bc05300ae087c00187c3018e02b4175812501a60344039807500ca168404b80dd0be6072206ec01f01d2090409781592101026e10f80d301a201940e48f430be62f443bf409780a6015c10f8003015a020c00f80d301a201cc03a82ab04e203a45ae802d02b2014404d906510720ea4214840b1e85014e00180ad05d614d404b82b110aa231c0568003012e0bac29a885511360ac410f80730432014c00f86b1028e2b7c20085230b22055204bc21f00e6000c10c82eb015a014c041801f01a6034403a885d0d4a1ac404b802d01d620a406e814717d610020a3c0ad0a6a007c068877081bb178c30788c90565025e10f8003015a217435885350106037404b83af0b3e051c20040dd843e000c05680d100ae14d410c82eb0106026c208836b068e199c3114057815a000c10c80d301a2087c06e85350c4e17a402b40dd81a6000c056821921de1b6c0119155043e1f0c0638083003e0bac068807300ea037413f88d903121f342aa815b1f7a221c058415b815a086483e91550106034c87786db085220242b9801f075e13842cc8a1a81bb034c10c90ef0db6046c2b9907d22aa07a4068821f04e20b1483f87ff0be6262451d85a114a61b4c0d483af04660534526875d040d02b60ad8003003e049406980d100e601d403280ad0562199c157846f0a321f0c06381c90be603a406e823a8393087c4f48a54815b056c00180d301a201d423a81f70006020c0e48073043202b40e782b30f86031c1bf8245064207ce7778a0c8393000c05682b3043201cc0e7815b00ca07cc0e4847483e7087c36e41c982b6020c001801f05d6034c0688ad905c20724012853b078e109c1bb9220839313940738ab0815b056c041800305d6086406980d100e60aac0f980ad03920b82056c065043e292c5438a89132202b454041f380060aac0ad808305d6086406980d100e60ec40e4d15508ea1b94714899a82b7020c1a340f191aa22f206ec1591071029e1d882e114be072451f408380060864068807300ea0d14041837f01ba056c0d98c1122aa03c415980a702fe21ea078c0f106fe007c06980d114ee0f1c2dc88c50da6009402882d104be087c0638c0b07b61f220d9c21f037e2fa4200415b81060dfc068821f02b614dc5c1887a82b7000c1a282ab03da01cc04180dd01e20dfc00f821901a6034403a8c11036621ec36b896102b507b606980d109cd06ce1a2808301ba0dfc3e184df0a45056e10f8bdf1efd03c61bf82eb0432034c068821f1c5241d488f83c722f2128c60840dd80061a040018345114a020c1bf8003068a0bac06980d1043e0acc053817f078e04bc2f984e2814f01d4041837f1ed5020e00183450432034c068807300ea0c8406e8083048a0aac15881cf15be3b6c78e8e2d1aba029c0f5905d1e8e0a1c7a240a781961cfc3a387850e2e397c050842f0312395a041c00305d6034406980a7010604bc2f983c701e22932097c3550cd903c610f867c814f034404183c701ba000c17580d3043e139c219866d130a1aa2051c3d31499020e06e8003068a007c175821901a603440398075043e032c19086d71c52029c07882af0bf2232408c80831db6)) (q (ReplayFast.packedGroup 6 0x1f1c3bf89e686fb000c4da82df017a44c402385051fda303c01683ff0dae230216eccf903ba341a10accf51e22077416e40c980a2000c10f899480a30bac03f83450016014487a8f7304410146174837d0aba032410a805081930ba41be81a517e20324028c0510abe0abc7ba455f932e01fc174855f0565157603f834505d6002c2ae455f88de20e21bec07f068a002c5f882eb00e60df41d885750abb174c220455b84260c022aac55503da0efa2aac2b108f201141a280030012002c0cd80e3201a0ed43b983c300e5043e087905900060b7a2a0c2671ed107362a381cc8a7745bc06485188497092c126815a8a2306a457e45098e5223da233c46715dd13fe1248fcc89ef36bc49481c91b52011c25e81dd202a35aa0e4c1c91b6236bc67e82890efa1f743a58d7d0ef61bf43c187490b8e0cdc1ca892318fa13dc02e852b20ba16142c381e5048a082c27c86951b2a074c88f85590a02143413e86450c3e154227bcd6b03ba36ba27ac065170d12f625e8003125112f610f81c91b6236bc2e38a7b065a36aa20ec80107be24ea0e4c92318fa107402381c906fe456a20ecda9083a07264918c7d0392000c6d781e503ba36546b584bd09bf017426ec04700ed07264918c7d19fa00ec6d7852703ba35ac02e807d0026011c8e78da9039235f417f87830e323b1405044d19ef6088225fc3b9045512f625e8da90642002c1668d7d019619fc3c18719014233f225ecda9083b0e5c67e42a7854e26fa1aec35d1e790e16849834a81070e9404142279056089c37b42898a4a10720a3c1bb0a1e16dc31d88fe822b032c45a82bd028e0cdc14482cd03ba0452144c337007a032c24382890f360edc0a04147916a0af41cb800305be26d42c180d101a6032c25f82cd028e0ed41d884bd008a0e1225ec8b506e6278c76084bd14c6474c1ad44bf9abe22d41cb8e4501122a648644147916a0af400184871532051a25ec37304b6237a1b9c3731ad1128e02e89a500064082249c2af039d123e5f1890480130ba4004448b9a36384223dc1ff0e9d116e22a8a0487e72e4c5fb4399836e05f21bcc00300ed0dc6190807e86af0eac0c28c69018d0d0e1748fc501250b9e1748fc5050d07f6631834303f901c606680310e1e1c6437c807083e31a6429485630b121f647be87590bb207c20d3c3a513b5050e173914b0e35024e14581a70372087c06a80931616113c1ab4093828616440dc80d5017241b404981a7003e08641b8835710ee38a413e838b0aa22a1219ec21f0665050e10f81a70285024e0d3801f03720ca4049833d01a20b7c4da833b00fa13fc0cc8c3106f10cf610f917903720354613844f169a0e042368a728127069c1758219043e0dc404984ff1f42034405c846d067a113c0d58e290731069e1758003034e03041b880931f420d2a0d3c0030372086406083f3055e116c0d343f386e2000c0dc82eb04320fcc22dc3ab06950fce159800320da035410f840906960fcc354440980060d3a1f9c01f043e23c429b84ab0c462b0a1b8c37905560eac0c4828b043206e41b843998bae2c2a1c2c0e306750de615582190372069c1458371a0da21dc1abc21f04120cf20d3c0030b3641b443b86fa8273007c07283290ad213fa083cb491509024e0bc90da800b0e741c2837f073235840028d590107124c7bf8013002a192a002c0931a0e0e141bf81a71ace14e47b58015008e31dc0028d5d0812078c69a81db1a32020c122824f06ae349a041cc77007e041c09b40059ed6011c63b853907ce00fc29681e31a6a199c69d85df1a4e020c00282b51416348a09bc52d0389041e06d873f0e8e1e7438f8107027204dc6ae8d350cce177c69d8d27000a467c8978d22834f024c683803f07323584296837f04c20fcc20a847b0f6e1d1c3a2871f0fca3e748da8d8881270e646b0838506fe012482d905f092635640498d271a760014691858b13b50016296800481270e141bf8a2706fe15fc1c283991ac2140c284899d04c60304072809318461424282817b06e213744ac8b932352069c81c8d5c86e344541b887a48183100410f80728127024c060837887e746ac1f94385873a0e1217ac2f522f5114e25e848a8057130c015444f80be25fa221c003185d10be001868c8853007c3768900859714041654427848a2ef2117c1b7045d102e0dd8826879f14ac46b43cd8a7222421c8c01f0c710e2e29a8b1686eb0f741ed8945043e2af21b5cabb02ba0f544dd402b8362118c01541f98db607e21b0c37b112e0dd21aec3db0af50cf664782e91f8a0cca198c3311d3e0cbc65f4331865a0d0c65a4313a2aa082c68242cd84321d342b98003136d05be0b7872f1a6605ac6d042c58a6e06fc0c6428b80060a1e10f8333043e08261ef8b0c828343740a082090bf2000c23c42098006087c57b81f713660ccc41182a1153107de001821f13660c3c0fb820915ee0aa432c420983ee050431a86f30ce507de0018047028207dc095807c83ef000c18785032272011c0a0821f0412190431a91b70e6a111414380d301a207dc10c89b715d90a1e0ae81270c5e205a104c003008e050410f8bc10892112c158844d226a0b340ae41418006087c4d98141052a0aa486e8af682830b1407a821f00060a2c0ae89b300ca0cc41588af708ee27840a0833309361ca41438f1d0ff6) (ReplayFast.packedGroup 6 0x2c21e8c5970d090c0602e8301223e074c1c590d2814333ec021853305fa366c1d786b101421d1c0e282450d09028629987170f021e54050918107a23ea20fcc4231af607e467d4423859a2fc48e741f9807601740ad8da30a4e141c6d0800d0e221de405081f9019613746cb400d9b4202247c085151b2e108c0068d948a2b0e9c6cd91891b31141e5bf8d97066e13a641b8eee88c311840ad44a9872e33ea230c5f7106e09cc230449da30a0ee4283878888c317dc2268da30ce244fa21fc08102b510462308a3484b309645ce420984120cf2201c11f163d0f162e785a487131a9c35680b086d716dc3768bf709d21fd21b0d17d11a50d3624e85e0863b17ac2d143038b5a175a161c4030ebd08762dd85bf03fe087432a88690a6a10fa149c4210de621aa089c4a90226434c3044281a0b601242f4854104ce136c895427f80b2016c61842658f4e179c58a41fd82321a4a074c0e906d507e62978302827309941618acc81db09942f482e9043203b415790930d2a0ba410c80ed04fa0abc09c85350bbd03b613285e910a203b415989c503f104e6132813904320ba42f482af050209fc85281f9055e0ba40fe8c29052507f610f865b03fa000c39a849b00a2375a0fec65b03fa304c1a48cf50ac60e5402187b8841b1c4c5c342018266074a0fac20d03e9060e10086a50d56060c05886b1030a14d40da885502f20bb2100c6a5030619d411086a50d56060c05886750b8211020c1c201063a1ac40c18f550dae10441e28858863b060c3588f55030a08042f186d7003e21fc0078f8521d60c747f98b56863b1ac40c18f5504021b5c1e2844083071ac47aa818506c21b5c0da8183063a16447f68443238a216c1d7431d8d6206d40c28ff506c244b47af834d04021b5c00f86a501fa0e24222831d0b36338a1c4d05b08221ac423a838912390d862f1801f0d6228c43638fd50c7a42640c2434d81fa007c1a685350b222f8c08c434d8d62143c22680fd068e1cd2100c5e3003e14d42c68be3003e16342cb85350d4a1ac407e8475069a007c51890cf040206543b8434d843e0d848fc8fdd040903f630a80fd0d4a007c1a6858d0b5a19d21a6c0fd0d4a0d3442b91fe8a1f2d340c2434d81fa007c358860f0c2a185c23f85ab044206d45c1893322522cc41a6815700922faa273c01f0a1d124e7b58015230511fe0ff821d0a390d36009847e81fb03f48758617212e1a241a68f850f662d54439434d8daa03f68ff8525003e03f428a81b70c2e199c32f86eb01621a9c0c28f5522de139c249869281fb199c32f801f0c1e185430b86eb0a3a02c435381851eaa1ecc07e8217036e128c10c821b166201241a6841c8a4b1a44333865f0dd63e8c3078b148a2b1b4c2d58b410181107620e83e11001122e03081d4884b08142cb854a884302fc23c43e5912a2bec7b88be107650e7e44483d90e490e6641e840680ab0ddc02a433d867a04ea1bec5e50ce90cce378865f0bd6199c29a801f0c1e143c47d429f84fa239a097c12f0aa1062e2758b9f03162d92119c6b1031623320a0c6b10b41041e29b8308801b05c41cf800c815302a4154829e81532b744e340a7843e029c0018995015208640538003020e25d40238003136a41d454d8332820f029c001829507ee289423c84731932288c08340a9814e0a548ff82190006007c10f89d31616168483a8141058a014c0548a2509da0fec11991a30e69029e14a8c8f014e06d419dc21920da21da199c50b004d07364d58398814f06d406a80b71f8a0a548ff821f191e113c280850b0a1a2c2c05382090666030418381cd0c4a18dc5a740a7869611b401380a714e50c8e660839d18d90c7629a86850d56203218dc4f70842246202ac05500a50c560bb88e48097000c02542e181621a1c48141f385aa1092081c2b121b9038e0b780c68153014417e810300a20bf408a8003015243744d040a980a20bf408a80a9007a000c4da82df01a2034c06581f3003e237c1708bfb04e60bfc022833b0f06038c38c83fb02e20292170c2cd043e14d427588550316085c2688b6480ab0bf40f9805100aa000c5398103866e0c8c170405580a201fc1908055063a1de43c2831b1c063a7c18a8103076e3a9c5f891ca863b01fc19081f30cfd0c6e03f832103e628bc777405580fe122c11085cf0b8a07cc1908051042a00f429282ff0ef61e6400f844d00ca265c5f881e506fa0edc61e83e5008a033c1b981dd007a149417f877b0dfa1de43c28df90a7e0c7418d855900aa18ac4f18a2b1321122e0f9805121ea2fc40f2837da39607746fc8dfb077229fa170c91b1c4507ce028837f03e60ddc170805286ef0d1445942e1872e085605482bc80a7014c45a41f386fe01440f982151096014e0298514842b07cc1bf8051109622d20f9c05103e60e5424341f3872a070e0ec81e51c6902a60ec81e51a31029e0e18a1480a302a403f834500162fc402882ab056209142aa82eb05d207cc053822121ea257456c8f1105c228641bb81dd0b8605f45418215018e0e5424540a7a03e174c55985a705c2029c4c88a8914be24d451f87650fe507ce03f832117e20dfc0648f73203e174c2d8911f004e07cc06340c9844243d422040a980a2000c5fc40518192014410c8003050e26d405e90ad1536087c2aa801f06fa2a1445d80a90aa2)))) (q (q (q (ReplayFast.packedGroup 6 0x214c4b340f785ce03dc15882df050e02f417581b9150a06741fb8158833b0144173415985620abc0f684fb159a109a07bc287017a086417389b5215a0b7c10f849b0e6a056415580f7110a2a1423b8edb04b6375a0acc735043e126c06582b3048a014472b8d5d011226541bf87771e8a056410f81bf17d105e64e683c681ef0aac00f81b9065203dc0bc84b9121905b6408820b09462344141828504fa0bac17486db033a463206ec0f5095e05b406e424387821f3407285f483ef0a2c2a541278946237a077cb3d0786179c2f4836480eb2444310401d852607dc1a2801d0006011c03b805b00ba41e43488c0a803b090c093807503ee0d14001804705ae006c00e805b00ba01640048119088a1124324903707fe03bc24b8b6f124213dc138841b0a723dac8a8818f0722424216bc04700c1090e0fb8345008e302c0c0c05d00c1049e03a82ab03ee0d14023801f024e0464001899717e2002432487a11472090a093c00305ad01d60fb8345008e0da44ce812700ea0464401800306360e340c0820f21ee01821b4c1f700060efc02381f70006007c1b48539214a061c03b89b105650da602381f7068a000c2a889a305af01dc02e8c0a852707dc001804700ee017446f421d86d22cf20fbc07f043e087489c829300fe011c185821d05be007c0c283a50f9a07da149c4f70cb609cc15887350936014476d421d91d644e40238bab0616432c7b8850500fa006c02d805902f601fc89480ef02ae0f941188fe508e61a441808ed88427014446f42119a760794695416389ee095c5fe412f80921af2030c37900f900665b380930032166442c401982c601847fe81930126007c0ca822116f216445bd812f0dde0844352801904261b5c23f85e70c2626bc6f6811684271bbc7fe819504422de42c882110d4a007c00c886d08ea1332108c01f06e5058e049854a8267087423c412f812601843778ffd03260654226822114ca04bc29a8671017d04be226801f16f2164416b80bf0d4a04bc4368118825f113423f81190bce111a030c093025e01842c88858825f04bc110406190b20884109820b03761bbc2cc813308fa13c41aa886f0036007410882e90d6e40cc0b1806084231bbc110821302660a4c35b41338866003a049c0931ef504be2a285470bae1bbc09988f9065608648bc812f04223e940338bea842302fc41e83591ec6002a097c6ef0a8a151c195813322f20864108854b069602fc183883d18660ba44d68519025d058e26a84db02c50cae35284dc82b30aac1588065052a0cac0ac80030e6a263c52e8a7d0362287c24d8ab886570c84158847906550b4e17082d3091a173c230834f09d21b44269446185c21184169848d0ba2163c00584a906fe14dc120801f06420bbc251888f201a08bc25d811909e91236005853713a62c2c5cf859d15e213a41a782eb091a0efa274c66908e9134e170800b0092134c04081b71661134e170800b095214dc26984e911161bcc05f44e98016012412091f916de086c174832489a70b4c170800b08c212a41bf85370482007c19085ef17b6134c2748405069e0464251822f09eb0c044a844e985d6222a269c00b068a0ac415d42d385c2002c23080490a6e007c169858f0b9e174425f86df0992404c25d9194897f064c0cf8f5f11790b4e00584a9009214dc120801f124e0b4c83c80be895309a4342448d85622102230c2e1169a002a04ec09d018d0a4e2cb8f7b0d6211841498a6488c3165c2cc85911ef6007c35786b106e7212405f432d8cb602040064117822e13d465d807f068e13d465d8047022e40544ea430d86e6216208bceb5019634c41968527059a390c04481171d1e3eb41cb90c8822f0cb41668e4309ea32ec69881170006032c18689c906fe3a9411583b703ed0cb627a8cbb0006087c75a8eb70b8e29ec1968e9a88472824203c08109ed098e072826321e50f46322883b111a17f41ea8b12871f250c4a04373837e3d841e040ef81de2d7a156d10d055904be122812f106d0d0e67483b919c90cde122869a86031e4c3d542e180060d0a144c6c90acd056e5c88fca82833f2c2698650801b368c0ad8c7b001a365c02381dd1ad201740a0807c83f30e1c25f415b83ce368a006ccfb001a368a050c0890a661d8a006c2890efa1f740ad800d1b4a1d2c0508d7b00ba1d7c6cd8099239105060a0815b83ce31ea0a0c04700064054050c1dd1ad100361b9800d01420dfc0fc40a19b46028419088b3066e365a050c00d01420ddc6cb84a909d1028600684611b3d00362ad8da3084635ec02e81410ba200340e982011b321a94196917d07a2091467d837f0a863bbc39f8d971f021452006c55b038e05042e891030376084467d800d0642056c180837f0b1e20d432e867305c20f42006c4231af633ec2ad8141043e368c0338d97066e12a41448a7301421e0c3a4800c8603071c881853502b6123445c42e1848a3bbc6cb415b8a6a06ec0ad857111fa168c3b882e082b7366c804838702b5050602e830119f613ac29a8da3038e06ec203910310e221d42b88d9b0a3a261c0a0838f1b4114760078b64880f1aac5b2430189d601740e5c6f3080d056e53f83b91b31003629980890ec631ec00f85710086071412283a91b420c040ad800d0ef2072a180c53511fa0c04109850787a213ac2ce84dd8d56) (ReplayFast.packedGroup 6 0x25a05fc055068a01dc0898273106e000c4cb80bf0de619e432a82ed020a21f40ca83c703be083a05fc05500ee044c1398003132e02fc4d786f50b9e410440f8096822709cc001899717e218dc05f86f50436173c17690ef0322064c08982d10cea107c31f9075064d044e41b82731f3e044a094c6550471025e137832c80ef000c022807704fe128c4cb8b6f045e025a089c8c307c502b600681e503b235d202ac53500aa062c89980ad019f0024001800a815b015406784d1015a01fc16680d10266085a056c00300310156056821f019e44cc03f800b00a902b600f80cf0a6a165c2c785d10b9e10cc05687150b5a22aa083c5e306f9033e06781290226041a094c0cf0ab614d489981290ae2167410f811300fd04a61d780ee819f01740308013239e156c25181bb0a6a44cc226857f0d620bec342837f0752091406281290b8a087c2e8858f00fe21bc2508619064219dc322853d12f212bc2fb80ce82531ac44e984eb0465033e7778d431dee393c77681f90772033c5da8a968227156c00184a32266002c02e8185025604a4063816f13220aa414e81bb14be2a2408983608253156c8998535075e04a42b888fd0a0d04ae2ad800317e244cc29a837f070615c41bd85a311fa23e2094c4a32266000c005837f048a0c84899812b09ee04a4108412b830a091419080c71dde2c6a094c0dd15a5044e0dd86ab0d4a08041b58018820f1a9402e86ab0402086403f40ef803e14d48be85a311a6464a06bc495087a19d204ec09d125d02a60d2806080db005c03982fd0152212c4578adb01de1b342d985b7191e080447f801102523dac10f85a70b6a16dc1c781c700da1d4c3d1831b11fe0a1c06b8adb089a11d4580910d07ce0fcc1e8842b095e41bc47040ef80e61bd42e940a9843e005c05480ef08ce1c1a077c21f069e02a6023801700e6048c45780a881633a7c3268ea28153007c5f880610c8e016c02e89c1052202a408b4017802e02c48e6812a8163005c039801f016214e4308827702462a4406040b18162007c1a28c8f00e6195441e8fb501de21644b181ca81df195448f4017816203bc1a2846f020e41b40a881771fda2fa418b86d70d9a195429c8f6b0926004c00b8ac50b5613940894177843e138c3f7835d01fe0a8c0064151981a012482f899d22de0b242808c610176075c647410782a228b4083804920b61732083c15113ae245c51680ff020e00320a8c0b101de11bc1a28073115e1bc47e08fb515b6242c5db8f6b09260a4c0098ab3094a1dd41c94107922e0a8c51640ef816219c429c8fdc816302c442590530616004437986550732323a058d0530ce101ce058801f00e6041c467824102a22d348fc80ee82a301cc0588537003e041c467917d0b9e234c095410780e602c42e88537020e197c199831c820f02c403982b10a6e3dfc00a8b4d0ba2173c31b881f0aa2292a039c53700e60c22077c21f106e09cc4a383d5157d01ce0a880b1043e01cc2e885cf0a6e041c1bb8b4d01de090448888b923f217fc41b8abf128e0d0c0668d4881df14dc7bf80150162007c07786890d061a9419b8273149501ce29b8073061105562e786750a9215ba039c0b1043e17442e785371efe00440a8883f0cea17ac2d18687110601ca0a8c5370162007c2e885cf02a215c40aa824082a302c410f8073a3f201ca095cfdb170d03be2e885cf0a6e16348b0886e8163007c3b780b1058a0302058c221037e0f244ae407d8a72136201fc25704aa0722017cfa105a5001e20c899e8003000401f800d0076079468340018002191400380b100fa00bc1908067007e00ec6818d071a02342441684310b8e14fc1f7831e80cf00fc5fa402f8162019c5038f4b005e44e40bf823103ed01f67a5802f02a201f45038f4b00ce06fc29b80b1056200bc001801f025603bc6234151940e3d2c03381bf056200bc4198bab000604ae0e089ac8163281c0148f4a800f281c7a5800700530d14004c0f700fd001e7a5802f000e2fbc0958060800f281c158800904ca277c00386f30161001e00480671e96001c0018fed03ed001e7a58a07001205dc365887d005218c41fc82af0562099475680670c8a288419081510b4228b4503802f1efe147c24184810e4214fc2e385590fa21e1400383b710b10546182888f043a0db40c789ad02a225b40808605040d0d667f6828a82ef3d2c50382b1001209941ac863502ee1bac43e83f900520d948578003132d0d9637587050d65099642b865f10621a1c1328c028013019c5038f4b005e1b5c366817f0a7244e42f3800308fe007c1d1800917e20ba4323889285bb14e42f484e680cf3d2c50382af0562019c803803f00760b72037c21f1ec614dc1588f7f0a6e007c37887ad0b1e1a144474067843e007c37885010a1a16cc319806704ee3d8c7ee85970d3d019e033806e863716dc2d985b5121e2f72173c01300361ecc30042939ed620c40098bdd23750a1e4a6888c840b13f48fc8204850b0a8c23480b5018e0a1414383e103620a4c157893d0aae104449c42938642410420e428788d20c8410f80f7022e082410c83171536045451191330c6e11da142c2a3050a087c1f083df14ce04745d28282850b0a8c1f08931023a2e9449c42839272087c54e42258cb610fa0f6c479022d067607c811d0c5a08945a8851082b3)) (q (ReplayFast.packedGroup 6 0x174a091d15b0015046e0ac82248207140c2898571167903e619080f900fe11b207cc21f08da0c8407b81f708da3fb436680d305d903968ca82ac816b195c8148804815f45043d7400b80f2002a049cb97047901e6001834b043e024c0018151016a145c58580af075601e4001906d170e11d44618393191e44440da848a819344441c940b582a24372049c00303723f1404940af83660622046c003182d01e610f8537037e0eac83684aa80d307940f18c7680570394879400f80d200ac54e816501922a8c4cc811f001e01e452a82a308b20cb439182af0ec208645338b73148901e6007810300d1003e007812280d3003c543802b153a133c4cc80fb03520324551811f1552287c22d8b63178a1efc14a82a114aa1cac533807914de052c479817515563dec49d402b9332032455180c700562aa464c8a5500d22aac21b80fd082e47fc55282af14ce2a7422b811f08b21c041dd4069818e00ac5548c9914aa2664151811b1332031c0158aa91932295454e80ff0192482c551402b818e0324551862b1332047c0d886e700562aac0348a670dde0bdc52a8b77153901a60158aab086e1b9c4cc81b1001e2a1c0648aa3023e1a2c55284b31492062c0e180f50bee088c129827114a900ae373899903620324551845d001e2a1c08f8bcd098e1f043fb82a714aa00ac53382a10386292413d818a805726640078a87179a0324551845d0dce1f043fb82a714aa1ef43d884c70362047c03c82f714de1b34171802b154a0f2c83b814f15260d4c172870880570324551899908ba1b9c0078a87179a1f043fb82a714aa0bdc36482ab0f52255c1f386450ace46e450882a9022d003e4cc80c9154606c422b80690c561b9c0078aab153a00ac2fe85af178a176c3e08a6714aa0a543d4807912ae04cc53783e7154a1b6406381a109ae0a22007ca9d011a01a43738645133206c40648aa3023e007c5e2847514aa1bbc057868b0d0e031c0ce86b70d722d8c1f88a670c26003c43f829504ce0a32057c99900d20324551864508ea023422b8aa50f160fa42588a6f1e662cec4b8408d81922a8c034862b1332115c0d884af09aa281454e8aa50f821ea4099406981922a8c4cc8457023e2aa437981c7018e01a4555808d14de02bc25784d5153a2a940a686bf204e1f043de87a90f6206ea057c689018e26640648aa30d6e185c3078a9d12ca02040b083f907d62a92046c06915562aa40e380c70de60324551899908ae047c0a580af016a295430b808d153a1afc55284d5200902d655481c7018e0324551899908ae06c408f80f9016a1c9c151813e816b2aa40e380c70e5a0ae454e40af9552071c0638999015e29541b78a9c815f2aa40e380c702960b8c0348aab0de60324551899908ae06c408f86c50d1e185c49d8191011a13cc7cb87c10f7a02bc3d487b115261c0c0968aa4811b12bc25b86b70d0e2a92034caa9038e031c0648aa31332115c1bf86e3101e132c3de87bf0ed61cac3f68069029607cc16c867b057e1b640a282c1027a20542ec860b011a3f2a034c0c91546266422b880f0f821c9c379811f14de02d452a82b100f2436c533893b053a01a488540b581922a8c4cc8457054602d20e3cc9914aa26640e48aab0546071a0e4c1c91932295437980c9154610dc26d80fd23fe1a2c37f82af154a29bc3b68a668393326452a86f301922a8c4cc845703624344841829514ce072455584db01fa1bfc7bb8a6f0bda2f548f1876701ea14220e4c295038f03245518999023e2e9454e412d83762a72064c0c91331046e2618a9c819303240e38aa90362046c09680f723fe2aac24d82a908222a72096c12d14ce071c554811b08862a740e485af23fe2aaa096c11b000604b454e84430336073452a80ff038e2aa415481c91f5e003407290f3069507260738c28838f046c0e381c914f6326407b8a5523fe0a1455541c9883a071e3798a9d08de18d408d866b01fa2aac01587c10e4e32648628a550532299a08dca9d018e046c55584cb035200ac23180fb0f821efc39387a30e5623cc53781c714aa3004142829912e62aa453d8a6707ce11bc7cc41c7818e03ec03c8a67053a144208dc11b14aa071c0e486eb0c2e0ac4362866f08de10720e4caa902362954063846b153a03ec39b87c10e4e072453382ab1ef60eb449d41c9854214420e3c64114ce18d4063819d95520a8408e8a1f16c62a7208dc0c7048a046c32086350536067208dc2a3018e2a74231824501f20cb408d82af14ce04742888b630e46108c3608761049209e208dc0c7153a131423180f91552180c39b8a490f82046c3d1842d07ce112a0cec0f90352190431a8a671552287c4e1811d166e067452485f7156a29ba0e1d0d50ed2116a0e0c3dd1255027604e8a4a80bb0d1c02a834a805b265c5f8804700ba00b20ddc4530d8604ca0d2c24f1955063e2ee83e283171154884902908b505fe12681f082ef16a45fb416f878a2fda0a8c2e101ed04ce2288402825714b47e5411387b20dd204bc51b012d024604881f4820b09a404087df0306199c23a82b30dde3e8c896910c81af143416540cf96de0c92019c32f006502fe0e18486812f141448340778ba2173c24883ff01ae21f202ac0550052033a02ac05500fe437423c805580aa000c4cb807704e6044c05f86c90da620f40d0881f135e) (ReplayFast.packedGroup 6 0x341402480f5089a041413186bb1dca399c34b8251015e2dbc8ca8111107e3b54070840d089628cc30689dd168e1fac3f8811f05ea1d240a4905d02e502be01a800b1dc6059469d80af026d025e0088b8d0181024e008816e80832d840204073802223a202ec011115d008e00883f280271bc4339401180e6017400985350b9e008c00880ef061101ce02e8013004600442e885cf0a6a007c005858d119e1a9443684750611004e00980730046004402e82ef0611017602e80228027008c008834f00260d2a039c0230a6e0172016c7b30a75008e37a8023043e04ea011c5b5078e065400582ec8023017400f858f0022002c41a86f10b2e09041a282f90756008c0c2802d07fa0bb40c884a70191008e00f858f0b2a00442d6800b0de204a42e78433081e0c1c1d584bf025e0a3c078401180220d141d5800b0046014626684ed07f5008e10f84de802317442e780110b1e165401183ab003e014415d40238016165c00883ab019100462e783ab0b2e09042e880970e2a038c83183070b1e16540058b87004600440ab8bdb1eaa06dc30d40238ff207ec45b80231eae057a008d063003e002c00880930a9e102c7668bd080a306147af86df0992404a00cc01900a213f421283a7201d006602880190619014629b8b9f03460f0422040118022002c1364011802218bc039801f0092014429b800b0162004c1d38243135a163c09487b3018502c6008853720be01cc02888cb074e004400586710c5e3e84028859714ae02044d18bdb022e12d43274073802201e444a4011805a002c0398107002209bc0288a8c80e704cc01680110b2e004c595402d801600441378051025a087c074824102260d148fc80b1005a0704039402d8a6e007c1a2821f001619c452b858f054a00b45b540b1801619c452b811701621d5c1dc894907ba13b403983ab1041044e096800b002209bc0288b87043e09048fc8013001604a41d5839300c2044c06690b7027e0f54567413f9696083a089c94f0986252a074c12d001600441378051043e03a408983a723f1044e005801104de01440898072825b068c005801104de014429b851713a604cc096818d02b904b6099800b002209bc096413380160044137805100f2232a04dc07904410046099809b002201e45b341338136004403c8051001609ac4d64011803e14dc00585cf002209ac3424011801609ac2c680108137026c005826b0b9e1744219919b020f002c2cb88b3020e2e1a04dc00b04d6026c096c0510681026e0288537001610ec135812d01362d6419584790b560572096c537061e3034836800b041901460058133025a09140288b5903060202099c16304aa096c006412d803e091400585cf0ba20144219812d119e466a096c5d10b9e09141e6405180163d42004c051068e0022054c047015104964f08477022d048e44c8dde820f414c00941038222465432184748033165c03c800b003103c6820821b17b1038e29b861d020e2d9206fc0df0459030e061847481b70e94540409d84fa0ba417585f080ef1bd40964069808e060200ac96f1ee1004e5a68377002a01dc89e87d3002601cc005806100d20e1c65b81e519cd01de1bb807300160e4c1cd806080d301e40058083048239cc51486c7106e027200acb4d0016078c00681e706ee01847608531002a3abc20a80db0f6a234200ac3770016018403985371efe01a400a807707363aea034d07300f214dc7bf80150ede3d5c237842080c301a45c44045808a2dbc03040d7979202f411d406f8a2617942f487fe80bf0614071402f8036004c0304011830e0caa005c06f0022035c02f800b0a6e007c017812320be040c02382e90ba2173c0be8843237a06ac2c6813f186a03c40fe4103805e040a091c02f0022017c287800a8207048c02f402f80de004402f800b0756165c017818480df035c0a882208023035c0a8822100be002c00883ab060e165c01785cf018e097c081805500de2b7c2914103875625dc1ab88db02d6079c6ed401182a2017c00580d70a6e08842e7801100aa3f72008c05f00220d3c078c05f00160544186805f001614dc00f85d102aa0304368866108ea040c436401182a2017c00580d70a6e007c0d58b4d1efe004400a81d3039e142c286917922fa0e2c74685d7085204cc34384c1013a25da06bc15100be002c10d81bf0c51017e0788145024a054409d83670752165c0a8807f0ba2035c10d805f0295035e0a8807f0b2a007c2c785b510ea0d9c1d4859704362ba40a5827d078e035c227414b86022be20a2c12523f2054409d412582a21072078c15109fa17440a880f122fa41cc27e8b43028a049403f8473066a3022092c15109fa2d0c83980f1231e45f40a2801f024a052c7ea8fab00fe2ada0a5c15100fe0cd41c08a72824b054427e8b4320e603c41cf85b500fe03bc8db8125040a0d3424c82c6828b16d422783c681e3054427e8b430b6a007c2c6859301e2113447d873481e3054427e8b430b6a0514581814b029a03c42398692829b220c062414b8b261634376801f0d0e21d443683630d261a2c174821b103905160a884fd168616d437685930b1a007c00881450d0e19d4436886f0b5a11c403f8692828b004c7398204827f2fdc2c9858d060504f6040882f001904ce2a885d10b9e0d548d6405f839e017c0bc412d96aa))) (q (q (ReplayFast.packedGroup 6 0x149c00e805503ce171c1ce88d11a0a0d3c663853f0586332404985631946082c8b382b50142071439f87430e821d643ee86fd0b0e156434a864500fa334c21a85fd01b6333203ec01d0a7201f48a88cab01be332a050c01d0142334c082807d034a13da050c245003a098412884f7005632aa049c1e70642331c29f82f1073a171c01d85270f1a2e843ec87db048a1cf437e85d50ab219142fd838519a501e61ce85c703ce00ec29385630e96218405987d9048a3df40f7914303fe0ad41148c2d1955015603c801d00a901e603c801880bf004456d40238046024c8ff821f01422e1c0548617176e19745dd80810712017c063865b18d213dc4d482d505462632054c023003e00440bb809323fe0292050c0931ffa064c10d91ff003e00444578bf7032e16cc2d288691e820282049c023003e004404986670629024e37680111ee6087c049891307aa264a049c6ed00223dcc10f8a690022008c5fb8c370dda3dcc049821b052a17dc10f85c5015224bc141892d01fe119449b84af0182136c40386e709e602d451b87bd03c21d42054c01117ee30dc25786ed1ee6024c0d780c115be136c32d9055075902965a7832c814326bc196401580620054047c003191d021e66080858b8e32fa018c0150006303483681cd010e1a0400580031826087c00780030b8e17240188085052a10e406381a910ca05c45d18510810b000c042893e810f0aac10f800f0006013c042c1b91f89002600580090b8e01560f38cd0802b000c83680150372086443b4015810e02140018c0d043e007c5478a910412021c042800306960d3c86e8003181a41b40e68055002a3dec1af4087800641b40dc8219055621da042c5010006113c1f64071a222138457c4055908a09ca027c3d314c1010e00182b30cce0d3c07b40159f5e318423a4003800603dc00a80f906b2005400185830086468c32a855b08e6288c14585b90b7a186414b8114802b010c00182df01a602a400a8199008e2eac89c830f215e19c428283b3093e361200ac199008e44e43388d85092e0052021c28b04322a6c0278a231316000c021404f8516000c09289e108ee086454d8a24808707b40018734807f007c0108847185d00de01a803707422a1a01bc3a1007a0bf462e83cf0ac2158c6648ca3013201da01ac1e7000900ce00281e7074200f417e8c5d07620f3c2b1878719450016002801d1d9234ec1cb80371dde002474288df094600fa004c005003a0022018c005003a3b2469d8397006200dc7774031800a00747648d3b072e00c401980c709ee04045404031800a00747648d3b072e00c401a8eef048a416201bc035000900ce002801d1d9234ec1cb8033006e002c742803f1dde001400e8054806f001401883711dc6001400e8ec91a760e5c01980371dca010c299803105fe3bbc3bc877d007e26147be87dd1d0a05047258797209e0ba409c4033800a00747648d3b072e00c401a8033076a3bbc1228318806b007407c40338016049c002c0051dc6001e00588d0800b34140198005199e00c4468800709ee34ec06680dd1dbe00d4725847b044100d6105809d130a069c59640078afe001a019cccf1d9200cc72580a11a7500ce682800500623e0a002cccf006a17140088ee30a5a00147648c5d072a1fa43bc87830efa23d43c287190e921f7408483cf0b0e13e469d8ecf019a01c40528881227500160088ee3000a013c019856106263b42019c0111dc6001402780330b8a333c01a8ba11a0a05b44c2404f8066004477185c5199e00d47258861000e2612019c0111dc600142e28ccf00663b4469d8d050f0e392c7eb908d025500ce0088ee30a5a17146678fc70fb2234468280af1c963b3c0478032806f278c27b401980220062018c031006e087c00290251dc6068c0058f7a806334ec0188e4b006e02c4771852d003a333c0658c1511a234140ed820b1d9e213402780c309ee03243bb905d0e1602140438747026204d439c87170eaa029410180fb1485032604e8984818700dc00e8006806300dc0588ee3003a333c01880cb0112158c53c874f0eee234468282b503fe09146168ecf1cce0bc40278226806f3b240648ee30a5600dc0618ccf000634ec1cb899101ee3a140658127007a13dc01f81c506b61d1c07d8bb081933b240618ccf1a760e5c06582cd1c9614cc4e5805580aa1222061c06511a20d2c07b4037806e383c06181db199d030e00180f711be00de1bf80cb006e3b4406180c9199e00bc69d83b1239e08ac72540c9806e3b440618ec90672406477182cd1c9615ac047878e81870ee47674037806e000c0618cce806f0dfc7648d3b006e3b8c16683a91c963b7c06480a1199d03260058e85094613dc01f8652806f0dfc764857f006e0ed466784a301a2034c07b84f71d0a278c01f8ee506b6298c2098ed4818701941a5403780ca34146678ec918ba00dc7ec87830e3215fc69d83b11fae1e1c72540b18016007446840af84fa2042003c007199e00d47718c5d1d920e547ec87830e3202bc04081650f5e34ea057c2451ddd001e0248ccf006a34144688ecf000e02bc1858f7f069e14044c1844f186205ec0ea80e5010102be77183a51a7606f47684007803a23440058ee3109a012446d80af1db60d3c83d86bb000e3b92057c01d11b6333c767804f006a23440058ee3052a) (ReplayFast.packedGroup 6 0xe615585f90079007e00080210dea00c42d9821b004600ac00c81d1003e003c021806b00f217f401c834500f5007e10d86f5006216cc0e8800100460174015801900221014014807f182600e434c806a8003025c010802b060a1bd401884e70b6216cc10d81b700460c1c00881650032171416e85e700de2f1c02386210fbe00b41738b31055e007c00083a503a21a4427d86a3142600ec2968056808f008404b802b0dea00c410d830509ce01bc5e385e705ba16cc183816506fe09141558c9904d2074456f8c3b18522c3c0c2804d074a018c1a286a300ce00ec03e82f30116036459c403d871a0f8a015c0210696410404b8011076a135c01782eb005500ee04b837f002217140338f2d10c23942010c019004100e660f8c20806f234414f8d04802f00442e2843918260d242968017183900ce008920100d50096301824b013d005e1ce81e91fad00162428004801f2b7c8f68690800f001c00b8097001e3a5401b8e92802f003c1bf8e9500a634b41d880170f0e38fa00bc03b1d26171c6af812b02b621843ec8f7d22860b5473f40078006005c0038645022e0b5c02d8059004a046481b84ee804b017401e4007822e001c001800f006600e402a8ea71d322284697852d067e14fc01285590fae1f543a487dd0a863f2c2c382451c821a54105801d20ea07ac286912b1d5500e601c805d23ca045c01ec047005e002c08c4039809601a420083a500a100ce296801d00d20af46a9803b07ae13fc0f5825b035a00cc097800c80673b041618ea2804b09d46fd4017868a00ca003c003001e01a405f4003800e005c65e8085007a32cc0018cc1004a00340248c6d197e14842e3869d0fc61d2401c8cc30d7a13fc6544039807a32cc0018cc1002e32f404285c70d3a1f8c3a481ea804b001c00b80f518da06144324017810a00f465980031982009429c8c6d197e14842e3806d001a00e4003816b02b6015c6508cb7013215f41d2837b002e031c50b807480db001c01e8cb3004a14e40248311196e0a046548c6d000633041248d52804b020c01e8cb3009201b4122899d004901b6636803b007a32cc0018cc1198614a40428d53038a021c65b8743074a1f7403680171502161c2fe8b26810731b40068cc3010a00f46598003198209646a98cb7074a020c65c84151501021601e8cb300060c8a01ec03d001e330201ec2fd010a15fc4848c6d196600f42958007011a161c2c28fc90d2a13e46618cbf077a048477786451159023665987e10f020ef433f408989ee043c003407f84263412018c0110ba500ae008854c804b091c012400f80560044104800f0022026a007c011001e43d4018402b8022012a00dc64907ea006c015407d9bae07746b8407b9c6207747a3401980222e32001c003003101e60018a6880d7000c11f402d800600b2027c0030279012e0018b66803f007c24740438006260201fc003019d00c60018b228057007c25640278006265a010c0030275005600184408017007c323400980060882002c92f000700fc002802b0006002483680150016023431088130652039c4ce8475031d002e004800500060c5c0da842f0056002c0108027076215e4021402180120084015840908de0abc0158005002a000c61780bb20da06d4005829510ee1f9c8658813095e03d4131825d02a500860018005185e02ec18b802b043e03f4333866500860c140108aa6801300140da80031f8a29da002c031000a002400a802b0a72000c10f81b904320bac7e28aa6806300140048043005600543ef4005805600c400240438006010a002c0050012046a002c00320da001401581b904320abc43b4005800600ac10f8005037208641578fc501aa10e4055800f018e24fc02783d302ce05a408e814314810016001802b0016001403585c71139010e1a8803e806b00d4003400980560054004804b0cce4314021404b8056002c5c98fed043e0054015800b00121ad434186eb0cc601f403f801f000641b460682090182313c04083f9009603cc0854009802a01f403f807900f6000c836802b0016087c0dc821901ee3f1422f850d070a020400783db127e411c00489650aa608940918d8102fe363a03fc02b001603b413e8a0f056501f603c8015000600ac10f81b904320bac7e2807d01da035c157800f208e3d0c1128603014501f6001801500f201ec0dc8fc5043e003c1ed893f12ca020425e80031e9600ac00580cb0692304c21c8a790b8e0adc6c7407b800602441f640798056002c8c8800320da00ac0768ffe80d7087c43c8406807f03dc0154021800600fc08680208057000c5c3807d036a023c01580d51446067c035402b811e01f405381b50006087c044819b033e02f405d80b9016e117c8e383310a02142c14791ff039a2c2c00780c100fe0f6c0138307005601ec03c4089811201f2047c07d036a000c19d808e811306d400180d480ff000c18b833c80fb437400a80a480f3000c02a807919823afc723849d1d4101e606585c71a6a3a7c075881880ab3a9c2e38ea88067000c03f4007806601e4003800518de01546828787018a04ea019c21f000a01e4003803319a200de2e3800e80670b3400c4007800e331400281dd1922171c2bf8c6f006600da03cc079000f001c6684079994634144688005198e31bc04482f10a7e01e202ac3210076)) (q (ReplayFast.packedGroup 4 0xc42d885b30436017c000801100ee45545e3809507660ec4167830516da20242704003812e0044002837f0b8a000c006870d000e09140074007800a000404080068007025c0108003000a1bd401885b30002006400987df06a200cc0388307060a1a4c1d2912b00361a42009c003012e0044002837f0b8a09141348f4b001f304c4308348801b000c10d809700420ba400c8001060e00fc00286f500be003413880370872219400b400d8006086c04b802105d200640008307007e0014003c65b002d001600186f50436017c000809d11ce1ccc15586210235000e04b80210dea00c42d885b30436017c001834b060a25ac003814711ce0b7411a81290009001e647800380421bd4018805d1162000c009834515be1332001c09700221bd401888b1000616c40008019005e009c43190ff000e003423a80730002196c056400d80420be4886898a800f0d1c0104003801e001c17e809700421bd40188003116216c4000801906420dfc008802f004e218c87f800d00821e0c3a4800d0002006402180c7042a474c0808542801f019403080cd03c6025c010806506960c145c3830700ba0004027807302062442002c11b0003410404b802100560c1c00c81b70436000400f82ab210600b459884d7001e010c03c8039005200d458080250009) (q (ReplayFast.packedGroup 2 0x52001c0090003008c04b802100ba000400c80110dea00c42d985b1000622c40178077008a031c0028307060a0d1400e896b001601ac021869105b201f432d80fb046e2632002c0970042000400180c70dea00c400c804511620194190837f00d6010c5068eef048a0b6c08080888007000c04b80210dea) (ReplayFast.packedGroup 0 0x190f50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29443 : (runProg 6 (evenMask 217) (s29443,get4 s29443 0) p29443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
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
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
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
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1145,(R (R Z5086 u22 22) u86 86),Z1145,Z1145⟩,⟨Z2135,Z6472,Z2135,Z2135⟩,⟨Z2979,Z7339,Z2979,Z2979⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4266 u22 22) u86 86),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1371,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1371,Z1371⟩,⟨Z2302,Z6742,Z2302,Z2302⟩,⟨(R u63 Z3140 63),(R Z7638 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z478,(R Z4668 u106 106),Z478,Z478⟩,⟨Z1736,Z5774,Z1736,Z1736⟩,⟨(R u113 Z2525 113),(R (R Z6892 u70 70) u99 99),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3322,(R Z7756 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4914 u76 76) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u40 Z1925 40),(R Z6052 u70 70),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2767,(R Z7079 u116 116),Z2767,Z2767⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3992,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5165 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2152,Z6548,Z2152,Z2152⟩,⟨(R Z3014 u106 106),(R Z7365 u99 99),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z269,(R (R Z4308 u22 22) u86 86),Z269,Z269⟩,⟨Z1404,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1404,Z1404⟩,⟨Z2340,Z6781,Z2340,Z2340⟩,⟨Z3200,(R Z7658 u99 99),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z525 15),Z4754,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1818,Z5805,Z1818,Z1818⟩,⟨(R u49 Z2542 49),(R Z6941 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R (R Z7795 u99 99) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z753 79),(R Z4969 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1943,(R Z6128 u94 94),Z1943,Z1943⟩,⟨(R Z2803 u86 86),Z7114,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4068 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1286,(R (R Z5319 u22 22) u86 86),Z1286,Z1286⟩,⟨Z2225,Z6616,Z2225,Z2225⟩,⟨(R u127 Z3063 127),Z7426,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4424,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1471,(R Z5552 u106 106),Z1471,Z1471⟩,⟨(R u48 Z2359 48),Z6827,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3233 63),(R Z7686 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z589,Z4804,Z589,Z589⟩,⟨(R u40 Z1836 40),(R Z5838 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2598 49),(R Z6997 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,(R Z7843 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u20 (R u18 Z878 18) 20),(R Z5023 u76 76),(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6260 u99 99),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u127 Z2852 127),(R Z7139 u99 99),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u18 Z1308 18),(R (R Z5344 u22 22) u86 86),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u48 Z2254 48),Z6700,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3107,(R Z7575 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z434 65),Z4560,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1526 u22 22) u32 32),Z5629,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6851 u99 99),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3266 63),(R Z7729 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4875,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1893,(R Z5956 u70 70),Z1893,Z1893⟩,⟨(R u49 Z2706 49),(R (R Z7031 u70 70) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3572⟩,⟨⟨(R u20 Z980 20),(R Z5045 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6344,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u49 Z2932 49),(R Z7171 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1154 u24 24),Z5112,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2140,(R Z6496 u94 94),Z2140,Z2140⟩,⟨Z2987,(R Z7347 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4280 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1387,(R (R Z5388 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2313,Z6747,Z2313,Z2313⟩,⟨(R u127 Z3154 127),(R Z7643 u99 99),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z484,Z4700,Z484,Z484⟩,⟨(R Z1759 u106 106),(R Z5789 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2529 113),(R Z6899 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,Z7762,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4938 u22 22) u76 76) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1929,(R (R Z6068 u70 70) u99 99),Z1929,Z1929⟩,⟨(R Z2778 u22 22),(R Z7098 u99 99),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1242,Z5170,Z1242,Z1242⟩,⟨Z2156,Z6564,Z2156,Z2156⟩,⟨Z3018,Z7387,Z3018,Z3018⟩⟩,⟨⟨(R Z273 u22 22),Z4324,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u20 Z1414 20),(R (R Z5415 u22 22) u86 86),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2344,Z6806,Z2344,Z2344⟩,⟨Z3211,Z7665,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z555 79),Z4763,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1822,Z5816,Z1822,Z1822⟩,⟨(R u49 Z2546 49),(R Z6970 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,Z7808,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z759 15),(R Z4981 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1958,Z6148,Z1958,Z1958⟩,⟨(R u63 Z2814 63),(R Z7118 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4086 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z1293 18),(R (R Z5330 u22 22) u86 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2240 u99 99),Z6628,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3079,(R Z7436 u94 94),Z3079,Z3079⟩⟩,⟨⟨Z349,(R Z4444 u106 106),Z349,Z349⟩,⟨Z1493,(R Z5559 u106 106),Z1493,Z1493⟩,⟨(R u48 Z2363 48),(R Z6831 u94 94),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3248 127),(R (R Z7694 u94 94) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4818,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5844 u106 106),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z7008 u70 70) u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3496,(R Z7850 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5029 u76 76) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2029 u99 99),Z6280,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u40 Z2873 40),Z7148,(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3765⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4152,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1330,(R (R Z5350 u22 22) u86 86),Z1330,Z1330⟩,⟨(R u48 Z2260 48),(R Z6713 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3116,(R Z7587 u94 94),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z446 65),(R Z4596 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5753,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6862,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7736 u99 99),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z685,Z4880,Z685,Z685⟩,⟨Z1900,(R Z5988 u94 94),Z1900,Z1900⟩,⟨(R u49 Z2717 49),Z7056,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3579⟩,⟨⟨Z1023,(R Z5055 u76 76),Z1023,Z1023⟩,⟨Z2084,(R Z6416 u99 99),Z2084,Z2084⟩,⟨(R u113 Z2947 113),Z7299,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1161 88),(R Z5150 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2144,(R Z6516 u94 94),Z2144,Z2144⟩,⟨Z2995,(R Z7351 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1392 u95 95),(R (R Z5392 u22 22) u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2319 u47 47),(R Z6768 u94 94),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3166 127),Z7648,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4733 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1763 u106 106),Z5794,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2533 113),(R (R Z6921 u70 70) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,(R Z7766 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4943 u22 22) u76 76) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1934,(R Z6088 u70 70),Z1934,Z1934⟩,⟨Z2787,Z7105,Z2787,Z2787⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4028,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1262,(R Z5176 u106 106),Z1262,Z1262⟩,⟨Z2191,(R Z6584 u99 99),Z2191,Z2191⟩,⟨(R u127 Z3045 127),Z7391,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4352,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u96 Z1433 96),Z5470,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u48 Z2349 48),(R Z6818 u94 94),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3220,Z7677,Z3220,Z3220⟩⟩,⟨⟨Z567,(R (R Z4786 u22 22) u86 86),Z567,Z567⟩,⟨Z1826,(R Z5821 u106 106),Z1826,Z1826⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6977 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3458,Z7814,Z3458,Z3458⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z4995 u76 76) u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R Z1973 u70 70) u104 104),Z6164,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u127 Z2834 127),(R Z7126 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4098 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 Z1297 18),(R (R Z5334 u22 22) u86 86),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2246,Z6668,Z2246,Z2246⟩,⟨Z3088,Z7463,Z3088,Z3088⟩⟩,⟨⟨(R u88 Z385 88),Z4468,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5566 u106 106),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2367,(R Z6837 u94 94),Z2367,Z2367⟩,⟨(R u127 Z3253 127),(R (R Z7709 u94 94) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4859,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5852 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2664,(R (R Z7013 u70 70) u116 116),Z2664,Z2664⟩,Z3536⟩,⟨⟨(R Z965 u84 84),(R Z5034 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z2037 40),Z6300,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u88 Z2900 88),(R Z7160 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3793⟩⟩,⟨⟨⟨Z163,Z4168,Z163,Z163⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5361 u22 22) u86 86),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6721 u70 70),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3121 u116 116),Z7618,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4624 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5761 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z6878 u116 116),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u127 Z3295 127),Z7742,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z691,(R Z4884 u106 106),Z691,Z691⟩,⟨Z1912,Z6008,Z1912,Z1912⟩,⟨(R u113 Z2732 113),Z7063,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3602⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R Z5076 u22 22) u86 86),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2107,Z6436,Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R Z7321 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3976 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z5159,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2148,(R Z6528 u94 94),Z2148,Z2148⟩,⟨Z3006,Z7358,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4296 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1397,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1397,Z1397⟩,⟨Z2329,Z6775,Z2329,Z2329⟩,⟨Z3195,(R Z7652 u99 99),Z3195,Z3195⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4743 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1785,(R Z5799 u106 106),Z1785,Z1785⟩,⟨(R u113 Z2537 113),(R (R Z6929 u70 70) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R Z7786 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1938 40),Z6108,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2796,(R Z7109 u99 99),Z2796,Z2796⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4052 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1280,Z5190,Z1280,Z1280⟩,⟨(R Z2212 u47 47),(R Z6597 u99 99),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3056 127),Z7413,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4392,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1454,Z5518,Z1454,Z1454⟩,⟨Z2353,Z6823,Z2353,Z2353⟩,⟨(R Z3227 u94 94),Z7681,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z580,(R (R (R Z4792 u22 22) u86 86) u106 106),Z580,Z580⟩,⟨(R u40 Z1831 40),Z5831,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2575 113),(R (R Z6987 u70 70) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3464,(R Z7837 u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5018 u76 76),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u40 Z1978 40),Z6245,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2846 127),Z7132,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4116 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z1303 18),(R (R Z5339 u22 22) u86 86),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2250,Z6684,Z2250,Z2250⟩,⟨Z3096,Z7485,Z3096,Z3096⟩⟩,⟨⟨(R u1 Z414 1),Z4492,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1510,Z5611,Z1510,Z1510⟩,⟨Z2384,Z6843,Z2384,Z2384⟩,⟨(R u127 Z3258 127),(R Z7723 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4868,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1879,Z5914,Z1879,Z1879⟩,⟨Z2668,(R (R Z7024 u70 70) u116 116),Z2668,Z2668⟩,Z3553⟩,⟨⟨(R u20 (R u18 Z972 18) 20),(R (R Z5039 u76 76) u106 106),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6316 u99 99),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u49 Z2921 49),Z7166,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3810⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4258 u22 22) u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1364,(R (R Z5376 u22 22) u86 86),Z1364,Z1364⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6732,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3127 63),Z7629,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z471,Z4648,Z471,Z471⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5768 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6885 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z7746,Z3318,Z3318⟩⟩,⟨⟨Z704,Z4902,Z704,Z704⟩,⟨Z1920,Z6024,Z1920,Z1920⟩,⟨(R u113 Z2743 113),Z7067,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3632⟩,⟨⟨(R Z1072 u86 86),(R (R (R Z5081 u22 22) u86 86) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2130 u106 106),(R Z6452 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2968,(R Z7334 u99 99),Z2968,Z2968⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1150 u24 24),(R (R Z5087 u22 22) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2137,Z6476,Z2137,Z2137⟩,⟨Z2981,(R Z7340 u116 116),Z2981,Z2981⟩⟩,⟨⟨Z194,(R (R Z4274 u22 22) u86 86),Z194,Z194⟩,⟨Z1375,(R (R Z5384 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2303,Z6744,Z2303,Z2303⟩,⟨(R u127 Z3151 127),(R Z7639 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z480,(R Z4672 u106 106),Z480,Z480⟩,⟨Z1737,Z5776,Z1737,Z1737⟩,⟨(R u113 Z2526 113),(R Z6895 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z7758,Z3324,Z3324⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4916 u76 76),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u40 Z1926 40),(R Z6056 u70 70),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2774,Z7081,Z2774,Z2774⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3996,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,Z5166,Z1235,Z1235⟩,⟨Z2153,Z6552,Z2153,Z2153⟩,⟨(R Z3015 u106 106),(R (R Z7367 u99 99) u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4310 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u20 Z1408 20),(R (R Z5405 u22 22) u86 86),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2341,(R Z6782 u94 94),Z2341,Z2341⟩,⟨Z3201,(R Z7659 u99 99),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z531 15),Z4760,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u40 Z1819 40),Z5808,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2543 49),(R (R Z6943 u70 70) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,Z7803,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4972 u76 76) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1944,Z6132,Z1944,Z1944⟩,⟨(R Z2804 u86 86),(R Z7115 u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3710⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4072 u76 76),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1287,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1287,Z1287⟩,⟨(R Z2236 u99 99),(R Z6620 u116 116),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3068,Z7429,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),Z4432,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1490,Z5554,Z1490,Z1490⟩,⟨(R u48 Z2360 48),Z6828,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3237 63),(R Z7691 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z590,Z4805,Z590,Z590⟩,⟨(R u40 Z1837 40),(R Z5840 u106 106),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2610 49),(R (R Z6998 u70 70) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,Z7845,Z3491,Z3491⟩⟩,⟨⟨(R u20 (R u18 Z879 18) 20),(R Z5024 u76 76),(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨(R (R Z2025 u99 99) u104 104),Z6264,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨Z2855,(R Z7144 u99 99),Z2855,Z2855⟩,Z3762⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4136,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1317,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1317,Z1317⟩,⟨(R u48 Z2255 48),(R Z6704 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3109,Z7577,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z437 65),Z4580,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5640,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2399 u106 106),(R (R Z6853 u99 99) u116 116),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7730 u94 94) u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z669,(R Z4876 u106 106),Z669,Z669⟩,⟨Z1894,Z5960,Z1894,Z1894⟩,⟨(R u49 Z2707 49),(R Z7032 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3575⟩,⟨⟨(R u20 (R u18 Z984 18) 20),(R Z5048 u76 76),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6348,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u113 Z2940 113),Z7172,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1156 88),Z5117,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2141,(R (R Z6500 u94 94) u99 99),Z2141,Z2141⟩,⟨Z2989,(R Z7348 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4282 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1388 u95 95),(R (R Z5389 u22 22) u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2314,Z6764,Z2314,Z2314⟩,⟨(R u127 Z3162 127),Z7644,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z491,Z4708,Z491,Z491⟩,⟨(R Z1760 u106 106),Z5790,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2530 113),(R Z6900 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z7763 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1930,(R Z6072 u70 70),Z1930,Z1930⟩,⟨(R Z2779 u22 22),Z7101,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1259 u17 17),(R Z5172 u106 106),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2157,Z6568,Z2157,Z2157⟩,⟨(R u63 Z3024 63),Z7388,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z300,Z4332,Z300,Z300⟩,⟨(R u96 Z1421 96),(R (R Z5416 u22 22) u86 86),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2345,(R Z6807 u94 94),Z2345,Z2345⟩,⟨Z3214,Z7666,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z556 79),Z4765,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u40 Z1823 40),(R Z5817 u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2547 49),(R (R Z6971 u70 70) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3452,(R Z7809 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z760 15),(R Z4982 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1967,Z6152,Z1967,Z1967⟩,⟨(R u63 Z2815 63),(R (R Z7119 u94 94) u99 99),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4088 u76 76),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1294,(R (R Z5331 u22 22) u86 86),Z1294,Z1294⟩,⟨(R Z2241 u99 99),Z6656,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3082,(R (R Z7441 u94 94) u116 116),Z3082,Z3082⟩⟩,⟨⟨Z353,Z4448,Z353,Z353⟩,⟨(R (R Z1494 u94 94) u95 95),Z5561,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u48 Z2364 48),(R Z6833 u94 94),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3249 127),(R Z7696 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4819 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5845 u106 106),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u20 Z2654 20),(R Z7010 u70 70),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3517⟩,⟨⟨(R u20 Z924 20),(R Z5030 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z6284 u116 116),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u40 Z2876 40),Z7151,(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3767⟩⟩,⟨⟨⟨Z159,Z4156,Z159,Z159⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5354 u22 22) u86 86),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u48 Z2261 48),(R Z6715 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3118 u116 116),Z7596,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4604,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5754 u106 106),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6870,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7737 u99 99),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,Z4881,Z688,Z688⟩,⟨Z1901,Z5992,Z1901,Z1901⟩,⟨(R u49 Z2719 49),(R Z7057 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3589⟩,⟨⟨Z1037,(R (R Z5073 u22 22) u86 86),Z1037,Z1037⟩,⟨Z2095,Z6420,Z2095,Z2095⟩,⟨(R u113 Z2952 113),Z7302,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1162 88),Z5154,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2145,(R Z6520 u94 94),Z2145,Z2145⟩,⟨Z2998,(R Z7352 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4290 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1393 u95 95),(R (R Z5394 u22 22) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2326,Z6769,Z2326,Z2326⟩,⟨Z3175,(R Z7649 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4735 u22 22) u76 76) u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1770,Z5795,Z1770,Z1770⟩,⟨(R u113 Z2534 113),(R Z6922 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R Z7767 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1935 40),(R (R Z6092 u70 70) u116 116),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2790,Z7106,Z2790,Z2790⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4032,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1264,(R Z5177 u106 106),Z1264,Z1264⟩,⟨Z2203,(R Z6588 u99 99),Z2203,Z2203⟩,⟨(R u127 Z3049 127),(R Z7392 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4360,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5473,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u48 Z2350 48),Z6819,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3224,Z7678,Z3224,Z3224⟩⟩,⟨⟨Z569,(R (R Z4789 u22 22) u86 86),Z569,Z569⟩,⟨Z1828,(R Z5822 u106 106),Z1828,Z1828⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6978 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3460,Z7833,Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5013 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z1974 u70 70) u104 104),Z6168,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u127 Z2837 127),(R Z7127 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4100 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1298,(R (R Z5335 u22 22) u86 86),Z1298,Z1298⟩,⟨(R u48 Z2247 48),Z6672,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3091,(R Z7465 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u88 Z396 88),Z4480,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1499 u95 95),(R Z5567 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2368,(R Z6838 u94 94),Z2368,Z2368⟩,⟨(R u127 Z3254 127),(R Z7718 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4860,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1871,Z5860,Z1871,Z1871⟩,⟨(R u20 Z2665 20),(R Z7014 u70 70),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3539⟩,⟨⟨(R Z966 u84 84),(R Z5035 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6301,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7162,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3794⟩⟩,⟨⟨⟨Z174,Z4172,Z174,Z174⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5373 u22 22) u86 86),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6723 u70 70),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3122 u116 116),Z7622,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z455,Z4628,Z455,Z455⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5763,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6880,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7743,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z692,(R Z4886 u106 106),Z692,Z692⟩,⟨Z1913,Z6012,Z1913,Z1913⟩,⟨(R u113 Z2733 113),Z7064,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3603⟩,⟨⟨Z1069,(R (R Z5078 u22 22) u86 86),Z1069,Z1069⟩,⟨Z2108,(R Z6440 u116 116),Z2108,Z2108⟩,⟨(R u113 Z2958 113),Z7331,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3980,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5160,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2149,(R Z6532 u94 94),Z2149,Z2149⟩,⟨Z3009,(R Z7359 u116 116),Z3009,Z3009⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4302 u22 22) u86 86),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1398,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1398,Z1398⟩,⟨Z2330,(R Z6776 u116 116),Z2330,Z2330⟩,⟨Z3196,(R Z7655 u99 99),Z3196,Z3196⟩⟩,⟨⟨Z512,(R (R Z4744 u76 76) u106 106),Z512,Z512⟩,⟨Z1786,(R Z5800 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2538 113),(R Z6930 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,(R Z7787 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1939 40),Z6112,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2800,Z7110,Z2800,Z2800⟩,Z3691⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1282,(R (R Z5313 u22 22) u86 86),Z1282,Z1282⟩,⟨(R Z2214 u47 47),(R Z6600 u99 99),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3057 127),Z7417,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4400,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1456,Z5543,Z1456,Z1456⟩,⟨Z2354,Z6824,Z2354,Z2354⟩,⟨(R Z3228 u94 94),(R Z7682 u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z586,(R (R Z4796 u22 22) u86 86),Z586,Z586⟩,⟨Z1832,Z5835,Z1832,Z1832⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R (R Z6989 u70 70) u94 94) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3465,Z7839,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5019 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1980 40),Z6248,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z2847 127),Z7133,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4120 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z1305 18),(R (R Z5340 u22 22) u86 86),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2251,Z6688,Z2251,Z2251⟩,⟨Z3097,(R Z7567 u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z415 1),Z4496,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1519,Z5614,Z1519,Z1519⟩,⟨Z2394,Z6844,Z2394,Z2394⟩,⟨(R u127 Z3260 127),(R (R Z7724 u94 94) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4869 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1885,Z5922,Z1885,Z1885⟩,⟨Z2700,(R Z7027 u70 70),Z2700,Z2700⟩,Z3557⟩,⟨⟨(R u20 (R u18 Z973 18) 20),(R (R Z5040 u76 76) u106 106),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6332,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u49 Z2926 49),(R Z7167 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3811⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4260 u22 22) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1366,(R (R Z5379 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2295,Z6736,Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R Z7631 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z472,(R Z4652 u106 106),Z472,Z472⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5771 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),(R Z6889 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,Z7747,Z3319,Z3319⟩⟩,⟨⟨Z710,(R (R (R Z4905 u22 22) u76 76) u86 86),Z710,Z710⟩,⟨Z1922,Z6028,Z1922,Z1922⟩,⟨(R u113 Z2744 113),Z7070,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3633⟩,⟨⟨(R Z1074 u86 86),(R (R Z5082 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2131 u106 106),Z6456,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2969,Z7335,Z2969,Z2969⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1151 u24 24),Z5092,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2138,(R Z6484 u116 116),Z2138,Z2138⟩,⟨Z2984,Z7341,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4276 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1376,(R (R Z5385 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2304,(R Z6745 u116 116),Z2304,Z2304⟩,⟨(R u127 Z3152 127),(R (R Z7640 u94 94) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z481,Z4684,Z481,Z481⟩,⟨Z1750,Z5777,Z1750,Z1750⟩,⟨(R u113 Z2527 113),(R Z6896 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,Z7759,Z3325,Z3325⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4918 u76 76),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u40 Z1927 40),(R (R Z6060 u70 70) u94 94),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R Z2776 u22 22),(R Z7096 u94 94),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4000,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1236,Z5167,Z1236,Z1236⟩,⟨Z2154,Z6556,Z2154,Z2154⟩,⟨(R Z3016 u106 106),Z7372,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4312 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u20 Z1409 20),(R (R Z5409 u22 22) u86 86),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2342,Z6785,Z2342,Z2342⟩,⟨Z3208,Z7662,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),(R Z4761 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1820,Z5810,Z1820,Z1820⟩,⟨(R u49 Z2544 49),(R Z6966 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3433,Z7804,Z3433,Z3433⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4974 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1955,(R Z6136 u99 99),Z1955,Z1955⟩,⟨(R Z2805 u86 86),Z7116,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4076 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1288,(R (R Z5324 u22 22) u86 86),Z1288,Z1288⟩,⟨(R Z2237 u99 99),Z6624,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3071,(R Z7431 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),Z4436,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1491,Z5556,Z1491,Z1491⟩,⟨(R u48 Z2361 48),(R Z6829 u94 94),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3241 63),(R Z7692 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z591,Z4816,Z591,Z591⟩,⟨Z1859,(R Z5841 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2633 113),(R Z6999 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,(R Z7846 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z5026 u76 76),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z2027 u104 104),Z6272,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,Z7146,Z2859,Z2859⟩,Z3763⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,⟨Z1318,(R (R Z5346 u22 22) u86 86),Z1318,Z1318⟩,⟨Z2258,(R Z6708 u116 116),Z2258,Z2258⟩,⟨Z3110,(R Z7583 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z440 65),Z4584,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5650,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6855 u99 99),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3269 63),(R (R Z7731 u94 94) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,Z4877,Z671,Z671⟩,⟨Z1896,Z5968,Z1896,Z1896⟩,⟨(R u49 Z2712 49),(R (R Z7034 u70 70) u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3577⟩,⟨⟨(R u20 (R u18 Z985 18) 20),(R Z5050 u76 76),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R u40 Z2053 40),(R Z6408 u94 94),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u113 Z2943 113),Z7295,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1158 88),(R Z5120 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2142,(R Z6504 u94 94),Z2142,Z2142⟩,⟨Z2990,(R Z7349 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4284 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1389 u95 95),(R (R (R Z5390 u22 22) u86 86) u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2317 u47 47),Z6766,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3163 127),Z7646,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z502,Z4724,Z502,Z502⟩,⟨Z1761,Z5791,Z1761,Z1761⟩,⟨(R u113 Z2531 113),(R Z6919 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,Z7764,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1931,(R Z6080 u70 70),Z1931,Z1931⟩,⟨Z2781,Z7102,Z2781,Z2781⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4020,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1260 u17 17),(R Z5173 u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2159,(R Z6572 u99 99),Z2159,Z2159⟩,⟨(R u63 Z3025 63),(R Z7389 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4340,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1424,(R (R Z5417 u22 22) u86 86),Z1424,Z1424⟩,⟨Z2347,(R Z6815 u116 116),Z2347,Z2347⟩,⟨Z3215,Z7673,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4784 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u40 Z1824 40),(R Z5818 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6972 u70 70),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3454,Z7810,Z3454,Z3454⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4988 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1971 u104 104),Z6156,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2820 63),(R Z7123 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3724⟩⟩,⟨⟨⟨Z88,(R Z4092 u76 76),Z88,Z88⟩,⟨Z1295,(R (R Z5332 u22 22) u86 86),Z1295,Z1295⟩,⟨Z2242,Z6660,Z2242,Z2242⟩,⟨Z3085,Z7445,Z3085,Z3085⟩⟩,⟨⟨(R u40 Z366 40),Z4452,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5563,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2365,(R Z6835 u94 94),Z2365,Z2365⟩,⟨(R u127 Z3250 127),(R (R Z7700 u94 94) u99 99),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4823,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5846 u106 106),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u20 Z2656 20),(R Z7011 u70 70),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3521⟩,⟨⟨Z963,(R Z5031 u76 76),Z963,Z963⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6288,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R Z2881 u24 24),Z7158,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3771⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4160,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5355 u22 22) u86 86),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2266,(R Z6719 u70 70),Z2266,Z2266⟩,⟨(R Z3119 u116 116),(R Z7604 u99 99),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4612,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5758,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6873,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3292 127),(R (R Z7738 u99 99) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z689,Z4882,Z689,Z689⟩,⟨Z1905,(R Z5996 u99 99),Z1905,Z1905⟩,⟨(R u113 Z2727 113),Z7058,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3593⟩,⟨⟨Z1038,(R (R Z5074 u22 22) u86 86),Z1038,Z1038⟩,⟨Z2096,Z6428,Z2096,Z2096⟩,⟨(R u113 Z2953 113),(R Z7304 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1165 88),Z5157,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2146,(R (R Z6521 u94 94) u116 116),Z2146,Z2146⟩,⟨Z3002,Z7354,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4292 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1394,(R (R Z5395 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2327,(R Z6770 u99 99),Z2327,Z2327⟩,⟨Z3177,Z7650,Z3177,Z3177⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4737 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1782,(R Z5796 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2535 113),(R Z6926 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3376,(R Z7770 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1936 40),(R Z6096 u70 70),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2791,(R Z7107 u94 94),Z2791,Z2791⟩,Z3668⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4040,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1265,Z5178,Z1265,Z1265⟩,⟨Z2204,(R (R Z6592 u99 99) u116 116),Z2204,Z2204⟩,⟨(R u127 Z3050 127),(R Z7395 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4368,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1447,Z5511,Z1447,Z1447⟩,⟨(R u48 Z2351 48),(R Z6820 u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3225 u94 94),(R Z7679 u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z576,(R (R Z4790 u22 22) u86 86),Z576,Z576⟩,⟨(R u40 Z1829 40),Z5825,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2572 113),(R (R Z6979 u70 70) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3462,(R Z7834 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5014 u76 76) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1976 u70 70) u104 104),Z6236,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u127 Z2840 127),(R Z7128 u99 99),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4104 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u18 Z1299 18),(R (R Z5337 u22 22) u86 86),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u48 Z2248 48),Z6676,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3094,Z7479,Z3094,Z3094⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4484,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1506,(R Z5569 u106 106),Z1506,Z1506⟩,⟨Z2382,(R Z6839 u99 99),Z2382,Z2382⟩,⟨(R u127 Z3255 127),(R (R Z7720 u94 94) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4861 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1873,Z5882,Z1873,Z1873⟩,⟨(R u20 Z2666 20),(R Z7015 u70 70),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3540⟩,⟨⟨(R Z967 u84 84),(R (R Z5036 u76 76) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z6308 u94 94),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2912,Z7163,Z2912,Z2912⟩,Z3795⟩⟩,⟨⟨⟨Z180,Z4188,Z180,Z180⟩,⟨Z1341,(R (R Z5374 u22 22) u86 86),Z1341,Z1341⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6727 u70 70),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R Z3123 u116 116),(R Z7624 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z459,Z4632,Z459,Z459⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5765,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),(R Z6881 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7744,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z693,(R Z4888 u106 106),Z693,Z693⟩,⟨Z1918,Z6016,Z1918,Z1918⟩,⟨(R u113 Z2738 113),(R Z7065 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3613⟩,⟨⟨(R Z1070 u86 86),(R (R Z5079 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2121,Z6444,Z2121,Z2121⟩,⟨Z2961,(R Z7332 u94 94),Z2961,Z2961⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3986 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1218 88),Z5162,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2150,(R Z6536 u99 99),Z2150,Z2150⟩,⟨(R Z3012 u106 106),Z7360,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z262,(R (R Z4304 u22 22) u86 86),Z262,Z262⟩,⟨(R u20 Z1402 20),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2338,Z6777,Z2338,Z2338⟩,⟨Z3197,(R Z7656 u99 99),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),(R Z4748 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1788,(R Z5801 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2540 113),(R Z6931 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R (R Z7788 u99 99) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1940 40),Z6120,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2801 u86 86),Z7112,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1283,(R (R Z5315 u22 22) u86 86),Z1283,Z1283⟩,⟨Z2218,Z6608,Z2218,Z2218⟩,⟨(R u127 Z3061 127),Z7422,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4404,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1465,Z5548,Z1465,Z1465⟩,⟨Z2355,Z6825,Z2355,Z2355⟩,⟨(R Z3229 u94 94),Z7684,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z587,(R (R Z4797 u22 22) u86 86),Z587,Z587⟩,⟨Z1834,Z5836,Z1834,Z1834⟩,⟨Z2594,(R Z6993 u70 70),Z2594,Z2594⟩,⟨Z3467,(R Z7840 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5021 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1983 40),(R Z6252 u94 94),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2849 127),(R Z7134 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4126 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1306 18),(R (R Z5342 u22 22) u86 86),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2252,(R Z6692 u116 116),Z2252,Z2252⟩,⟨Z3100,Z7568,Z3100,Z3100⟩⟩,⟨⟨(R u1 Z424 1),Z4504,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1521 u22 22) u32 32),Z5623,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6845 u116 116),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7726 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4873,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1886,Z5930,Z1886,Z1886⟩,⟨(R u49 Z2701 49),(R (R Z7028 u70 70) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3559⟩,⟨⟨(R u20 (R u18 Z974 18) 20),(R (R Z5041 u76 76) u106 106),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6336,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u49 Z2929 49),Z7169,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4262 u22 22) u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1369,(R (R Z5380 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2300,(R Z6737 u94 94),Z2300,Z2300⟩,⟨(R u63 Z3136 63),Z7632,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z474,(R Z4656 u106 106),Z474,Z474⟩,⟨Z1712,(R Z5772 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2518 49),(R (R Z6890 u70 70) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z7754,Z3320,Z3320⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4912 u76 76),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1923,(R Z6032 u70 70),Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R Z7071 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3635⟩,⟨⟨Z1075,(R (R Z5083 u22 22) u86 86),Z1075,Z1075⟩,⟨(R Z2133 u106 106),(R Z6460 u99 99),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2977,Z7337,Z2977,Z2977⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1153 u24 24),(R Z5095 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2139,Z6488,Z2139,Z2139⟩,⟨Z2986,(R Z7343 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4278 u22 22) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1381,(R (R Z5387 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2312,Z6746,Z2312,Z2312⟩,⟨(R u127 Z3153 127),(R Z7642 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z483,Z4692,Z483,Z483⟩,⟨Z1751,Z5786,Z1751,Z1751⟩,⟨(R u113 Z2528 113),(R (R Z6898 u70 70) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,(R Z7760 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4920 u76 76),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u40 Z1928 40),(R Z6064 u70 70),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2777 u22 22),Z7097,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4004,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1241,Z5169,Z1241,Z1241⟩,⟨Z2155,(R Z6560 u116 116),Z2155,Z2155⟩,⟨(R Z3017 u106 106),(R Z7374 u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z272 u22 22),Z4320,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1410,(R (R Z5411 u22 22) u86 86),Z1410,Z1410⟩,⟨Z2343,(R Z6790 u116 116),Z2343,Z2343⟩,⟨Z3209,(R Z7664 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),Z4762,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1821,Z5814,Z1821,Z1821⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6968 u70 70) u116 116),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3434,Z7807,Z3434,Z3434⟩⟩,⟨⟨Z758,(R Z4976 u76 76),Z758,Z758⟩,⟨Z1956,Z6140,Z1956,Z1956⟩,⟨Z2806,Z7117,Z2806,Z2806⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4084 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z1290 18),(R (R Z5327 u22 22) u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2238,Z6625,Z2238,Z2238⟩,⟨Z3073,Z7432,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z346 79),Z4440,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1492,Z5558,Z1492,Z1492⟩,⟨(R u48 Z2362 48),(R (R Z6830 u94 94) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7693 u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z618,Z4817,Z618,Z618⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z5842 u106 106),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u113 Z2635 113),(R (R (R Z7006 u70 70) u99 99) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R Z7847 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z917,(R Z5027 u76 76),Z917,Z917⟩,⟨(R (R Z2028 u99 99) u104 104),Z6276,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R u40 Z2871 40),Z7147,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3764⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4144,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1324,(R (R Z5349 u22 22) u86 86),Z1324,Z1324⟩,⟨(R u48 Z2259 48),Z6712,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3113,(R (R Z7585 u94 94) u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z441 65),Z4592,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5652,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6860 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7735 u99 99),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z679,Z4878,Z679,Z679⟩,⟨Z1899,Z5984,Z1899,Z1899⟩,⟨(R u49 Z2713 49),(R (R Z7035 u70 70) u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3578⟩,⟨⟨(R u20 (R u18 Z986 18) 20),(R Z5054 u76 76),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2083,Z6412,Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R Z7296 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3882,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u88 Z1159 88),Z5149,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2143,(R Z6512 u94 94),Z2143,Z2143⟩,⟨Z2992,(R (R Z7350 u94 94) u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1390 u95 95),(R (R Z5391 u22 22) u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2318 u47 47),Z6767,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3164 127),Z7647,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4728,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1762 u106 106),Z5793,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2532 113),(R Z6920 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,Z7765,Z3359,Z3359⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R (R Z4942 u22 22) u76 76) u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1933,(R Z6084 u70 70),Z1933,Z1933⟩,⟨Z2782,(R Z7104 u116 116),Z2782,Z2782⟩,Z3661⟩⟩,⟨⟨⟨Z35,(R Z4024 u106 106),Z35,Z35⟩,⟨(R Z1261 u17 17),(R Z5175 u106 106),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2189,(R Z6580 u99 99),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z7390,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4344 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 Z1427 96),(R Z5424 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2348,Z6817,Z2348,Z2348⟩,⟨Z3217,(R Z7675 u116 116),Z3217,Z3217⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4785 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u40 Z1825 40),(R Z5820 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2549 49),(R Z6974 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z7811,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z763 15),(R Z4989 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6160 u116 116),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z7125 u94 94) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4096 u76 76) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z1296 18),(R (R (R Z5333 u22 22) u86 86) u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u48 Z2243 48),(R Z6664 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3086,(R Z7450 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u40 Z368 40),Z4460,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5565,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2366,(R (R Z6836 u94 94) u116 116),Z2366,Z2366⟩,⟨(R u127 Z3251 127),(R (R (R Z7702 u94 94) u99 99) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4825,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z5850 u106 106),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u20 Z2657 20),(R Z7012 u70 70),(R u20 Z2657 20),(R u20 Z2657 20)⟩,Z3524⟩,⟨⟨(R Z964 u84 84),(R Z5033 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z2036 40),Z6292,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u88 Z2889 88),Z7159,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3773⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4164 u106 106),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1338 u82 82),(R (R Z5360 u22 22) u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2276,(R (R Z6720 u70 70) u94 94),Z2276,Z2276⟩,⟨Z3120,Z7611,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z450 65),Z4620,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5759,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z6875 u116 116),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7740 u99 99),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z690,(R Z4883 u106 106),Z690,Z690⟩,⟨Z1906,Z6000,Z1906,Z1906⟩,⟨(R u113 Z2731 113),Z7062,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3596⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z5075 u22 22) u86 86),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2104,Z6432,Z2104,Z2104⟩,⟨(R u113 Z2955 113),Z7320,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3911 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1181 u95 95),(R Z5158 u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2147,(R (R Z6524 u94 94) u116 116),Z2147,Z2147⟩,⟨Z3004,Z7356,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4294 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u20 Z1396 20),(R (R Z5396 u22 22) u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2328,Z6774,Z2328,Z2328⟩,⟨Z3194,Z7651,Z3194,Z3194⟩⟩,⟨⟨(R Z510 u106 106),(R Z4742 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1783,(R Z5797 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2536 113),(R Z6927 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,(R Z7775 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1937 40),(R Z6100 u70 70),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2793,Z7108,Z2793,Z2793⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4048,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1268,Z5186,Z1268,Z1268⟩,⟨(R Z2210 u47 47),(R Z6596 u99 99),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3051 127),(R Z7396 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4372,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1452,(R Z5514 u106 106),Z1452,Z1452⟩,⟨(R u48 Z2352 48),Z6821,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3226 u94 94),Z7680,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z579,(R (R Z4791 u22 22) u86 86),Z579,Z579⟩,⟨(R u40 Z1830 40),Z5829,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2573 113),(R Z6980 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3463,Z7836,Z3463,Z3463⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z5015 u76 76),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1977,Z6244,Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z7131,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4112 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z1302 18),(R (R Z5338 u22 22) u86 86),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u48 Z2249 48),(R Z6680 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3095,(R Z7480 u116 116),Z3095,Z3095⟩⟩,⟨⟨Z406,(R Z4488 u106 106),Z406,Z406⟩,⟨Z1507,(R Z5571 u106 106),Z1507,Z1507⟩,⟨Z2383,Z6842,Z2383,Z2383⟩,⟨(R u127 Z3257 127),(R Z7722 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4865,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1874,Z5902,Z1874,Z1874⟩,⟨(R u20 Z2667 20),(R Z7022 u70 70),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3542⟩,⟨⟨Z969,(R (R Z5037 u76 76) u106 106),Z969,Z969⟩,⟨(R u40 Z2040 40),Z6312,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2920 49),(R Z7164 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4254 u22 22) u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1343,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1343,Z1343⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z6728 u70 70) u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3124,Z7626,Z3124,Z3124⟩⟩,⟨⟨Z463,Z4640,Z463,Z463⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5766,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6882 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,(R Z7745 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z694,Z4901,Z694,Z694⟩,⟨Z1919,(R Z6020 u116 116),Z1919,Z1919⟩,⟨(R u113 Z2739 113),Z7066,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3620⟩,⟨⟨(R Z1071 u86 86),(R (R Z5080 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2122,Z6448,Z2122,Z2122⟩,⟨Z2965,Z7333,Z2965,Z2965⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3988 u22 22) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5164,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2151,Z6540,Z2151,Z2151⟩,⟨Z3013,Z7361,Z3013,Z3013⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4306 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u20 Z1403 20),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2339,Z6778,Z2339,Z2339⟩,⟨Z3198,(R (R Z7657 u99 99) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4752 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1789,Z5804,Z1789,Z1789⟩,⟨Z2541,(R Z6938 u70 70),Z2541,Z2541⟩,⟨Z3418,(R Z7793 u99 99),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z751 79),(R Z4966 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1942,Z6124,Z1942,Z1942⟩,⟨(R Z2802 u86 86),Z7113,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3703⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4064 u76 76),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1285,(R (R Z5318 u22 22) u86 86),Z1285,Z1285⟩,⟨Z2219,Z6612,Z2219,Z2219⟩,⟨(R u127 Z3062 127),Z7424,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4420,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1470,Z5551,Z1470,Z1470⟩,⟨Z2358,(R Z6826 u116 116),Z2358,Z2358⟩,⟨(R u63 Z3232 63),(R Z7685 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z588,(R (R Z4798 u22 22) u86 86),Z588,Z588⟩,⟨(R u40 Z1835 40),Z5837,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2597 49),(R Z6996 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,(R Z7841 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5022 u76 76) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1984 40),Z6256,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u127 Z2850 127),Z7136,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4128 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,(R (R Z5343 u22 22) u86 86),Z1307,Z1307⟩,⟨(R u48 Z2253 48),Z6696,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3101,Z7573,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z426 1),Z4512,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1522 u22 22) u32 32),(R Z5625 u106 106),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6847,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3265 63),(R (R Z7727 u94 94) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4874,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1891,(R Z5942 u116 116),Z1891,Z1891⟩,⟨(R u49 Z2705 49),(R Z7029 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3560⟩,⟨⟨(R u20 Z979 20),(R Z5044 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6340 u116 116),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u49 Z2930 49),(R Z7170 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3814⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4264 u22 22) u86 86),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1370,(R (R Z5382 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2301,Z6738,Z2301,Z2301⟩,⟨(R u63 Z3138 63),(R Z7633 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z475,(R Z4664 u106 106),Z475,Z475⟩,⟨Z1735,(R Z5773 u106 106),Z1735,Z1735⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6891 u70 70),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3321,Z7755,Z3321,Z3321⟩⟩,⟨⟨(R Z719 u70 70),(R Z4913 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1924,(R Z6040 u70 70),Z1924,Z1924⟩,⟨Z2753,Z7074,Z2753,Z2753⟩,Z3637⟩,⟨⟨Z1129,(R (R Z5085 u22 22) u86 86),Z1129,Z1129⟩,⟨(R Z2134 u106 106),Z6464,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2978,Z7338,Z2978,Z2978⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29443 ok29443)
