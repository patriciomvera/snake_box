import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s26565 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7895963147455695224848) (lf 57349) (lf 57349)) (node (lf 57727649128487) (lf 1062926485121916940) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132995625029) (lf 891816085010481160) (lf 51132995625029) (lf 51132995625029)) (node (lf 1130536563082215610) (lf 990889780730806320) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 86321394720907) (lf 131952670539816) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376620322978) (lf 1004423674189283364) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332555767837) (lf 8117450174931155845132) (lf 53332555767837) (lf 53332555767837)) (node (lf 3375385) (lf 8707773027779420438578) (lf 3375385) (lf 3375385))) (node (node (lf 14429642899) (lf 123158187999296) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 909830485197799484) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906676933) (lf 882808890990297148) (lf 15906676933) (lf 15906676933)) (lf 3408207)) (node (node (lf 1269903) (lf 981901275321548884) (lf 1269903) (lf 1269903)) (node (lf 1630405) (lf 747674506507681800) (lf 1630405) (lf 1630405)) (node (lf 1974385) (lf 7453331372673524531236) (lf 1974385) (lf 1974385)) (lf 837759150552727568))) (node (node (node (lf 1335443) (lf 8264925050528321617936) (lf 1335443) (lf 1335443)) (node (lf 12349415590) (lf 97866467762226) (lf 12349415590) (lf 12349415590)) (node (lf 134704470204565) (lf 1099008059235991560) (lf 134704470204565) (lf 134704470204565)) (node (lf 115457138689183988937637950) (lf 1098981670956531760) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 11745222795) (lf 7822347321140702724136) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 1004410480183771174) (lf 1499191) (lf 1499191)) (node (lf 123160135155868) (lf 846766899831734308) (lf 123160135155868) (lf 123160135155868)) (node (lf 3309861) (lf 882808888037507132) (lf 3309861) (lf 3309861))) (node (node (lf 12550643867) (lf 131956025983066) (lf 12550643867) (lf 12550643867)) (node (lf 12886450332) (lf 1062957277017636932) (lf 12886450332) (lf 12886450332)) (node (lf 15503777959) (lf 1098987170662613062) (lf 15503777959) (lf 15503777959)) (lf 3178845)) (node (node (lf 4362346513) (lf 97862910623752) (lf 4362346513) (lf 4362346513)) (node (lf 7315480589) (lf 129752305074184) (lf 7315480589) (lf 7315480589)) (node (lf 16443662547) (lf 1062939679261524004) (lf 16443662547) (lf 16443662547)) (lf 819747502097350696))) (node (node (node (lf 1006706695) (lf 105563585773596) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 120956211945564) (lf 61026049810471) (lf 61026049810471)) (node (lf 712789) (lf 8117306059743079727116) (lf 712789) (lf 712789)) (node (lf 8658067553) (lf 115455700910128) (lf 8658067553) (lf 8658067553))) (node (node (lf 9731956877) (lf 11677368366) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558581) (lf 122606955855914) (lf 35737953558581) (lf 35737953558581)) (node (lf 843877) (lf 93468421324842) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 8117477227315245695044) (lf 3391797) (lf 3391797))) (node (node (lf 103914386186389) (lf 963875879145439284) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 1099000917913403462) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846250187) (lf 7231871364596804927524) (lf 16846250187) (lf 16846250187)) (lf 3309929)) (node (node (lf 1400995) (lf 105013293711372) (lf 1400995) (lf 1400995)) (node (lf 1843407) (lf 846767993437601800) (lf 1843407) (lf 1843407)) (node (lf 13724936101521842143284) (lf 8117414160427787976742) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 14227767363))) (node (node (node (lf 5033271307) (lf 8043735265026314502172) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446959) (lf 1004400584444756004) (lf 62126769446959) (lf 62126769446959)) (node (lf 8191345281055680184474) (lf 1062926485121531916) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3285391) (lf 8707709977384637136946) (lf 3285391) (lf 3285391))) (node (node (lf 14161436819) (lf 15033172020) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 1004406082942500914) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 891810592686915634) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 1098987168515031110) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615939732) (lf 8265123232001670463546) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953940565910645915652) (lf 1062964968028889170) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 1098968476816900132) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 100617059377319) (lf 882810539720867852) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438020456222074355730) (lf 111055640854536) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17181884660) (lf 8707664936990316838954) (lf 17181884660) (lf 17181884660)) (lf 100066497888310)))) (node (node (node (node (lf 155659) (lf 95667175669776) (lf 155659) (lf 155659)) (node (lf 26940786647049) (lf 105014367518756) (lf 26940786647049) (lf 26940786647049)) (node (lf 7852499029) (lf 103361072824328) (lf 7852499029) (lf 7852499029)) (node (lf 68726792364093) (lf 846777889042399280) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 79174300680324) (lf 8264925063722461151272) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538930286643) (lf 1098983323445657636) (lf 33538930286643) (lf 33538930286643)) (node (lf 8389369941) (lf 8117477196528920117260) (lf 8389369941) (lf 8389369941)) (node (lf 3391773) (lf 990889781536456754) (lf 3391773) (lf 3391773))) (node (node (lf 963870385950048390) (lf 119860592590926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570860085) (lf 1099000917242314812) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369543845) (lf 990895282047385660) (lf 15369543845) (lf 15369543845)) (lf 3539279)) (node (node (lf 1564823) (lf 8855446079352376918102) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 846753699786227720) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577312605488510992432) (lf 9002857874867945439268) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 963859940119330832))) (node (node (node (lf 2483101701) (lf 8265105194513416765456) (lf 2483101701) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 122608164175932) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1098999269653250196) (lf 828743704692326412) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105567) (lf 1062957271447273520) (lf 2105567) (lf 2105567))) (node (node (lf 13892968591) (lf 8043735271623384268840) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 1004423674323501094) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 1062939681945911332) (lf 778331) (lf 778331)) (node (lf 3227943) (lf 891816087292264508) (lf 3227943) (lf 3227943))) (node (node (lf 12550627467) (lf 16107143280) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 1098986069003329604) (lf 516143) (lf 516143)) (node (lf 1621353597059760168) (lf 990907376675291218) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3408225)) (node (node (lf 12953329821) (lf 122608700391432) (lf 12953329821) (lf 12953329821)) (node (lf 7315628045) (lf 90163174998024) (lf 7315628045) (lf 7315628045)) (node (lf 16846315731) (lf 801731996492890150) (lf 16846315731) (lf 16846315731)) (lf 1080956280485314600))) (node (node (node (lf 11208351879) (lf 119857237147676) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 14966489192) (lf 131403384971431) (lf 131403384971431)) (node (lf 1794139) (lf 747674510937079820) (lf 1794139) (lf 1794139)) (node (lf 8657838145) (lf 1062970465587003440) (lf 8657838145) (lf 8657838145))) (node (node (lf 3422740499) (lf 116559910174766) (lf 3422740499) (lf 3422740499)) (node (lf 3825655849) (lf 105015977410608) (lf 3825655849) (lf 3825655849)) (node (lf 843843) (lf 103364025614384) (lf 843843) (lf 843843)) (node (lf 3522871) (lf 945863680867319876) (lf 3522871) (lf 3522871))) (node (node (lf 121508719730843) (lf 1008922871206674484) (lf 121508719730843) (lf 121508719730843)) (node (lf 9445602264933595545760) (lf 111063493050442) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68727060930667) (lf 8707610890496253411364) (lf 68727060930667) (lf 68727060930667)) (lf 3285391)) (node (node (lf 10773348921001831055364) (lf 738667311078342668) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15101190289) (lf 91266444738568) (lf 15101190289) (lf 15101190289)) (node (lf 2023543) (lf 8707745999584586399782) (lf 2023543) (lf 2023543)) (lf 14631067738))) (node (node (node (lf 10403029131) (lf 981870488995971100) (lf 10403029131) (lf 10403029131)) (node (lf 62125695639569) (lf 1004406082002976804) (lf 62125695639569) (lf 62125695639569)) (node (lf 1810525) (lf 801717706465624076) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 7748515314347014651954) (lf 3178761) (lf 3178761))) (node (node (lf 85771907383428) (lf 116560447045686) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399583387) (lf 1004410480989077554) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 97866467835954) (lf 1876069) (lf 1876069)) (node (lf 3260741) (lf 1062960569982451786) (lf 3260741) (lf 3260741))) (node (node (lf 270363) (lf 954868682440998976) (lf 270363) (lf 270363)) (node (lf 1026937276495052932) (lf 120953259155548) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584210991) (lf 7305712384087305895972) (lf 7584210991) (lf 7584210991)) (lf 3375485)) (node (node (lf 100617059360903) (lf 1004411577950584844) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605361361107) (lf 129749620228104) (lf 133605361361107) (lf 133605361361107)) (node (lf 17181884600) (lf 8707709972986590625834) (lf 17181884600) (lf 17181884600)) (lf 105564056027200)))) (node (node (node (node (lf 1106053) (lf 105562780467216) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 91269397995558) (lf 57727112224777) (lf 57727112224777)) (node (lf 134705007206611) (lf 1062957271447273480) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792889672121417788) (lf 1062950674377408560) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1171471) (lf 927833887449972776) (lf 1171471) (lf 1171471)) (node (lf 64325524299827) (lf 105014500917286) (lf 64325524299827) (lf 64325524299827)) (node (lf 105181121531399715726983196) (lf 990868890815528972) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3359007) (lf 9003074055346641010738) (lf 3359007) (lf 3359007))) (node (node (lf 1261038684136980488) (lf 117661971955796) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 68723839311901) (lf 909834883244310596) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 909834886801080388) (lf 7047274567) (lf 7047274567)) (lf 3342675)) (node (node (lf 1318945) (lf 12819005448) (lf 1318945) (lf 1318945)) (node (lf 1053955576127045770) (lf 90169885884424) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194349) (lf 9002893903664964468772) (lf 16175194349) (lf 16175194349)) (lf 89619862355984))) (node (node (node (lf 4630814725) (lf 7600815248872875294748) (lf 4630814725) (lf 4630814725)) (node (lf 837765199679471754) (lf 108864470155334) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804116164807) (lf 81373256548364) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056383) (lf 990900775847247920) (lf 2056383) (lf 2056383))) (node (node (lf 26939175854089) (lf 8043744278822639026216) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669479) (lf 1098983323579875366) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 846767999343362086) (lf 1827035) (lf 1827035)) (node (lf 3244331) (lf 9002920938456868274236) (lf 3244331) (lf 3244331))) (node (node (lf 51129237069837) (lf 8265006131814288850990) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564847) (lf 1004418178912763974) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 120956212019292) (lf 7315742763) (lf 7315742763)) (lf 3514795)) (node (node (lf 15101075617) (lf 115455096930312) (lf 15101075617) (lf 15101075617)) (node (lf 12322920488879339945998) (lf 882795691481792520) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329415221) (lf 1062940778772693030) (lf 68727329415221) (lf 68727329415221)) (lf 1335348))) (node (node (node (lf 13356032135) (lf 783712105391308828) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 134155385077876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733439179) (lf 801717702841729036) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248952545) (lf 1099008059235991600) (lf 17248952545) (lf 17248952545))) (node (node (lf 10134659219) (lf 11677958190) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 122609103093808) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925349) (lf 115458653700144) (lf 1925349) (lf 1925349)) (node (lf 3277117) (lf 9003002007648207601732) (lf 3277117) (lf 3277117))) (node (node (lf 121506840682637) (lf 123153624596532) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 1062960569982378058) (lf 581699) (lf 581699)) (node (lf 8389533805) (lf 846766893926055972) (lf 8389533805) (lf 8389533805)) (lf 3457393)) (node (node (lf 92370051022980) (lf 765688908842614796) (lf 92370051022980) (lf 92370051022980)) (node (lf 1974417) (lf 891806189405683720) (lf 1974417) (lf 1974417)) (node (lf 2023655) (lf 8707854085975643488294) (lf 2023655) (lf 2023655)) (lf 16107462768))) (node (node (node (lf 13624270987) (lf 100066832859176) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 891802892548751396) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 828739304229896204) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195149) (lf 9002893911361545863218) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 105565599039546) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001260109995) (lf 97863514972210) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 882806691967041592) (lf 7047258149) (lf 7047258149)) (node (lf 3211591) (lf 9003002015344788996178) (lf 3211591) (lf 3211591))) (node (node (lf 221199) (lf 954876379022393422) (lf 221199) (lf 221199)) (node (lf 12027736546106338197510) (lf 129755190755432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194319) (lf 801730900605157412) (lf 16175194319) (lf 16175194319)) (lf 3539325)) (node (node (lf 8486322021408760414342) (lf 945832893937762316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8043744303020015894674) (lf 909824986230177800) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615707) (lf 8707773023381373927466) (lf 8389615707) (lf 8389615707)) (lf 981901277938794580)))) (node (node (node (node (lf 1138823) (lf 119856431841296) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 12819005488) (lf 57728185999369) (lf 57728185999369)) (node (lf 134704470319253) (lf 120953259130888) (lf 134704470319253) (lf 134704470319253)) (node (lf 1056887) (lf 945859281344233520) (lf 1056887) (lf 1056887))) (node (node (lf 9731956875) (lf 7600923341861002149928) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864357) (lf 860288695038050342) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709890928797) (lf 9003074034455920082956) (lf 123709890928797) (lf 123709890928797)) (node (lf 3178789) (lf 891813888269008952) (lf 3178789) (lf 3178789))) (node (node (lf 3959644179) (lf 123159664394326) (lf 3959644179) (lf 3959644179)) (node (lf 105565801365660) (lf 990899676537126980) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040911047) (lf 1062957274131955780) (lf 16040911047) (lf 16040911047)) (lf 3293529)) (node (node (lf 6509830173) (lf 90166329114632) (lf 6509830173) (lf 6509830173)) (node (lf 7315480645) (lf 101165002326024) (lf 7315480645) (lf 7315480645)) (node (lf 7852679219) (lf 8707773020082839044132) (lf 7852679219) (lf 7852679219)) (lf 864780749122306076))) (node (node (node (lf 11074183301) (lf 95667980976156) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 122609103700042) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568553951382) (lf 738667307924226060) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1958111) (lf 990902974870536240) (lf 1958111) (lf 1958111))) (node (node (lf 10035244958226898321416) (lf 981877086065737768) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9076653869361651925142) (lf 882798991828877354) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695200) (lf 93468420866090) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178801) (lf 1062952873401057340) (lf 3178801) (lf 3178801))) (node (node (lf 85837127663781805736280076) (lf 963870381587218484) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241712) (lf 122608834904134) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906726091) (lf 134150351650920) (lf 15906726091) (lf 15906726091)) (lf 3309923)) (node (node (lf 352291) (lf 6980100104) (lf 352291) (lf 352291)) (node (lf 13893197967) (lf 90166933094408) (lf 13893197967) (lf 13893197967)) (node (lf 13724936101522781798484) (lf 8707664934791293583398) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 12885450816))) (node (node (node (lf 2751602697) (lf 85770228891676) (lf 2751602697) (lf 2751602697)) (node (lf 35737416622121) (lf 860280998322323492) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510733373595) (lf 909804095509233676) (lf 121510733373595) (lf 121510733373595)) (node (lf 3187075) (lf 7231970451485188653106) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 13825065012) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897448) (lf 129755190755376) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925351) (lf 134150351650864) (lf 1925351) (lf 1925351)) (node (lf 3440961) (lf 909835983359918150) (lf 3440961) (lf 3440961))) (node (node (lf 121508719730837) (lf 8855301946572114755638) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 990907373118521426) (lf 1630403) (lf 1630403)) (node (lf 131957302051044) (lf 945846087204601892) (lf 131957302051044) (lf 131957302051044)) (lf 3178869)) (node (node (lf 1368103) (lf 801717705861644300) (lf 1368103) (lf 1368103)) (node (lf 102158438020456222141603906) (lf 101158828245000) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 846770192460939306) (lf 16577781975) (lf 16577781975)) (lf 10939760692))) (node (node (node (lf 7453250302387237781643) (lf 116559507521576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878454323) (lf 945860936114782244) (lf 63225878454323) (lf 63225878454323)) (node (lf 6241869853) (lf 846753702739410956) (lf 6241869853) (lf 6241869853)) (node (lf 3457297) (lf 891810589734125618) (lf 3457297) (lf 3457297))) (node (node (lf 712727) (lf 113262583201856) (lf 712727) (lf 712727)) (node (lf 9224227824150620029082) (lf 1004411580903374904) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564549) (lf 990893083024130104) (lf 7852564549) (lf 7852564549)) (node (lf 3162443) (lf 1099008059235991656) (lf 3162443) (lf 3162443))) (node (node (lf 1319055) (lf 8043744303011894837332) (lf 1319055) (lf 1319055)) (node (lf 15503843527) (lf 134148204068959) (lf 15503843527) (lf 15503843527)) (node (lf 16040911055) (lf 828752498369429540) (lf 16040911055) (lf 16040911055)) (lf 3539327)) (node (node (lf 31338833174565) (lf 105012756545548) (lf 31338833174565) (lf 31338833174565)) (node (lf 1744981) (lf 1062947375842476040) (lf 1744981) (lf 1744981)) (node (lf 16846315707) (lf 9003074050948594499626) (lf 16846315707) (lf 16846315707)) (lf 85771570872336))))) (node (node (node (node (node (lf 155653) (lf 8264898028930557345808) (lf 155653) (lf 155653)) (node (lf 57728185999399) (lf 1062972117002059788) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327672045651) (lf 909830483788398600) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329366109) (lf 97863514603568) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86321394720901) (lf 11275305000) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089971177395601554) (lf 105014367158308) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8389402717) (lf 882782499758440460) (lf 8389402717) (lf 8389402717)) (node (lf 3408153) (lf 9002920932959310135346) (lf 3408153) (lf 3408153))) (node (node (lf 12282159239) (lf 131954281152576) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 945859282216828988) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676901) (lf 891816090245054524) (lf 15906676901) (lf 15906676901)) (lf 3440975)) (node (node (lf 1564827) (lf 1008922873085821012) (lf 1564827) (lf 1564827)) (node (lf 1622212) (lf 765688905285599240) (lf 1622212) (lf 1622212)) (node (lf 62129722695729) (lf 8117414159328276348964) (lf 62129722695729) (lf 62129722695729)) (lf 864780748316999696))) (node (node (node (lf 7158066364012550996100) (lf 8265006115321614434320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12349415588) (lf 122607493087282) (lf 12349415588) (lf 12349415588)) (node (lf 1098999269653364932) (lf 738671712144752652) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105595) (lf 909834881834975280) (lf 2105595) (lf 2105595))) (node (node (lf 13892706443) (lf 8265069178910537269288) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 1004411579695415334) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510666338460) (lf 882795696850763812) (lf 121510666338460) (lf 121510666338460)) (node (lf 3326245) (lf 8707746011679214305340) (lf 3326245) (lf 3326245))) (node (node (lf 14698127515) (lf 14630748250) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 1062957271447494724) (lf 532543) (lf 532543)) (node (lf 1621357445551800420) (lf 111060607369290) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3342685)) (node (node (lf 6509830161) (lf 122607492284424) (lf 6509830161) (lf 6509830161)) (node (lf 7315628101) (lf 134150351650824) (lf 7315628101) (lf 7315628101)) (node (lf 16443662515) (lf 1098968476817358884) (lf 16443662515) (lf 16443662515)) (lf 1008898681950502947))) (node (node (node (lf 2617319431) (lf 113260167282716) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 122610311659612) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 794711) (lf 738667311682322444) (lf 794711) (lf 794711)) (node (lf 8658067521) (lf 1062964968028782640) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805715085) (lf 102266258800686) (lf 10805715085) (lf 10805715085)) (node (lf 3825655861) (lf 1062954526829281322) (lf 3825655861) (lf 3825655861)) (node (lf 942181) (lf 1062942980480794666) (lf 942181) (lf 942181)) (node (lf 3424565) (lf 909834883848290372) (lf 3424565) (lf 3424565))) (node (node (lf 121506572230805) (lf 1008911876090232884) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197728441) (lf 1004418179181199434) (lf 141300197728441) (lf 141300197728441)) (node (lf 16846250155) (lf 7453232293481722200100) (lf 16846250155) (lf 16846250155)) (lf 3342697)) (node (node (lf 1466531) (lf 81373256474636) (lf 1466531) (lf 1466531)) (node (lf 1974479) (lf 882796790993436680) (lf 1974479) (lf 1974479)) (node (lf 16443662549) (lf 846767996390572070) (lf 16443662549) (lf 16443662549)) (lf 14228676692))) (node (node (node (lf 2885902347) (lf 8265096193911231774748) (lf 2885902347) (lf 2885902347)) (node (lf 62125695688721) (lf 860288694903832612) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675162) (lf 1098955282677366796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 9002857882564526833714) (lf 3293443) (lf 3293443))) (node (node (lf 7748434236364146507923) (lf 16107044916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 882803388063408178) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 909824991196430386) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 945866979402203210) (lf 3178821) (lf 3178821))) (node (node (lf 8117414157133615939724) (lf 1008908579434659898) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15369674949) (lf 1062972121699680338) (lf 15369674949) (lf 15369674949)) (node (lf 7584211051) (lf 6789203550022498926628) (lf 7584211051) (lf 7584211051)) (lf 3449251)) (node (node (lf 96218610196615) (lf 882782499154460684) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410953392339) (lf 115454224236552) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753999134904) (lf 9002812842170206535722) (lf 140753999134904) (lf 140753999134904)) (lf 963875884313002048)))) (node (node (node (node (lf 548875) (lf 9664102416) (lf 548875) (lf 548875)) (node (lf 57727649128485) (lf 90169886367780) (lf 57727649128485) (lf 57727649128485)) (node (lf 7852433477) (lf 1062952873400696840) (lf 7852433477) (lf 7852433477)) (node (lf 114852675792889672658419804) (lf 882806686598234160) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85771571798154) (lf 819747494782468136) (lf 85771571798154) (lf 85771571798154)) (node (lf 31339638579237) (lf 1098968476817285156) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241820701) (lf 909804097522712588) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 9003001997752602951730) (lf 3473693) (lf 3473693))) (node (node (lf 188425) (lf 123159127523406) (lf 188425) (lf 188425)) (node (lf 68723570860061) (lf 891820484734795844) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099008066820014244) (lf 103364025974844) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3162451)) (node (node (lf 1564815) (lf 1008926171620704346) (lf 1564815) (lf 1564815)) (node (lf 129207314768011) (lf 882782497342062600) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132323242032) (lf 7453367401470543560740) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 981874338628845584))) (node (node (node (lf 4630585349) (lf 92369446043676) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 107764958527556) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 846758103201841164) (lf 1761367) (lf 1761367)) (node (lf 2105535) (lf 1098986069003108400) (lf 2105535) (lf 2105535))) (node (node (lf 7600842263877932630150) (lf 8265096200508301541416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957927) (lf 122606687420454) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 1098968478964940836) (lf 778327) (lf 778327)) (node (lf 3309863) (lf 8117477222917199183932) (lf 3309863) (lf 3309863))) (node (node (lf 14698111115) (lf 819750793317351470) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 909835982755938374) (lf 1581247) (lf 1581247)) (node (lf 1621357445551800360) (lf 115458653880402) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3440993)) (node (node (lf 15100813469) (lf 108858027065352) (lf 15100813469) (lf 15100813469)) (node (lf 1495254456089526284) (lf 801730896981164040) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16846315699) (lf 846767993437683750) (lf 16846315699) (lf 16846315699)) (lf 92369916493864))) (node (node (node (lf 13355835527) (lf 123155772080156) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 129752305074271) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398278219) (lf 8707610877302113878028) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105585) (lf 1098999263142838320) (lf 2105585) (lf 2105585))) (node (node (lf 5570224147) (lf 117659421818926) (lf 5570224147) (lf 5570224147)) (node (lf 4362543157) (lf 103360468844592) (lf 4362543157) (lf 4362543157)) (node (lf 942187) (lf 107762072191024) (lf 942187) (lf 942187)) (node (lf 3359035) (lf 9002956971651933814852) (lf 3359035) (lf 3359035))) (node (node (lf 88521223348365) (lf 116556554731572) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231151776) (lf 111057654505546) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8389501035) (lf 8707628904894762926116) (lf 8389501035) (lf 8389501035)) (lf 3375473)) (node (node (lf 88255274414891845003001860) (lf 1004392886252634124) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16174932113) (lf 1062940778772611080) (lf 16174932113) (lf 16174932113)) (node (lf 7986896983) (lf 891803992664358950) (lf 7986896983) (lf 7986896983)) (lf 15033720928))) (node (node (node (lf 11476770955) (lf 1008892086760243228) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446929) (lf 882810541331480612) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332555817045) (lf 8707664920497642422284) (lf 53332555817045) (lf 53332555817045)) (node (lf 3211529) (lf 8117450195821876772914) (lf 3211529) (lf 3211529))) (node (node (lf 954848892909928580) (lf 117659958689846) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393259) (lf 1004411580500721714) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315726437) (lf 1062947378527305778) (lf 7315726437) (lf 7315726437)) (node (lf 3293509) (lf 1098989367538286666) (lf 3293509) (lf 3293509))) (node (node (lf 270351) (lf 8265105220901695832128) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 122610311299164) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 7453286336677250744356) (lf 7449731119) (lf 7449731119)) (lf 3391869)) (node (node (lf 6715398561535624495238) (lf 909832137485139980) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410819158163) (lf 134148203610120) (lf 120410819158163) (lf 120410819158163)) (node (lf 17181868216) (lf 882798992432857130) (lf 17181868216) (lf 17181868216)) (lf 954876381639639118)))) (node (node (node (node (lf 1138821) (lf 113259361976336) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 122606687780902) (lf 31339370061833) (lf 31339370061833)) (node (lf 121510330785941) (lf 108858631045128) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852565098911132447113276) (lf 882808885621522480) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3154255887) (lf 981877083783725096) (lf 3154255887) (lf 3154255887)) (node (lf 64324987412517) (lf 122606686961702) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709890978005) (lf 8707854071681992327180) (lf 123709890978005) (lf 123709890978005)) (node (lf 3408159) (lf 846777891995222072) (lf 3408159) (lf 3408159))) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 1004413780731969604) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274535) (lf 945863683820109892) (lf 7047274535) (lf 7047274535)) (lf 3178841)) (node (node (lf 270365) (lf 9932890120) (lf 270365) (lf 270365)) (node (lf 1053962173196812426) (lf 91269397528584) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248952557) (lf 891802893152731172) (lf 17248952557) (lf 17248952557)) (lf 10940022812))) (node (node (node (lf 10000375941) (lf 8264898035527627112476) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064422562) (lf 108861584040006) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 118211661586583) (lf 1062930885316018188) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023663) (lf 108858631045168) (lf 2023663) (lf 2023663))) (node (node (lf 18143082815497) (lf 8265105207707556298792) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669463) (lf 1099000915765919782) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827031) (lf 91269398069286) (lf 1827031) (lf 1827031)) (node (lf 3326251) (lf 990895279094595644) (lf 3326251) (lf 3326251))) (node (node (lf 51131384569869) (lf 8265096203806836424750) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 990900776048754758) (lf 1581121) (lf 1581121)) (node (lf 7181262891) (lf 1062970468271489116) (lf 7181262891) (lf 7181262891)) (lf 3539297)) (node (node (lf 1335331) (lf 122609640030216) (lf 1335331) (lf 1335331)) (node (lf 12322920488879339913230) (lf 891802890870751240) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 64329148440629) (lf 1098969576328527910) (lf 64329148440629) (lf 64329148440629)) (lf 12215148598))) (node (node (node (lf 891803995751956615) (lf 837755296490618908) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1071961176664260750) (lf 860278799299035172) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003542139091) (lf 828739301008605196) (lf 138003542139091) (lf 138003542139091)) (node (lf 17248952513) (lf 6936804531906789441586) (lf 17248952513) (lf 17248952513))) (node (node (lf 10403094675) (lf 12214255668) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 122610311200816) (lf 12953526455) (lf 12953526455)) (node (lf 1990885) (lf 120956211920944) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1062957271447568452) (lf 3350935) (lf 3350935))) (node (node (lf 121508719763613) (lf 7822257256844736544822) (lf 121508719763613) (lf 121508719763613)) (node (lf 614467) (lf 1062972121162809418) (lf 614467) (lf 614467)) (node (lf 13429788193594314408036) (lf 882795691481890852) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3482023)) (node (node (lf 125355601207458) (lf 105012756086796) (lf 125355601207458) (lf 125355601207458)) (node (lf 131956429406352) (lf 93465468026888) (lf 131956429406352) (lf 131956429406352)) (node (lf 2023639) (lf 1062940778773151782) (lf 2023639) (lf 2023639)) (lf 16107044931))) (node (node (node (lf 11476885643) (lf 102265856147496) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 1004411579561197604) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725718605909) (lf 7231970430594467725324) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293453) (lf 7453376416366379712562) (lf 3293453) (lf 3293453))) (node (node (lf 116558702747780) (lf 116560715481146) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001260044443) (lf 1062947375842844722) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852630117) (lf 891813891221798968) (lf 7852630117) (lf 7852630117)) (node (lf 3260743) (lf 1062964968028962898) (lf 3260743) (lf 3260743))) (node (node (lf 86441664369572614215221262) (lf 8043744299713359953998) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 129749620686943) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194287) (lf 8707664933691781955620) (lf 16175194287) (lf 16175194287)) (lf 3359103)) (node (node (lf 8486322024707295297670) (lf 1004418175020449804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929188018558074372242) (lf 945853783786012680) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389615675) (lf 8707809052178392956970) (lf 8389615675) (lf 8389615675)) (lf 116559172304980)))) (node (node (node (node (lf 1204359) (lf 123154966773776) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 14966489136) (lf 101716168335525) (lf 101716168335525)) (node (lf 134705007206597) (lf 1062970465587003400) (lf 134705007206597) (lf 134705007206597)) (node (lf 1056879) (lf 990895278289027120) (lf 1056879) (lf 1056879))) (node (node (lf 9731956871) (lf 7896071247040891846696) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299813) (lf 1004403883113906214) (lf 64325524299813) (lf 64325524299813)) (node (lf 123160135155924) (lf 90169885982756) (lf 123160135155924) (lf 123160135155924)) (node (lf 3195173) (lf 8117513249515194957880) (lf 3195173) (lf 3195173))) (node (node (lf 6107389979) (lf 131955757547606) (lf 6107389979) (lf 6107389979)) (node (lf 12886450362) (lf 1004423676336767044) (lf 12886450362) (lf 12886450362)) (node (lf 16040911015) (lf 1098986071150985284) (lf 16040911015) (lf 16040911015)) (lf 3391835)) (node (node (lf 270353) (lf 122606552645640) (lf 270353) (lf 270353)) (node (lf 5033730061) (lf 103364025614344) (lf 5033730061) (lf 5033730061)) (node (lf 7718199347) (lf 9002956954059747770404) (lf 7718199347) (lf 7718199347)) (lf 89620667662364))) (node (node (node (lf 13221666949) (lf 10469408796) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 115461539922002) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 6936714439023520940044) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1958079) (lf 111057654333488) (lf 1958079) (lf 1958079))) (node (node (lf 10035244966473436872716) (lf 8855446054063609479208) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 9076653869361651826838) (lf 909820589593149482) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821469) (lf 801734202092830762) (lf 17248821469) (lf 17248821469)) (node (lf 3211569) (lf 1098981670956892220) (lf 3211569) (lf 3211569))) (node (node (lf 10478164998020038606860) (lf 1008906378532012084) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 96718788228421268288241696) (lf 1062958370959122502) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726059) (lf 1099008061383540844) (lf 15906726059) (lf 15906726059)) (lf 3178857)) (node (node (lf 417827) (lf 129749620613128) (lf 417827) (lf 417827)) (node (lf 16040714439) (lf 1062939679260966920) (lf 16040714439) (lf 16040714439)) (node (lf 13724936101522781667380) (lf 9002812839971183280166) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 13087801408))) (node (node (node (lf 9740061023700435124228) (lf 7084387479601361141788) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941189333009) (lf 105014366699556) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003407855819) (lf 945832893065068556) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195139) (lf 7453331380370105925682) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 14227767348) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 134153237332016) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 828760197903614002) (lf 1990887) (lf 1990887)) (node (lf 3473729) (lf 945864780378947654) (lf 3473729) (lf 3473729))) (node (node (lf 121508719730829) (lf 864791192335286326) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663171) (lf 1004423677276291154) (lf 1663171) (lf 1663171)) (node (lf 16108069098) (lf 990882084149395492) (lf 16108069098) (lf 16108069098)) (lf 3277173)) (node (node (lf 30239724216359) (lf 860290892316508172) (lf 30239724216359) (lf 30239724216359)) (node (lf 102157552558725185994768402) (lf 103358119936008) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 1062942977795948586) (lf 16577650871) (lf 16577650871)) (lf 864791194952532022))) (node (node (node (lf 1155085) (lf 117659019165736) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 945846088077295652) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725718605853) (lf 8707709956493916209164) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490065) (lf 9002902918560800620594) (lf 3490065) (lf 3490065))) (node (node (lf 5838659603) (lf 116561118134336) (lf 5838659603) (lf 5838659603)) (node (lf 9224227824150619963546) (lf 882810542942093372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564517) (lf 101165002719288) (lf 7852564517) (lf 7852564517)) (lf 3342667)) (node (node (lf 1564833) (lf 8265105231896812109908) (lf 1564833) (lf 1564833)) (node (lf 15503909063) (lf 1099008059235991647) (lf 15503909063) (lf 15503909063)) (node (lf 16040911023) (lf 8707691955289546227748) (lf 16040911023) (lf 16040911023)) (lf 10939924496)) (node (node (lf 22542605918217) (lf 76972794044428) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241820755) (lf 1098976173398310920) (lf 6241820755) (lf 6241820755)) (node (lf 16846250203) (lf 846774590507466800) (lf 16846250203) (lf 16846250203)) (lf 7084252365015470014480))))) (node (node (node (node (node (lf 90119) (lf 8855193839290336739344) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 1098955282677751820) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327135158341) (lf 945859281344233480) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329366077) (lf 1062947375842476080) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 702640716170477700) (lf 783718697629237288) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089973376418857106) (lf 90166933577764) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510321693) (lf 8707745985290935238668) (lf 6510321693) (lf 6510321693)) (node (lf 3424537) (lf 8117513246216660074546) (lf 3424537) (lf 3424537))) (node (node (lf 14429642887) (lf 12885917760) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 105015977771068) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 909830488754569276) (lf 16443547845) (lf 16443547845)) (lf 3457359)) (node (node (lf 1826971) (lf 8265123247394833252438) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 76969035268104) (lf 1663051) (lf 1663051)) (node (lf 70926084153393) (lf 846766896878944292) (lf 70926084153393) (lf 70926084153393)) (lf 927831143100301328))) (node (node (node (lf 1089541) (lf 7896161305839299887120) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 101165002645560) (lf 1400875) (lf 1400875)) (node (lf 1098999269653364884) (lf 81373256089612) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105591) (lf 990899676335603760) (lf 2105591) (lf 2105591))) (node (node (lf 11745222791) (lf 927833890537193512) (lf 11745222791) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 1004413778718703654) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123160135106716) (lf 891802896105521188) (lf 123160135106716) (lf 123160135106716)) (node (lf 3162407) (lf 9002893916859104002108) (lf 3162407) (lf 3162407))) (node (node (lf 12550627475) (lf 131956428636256) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 1062972120760156228) (lf 516155) (lf 516155)) (node (lf 13282160193960349040680) (lf 1062960572666839114) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3318163)) (node (node (lf 6510092321) (lf 105015977410568) (lf 6510092321) (lf 6510092321)) (node (lf 6241689613) (lf 747687700647411720) (lf 6241689613) (lf 6241689613)) (node (lf 16577880275) (lf 9003074047650059616292) (lf 16577880275) (lf 16577880275)) (lf 1008898686447255592))) (node (node (node (lf 4764803079) (lf 116558702215196) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122137102) (lf 12819005544) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 794709) (lf 8707601870102859120652) (lf 794709) (lf 794709)) (node (lf 8657969249) (lf 1098993765584617520) (lf 8657969249) (lf 8657969249))) (node (node (lf 87970662170764) (lf 105564793733166) (lf 87970662170764) (lf 87970662170764)) (node (lf 35737953558569) (lf 105015306240048) (lf 35737953558569) (lf 35737953558569)) (node (lf 876647) (lf 97866467393584) (lf 876647) (lf 876647)) (node (lf 3359031) (lf 8707773037675025088580) (lf 3359031) (lf 3359031))) (node (node (lf 103914386186381) (lf 1080969471201902644) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194305118368) (lf 990902975072010314) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15772246187) (lf 8117315080136474017828) (lf 15772246187) (lf 15772246187)) (lf 3178861)) (node (node (lf 1351717) (lf 122605479755788) (lf 1351717) (lf 1351717)) (node (lf 1695889) (lf 909818389160312840) (lf 1695889) (lf 1695889)) (node (lf 16443547861) (lf 8707709970787567370278) (lf 16443547861) (lf 16443547861)) (lf 14362632278))) (node (node (node (lf 5033517067) (lf 954848891231698972) (lf 5033517067) (lf 5033517067)) (node (lf 35737416572945) (lf 828752497765449764) (lf 35737416572945) (lf 35737416572945)) (node (lf 9224371956933029609626) (lf 6936777489418304241676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 7305793456577180106802) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 1015860) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399648923) (lf 882810542271004722) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990819) (lf 945853788215459890) (lf 1990819) (lf 1990819)) (node (lf 3195205) (lf 990902975675990090) (lf 3195205) (lf 3195205))) (node (node (lf 8117414155484147122316) (lf 7896161332227578953792) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14295801989) (lf 1098993765584724050) (lf 14295801989) (lf 14295801989)) (node (lf 7584211047) (lf 6936777502612443775012) (lf 7584211047) (lf 7584211047)) (lf 3187075)) (node (node (lf 127005338443943) (lf 1004410478438940684) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605092925651) (lf 120952453464072) (lf 133605092925651) (lf 133605092925651)) (node (lf 140753999134904) (lf 8117414162626811232298) (lf 140753999134904) (lf 140753999134904)) (lf 1008911880586788928)))) (node (node (node (node (lf 286739) (lf 100065222246416) (lf 286739) (lf 286739)) (node (lf 31338833158153) (lf 122606553563172) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045637) (lf 1098981670956531720) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852675792889672658419772) (lf 990893079265738800) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85771370446980) (lf 837761893560385576) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325255864371) (lf 1099000915631702052) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718556701) (lf 8707773006888699510796) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490077) (lf 1062947375842918450) (lf 3490077) (lf 3490077))) (node (node (lf 270345) (lf 131955220676686) (lf 270345) (lf 270345)) (node (lf 35738221977629) (lf 1004411581708681284) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 1062952876085444668) (lf 1892455) (lf 1892455)) (lf 3195219)) (node (node (lf 1826959) (lf 76972189384712) (lf 1826959) (lf 1826959)) (node (lf 1053962173398212802) (lf 76972793364488) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323209264) (lf 882795693897973796) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 1008895936393117712))) (node (node (node (lf 2483134469) (lf 756690502795198492) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649227) (lf 107762072412228) (lf 102816082649227) (lf 102816082649227)) (node (lf 5839151175) (lf 882786900220870668) (lf 5839151175) (lf 5839151175)) (node (lf 2056439) (lf 909835981346619440) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 8855392010868080934952) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 1062954526560845862) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 91269397610534) (lf 778319) (lf 778319)) (node (lf 3162411) (lf 909830485801779260) (lf 3162411) (lf 3162411))) (node (node (lf 14698373275) (lf 837765192095268910) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 1004413780866187334) (lf 1564859) (lf 1564859)) (node (lf 1621357445551783976) (lf 1062964970713350226) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3473761)) (node (node (lf 12953329809) (lf 122608834625544) (lf 12953329809) (lf 12953329809)) (node (lf 1495254456089477132) (lf 828752495148040200) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16309182643) (lf 882796790993518630) (lf 16309182643) (lf 16309182643)) (lf 11678277678))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 129757338566764) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357961242) (lf 765688909446594572) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105569) (lf 129749620686896) (lf 2105569) (lf 2105569))) (node (node (lf 5570453523) (lf 123156980039726) (lf 5570453523) (lf 5570453523)) (node (lf 3825639465) (lf 107764957872176) (lf 3825639465) (lf 3825639465)) (node (lf 106994141370981130044981282) (lf 108861583835184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440955) (lf 990899677141106756) (lf 3440955) (lf 3440955))) (node (node (lf 103914654638229) (lf 117656066375732) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620231119008) (lf 122609103339594) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68727060930661) (lf 801730896981262372) (lf 68727060930661) (lf 68727060930661)) (lf 3408241)) (node (node (lf 10773348927598900822020) (lf 1004393985764278284) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1974497) (lf 1098969576328445960) (lf 1974497) (lf 1974497)) (node (lf 7986667575) (lf 8707773021182350671910) (lf 7986667575) (lf 7986667575)) (lf 15033983072))) (node (node (node (lf 13624254603) (lf 95668786282536) (lf 13624254603) (lf 13624254603)) (node (lf 11215908654132681310224) (lf 882795693293994020) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510321755) (lf 9002812825677532119052) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 882803390479368242) (lf 3293449) (lf 3293449))) (node (node (lf 116558702747794) (lf 123157516910646) (lf 116558702747794) (lf 116558702747794)) (node (lf 138001394393243) (lf 909824987639660594) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852597349) (lf 1098976175546335282) (lf 7852597349) (lf 7852597349)) (node (lf 3342661) (lf 9003074068540780544074) (lf 3342661) (lf 3342661))) (node (node (lf 778273) (lf 1080969472007602240) (lf 778273) (lf 778273)) (node (lf 12027736550504854511682) (lf 1062970465587028060) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194347) (lf 7748434241857140441124) (lf 16175194347) (lf 16175194347)) (lf 3416479)) (node (node (lf 8486322024707362447522) (lf 909804096918732812) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410953375891) (lf 882803388063301640) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056315) (lf 8707746001783609655338) (lf 2056315) (lf 2056315)) (lf 1008919577168183374)))) (node (node (node (node (lf 1204357) (lf 116557896908816) (lf 1204357) (lf 1204357)) (node (lf 57728186064937) (lf 105014770171946) (lf 57728186064937) (lf 57728186064937)) (node (lf 134704470319301) (lf 111057654333448) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792886373586534460) (lf 891816085010481200) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5301739535) (lf 1008898681950601256) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286629) (lf 860285396503117862) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709890977949) (lf 1062926485121990668) (lf 123709890977949) (lf 123709890977949)) (node (lf 3490079) (lf 8707709980683172020280) (lf 3490079) (lf 3490079))) (node (node (lf 3959660571) (lf 131955623329876) (lf 3959660571) (lf 3959660571)) (node (lf 11658900736126696718364) (lf 945863680263340100) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7449927751) (lf 990899680093896772) (lf 7449927751) (lf 7449927751)) (lf 3211609)) (node (node (lf 2214830097) (lf 14966489096) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 9932505096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541484) (lf 8707755005684329529380) (lf 140753663541484) (lf 140753663541484)) (lf 10469531676))) (node (node (node (lf 11074117765) (lf 8855193845887406506012) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981793255562) (lf 122608835264582) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1108007568553951430) (lf 1098959682335047692) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023647) (lf 1062958370958917680) (lf 2023647) (lf 2023647))) (node (node (lf 26939175837705) (lf 963862687556223016) (lf 26939175837705) (lf 26939175837705)) (node (lf 100617327796375) (lf 860290894329774122) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827023) (lf 1062940781457539110) (lf 1827023) (lf 1827023)) (node (lf 3359023) (lf 8707854098070271393852) (lf 3359023) (lf 3359023))) (node (node (lf 10478164982626875817996) (lf 1008901982364893230) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738222010417) (lf 1004423676470984774) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040960235) (lf 1098999265290518620) (lf 16040960235) (lf 16040960235)) (lf 3162467)) (node (node (lf 303139) (lf 120952655151112) (lf 303139) (lf 303139)) (node (lf 13893198023) (lf 909817289648668680) (lf 13893198023) (lf 13893198023)) (node (lf 68727329300533) (lf 6936777503711955402790) (lf 68727329300533) (lf 68727329300533)) (lf 12483584058))) (node (node (node (lf 1140924423) (lf 864776894657495068) (lf 1140924423) (lf 1140924423)) (node (lf 1071961176664227982) (lf 747687704472633380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733439131) (lf 882782497342357516) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248821441) (lf 7231952437086679138354) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013707411) (lf 12482723892) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 12818645040) (lf 12416639145) (lf 12416639145)) (node (lf 1876163) (lf 9932963888) (lf 1876163) (lf 1876163)) (node (lf 3375425) (lf 1098986069003403332) (lf 3375425) (lf 3375425))) (node (node (lf 103914386137229) (lf 7896071254737473241142) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 1098989367538212938) (lf 680003) (lf 680003)) (node (lf 131957302051044) (lf 891802890870849572) (lf 131957302051044) (lf 131957302051044)) (lf 3506545)) (node (node (lf 1026913085091496068) (lf 122604942131212) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1728595) (lf 1062942977795899400) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 1098969576328986662) (lf 2023607) (lf 2023607)) (lf 16107724912))) (node (node (node (lf 13624369291) (lf 105564391079976) (lf 13624369291) (lf 13624369291)) (node (lf 63225610018867) (lf 909817291058266148) (lf 63225610018867) (lf 63225610018867)) (node (lf 51133398294557) (lf 7453331359479384997900) (lf 51133398294557) (lf 51133398294557)) (node (lf 3375377) (lf 7748524321546269409330) (lf 3375377) (lf 3375377))) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (node (lf 7010609527555859234970) (lf 1098983324385181746) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693637) (lf 909828289731313720) (lf 7315693637) (lf 7315693637)) (node (lf 3293511) (lf 1062970465587101788) (lf 3293511) (lf 3293511))) (node (node (lf 1319067) (lf 8265105228598277226574) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 129757338239080) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943823) (lf 9002812838871671652388) (lf 16040943823) (lf 16040943823)) (lf 3383707)) (node (node (lf 1384489) (lf 990868890211549196) (lf 1384489) (lf 1384489)) (node (lf 8929206032956583854226) (lf 990889780730806280) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255135803) (lf 8707854088174666743850) (lf 8255135803) (lf 8255135803)) (lf 123156242071648)))) (node (node (node (node (lf 1204363) (lf 131951059927056) (lf 1204363) (lf 1204363)) (node (lf 101166412513444) (lf 97866467500082) (lf 101166412513444) (lf 101166412513444)) (node (lf 121510330671253) (lf 129749620686856) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007735) (lf 103361072824368) (lf 1007735) (lf 1007735))) (node (node (lf 11745239183) (lf 8265006128515753967656) (lf 11745239183) (lf 11745239183)) (node (lf 11363716799950966136882) (lf 860290894061338662) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1008927827197329564) (lf 801730903557947428) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3227941) (lf 7453367414664683094076) (lf 3227941) (lf 3227941))) (node (node (lf 10537361555) (lf 14362312790) (lf 10537361555) (lf 10537361555)) (node (lf 105565801365660) (lf 107759119622212) (lf 105565801365660) (lf 105565801365660)) (node (lf 16577781959) (lf 108861584113734) (lf 16577781959) (lf 16577781959)) (lf 3490139)) (node (node (lf 532513) (lf 122606686879752) (lf 532513) (lf 532513)) (node (lf 7315628107) (lf 107762072190984) (lf 7315628107) (lf 7315628107)) (node (lf 16577896691) (lf 990882084955062308) (lf 16577896691) (lf 16577896691)) (lf 11275624488))) (node (node (node (lf 13221798021) (lf 100066027552796) (lf 13221798021) (lf 13221798021)) (node (lf 26941189349415) (lf 115458653806674) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798001593970114710) (lf 7231862344203410636812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445859000902036996286) (lf 1062960569982206000) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10035244966473436872712) (lf 1008898683830009896) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 9076653868811560468630) (lf 1004413778987139114) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304993) (lf 828755799857102890) (lf 15101304993) (lf 15101304993)) (node (lf 3244337) (lf 9003074060844199149628) (lf 3244337) (lf 3244337))) (node (node (lf 10478164998020239958028) (lf 1080963973643681844) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 96718788228421268288176160) (lf 1062972120894373958) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943819) (lf 747687701318516772) (lf 16040943819) (lf 16040943819)) (lf 3211625)) (node (node (lf 1351843) (lf 134148203995144) (lf 1351843) (lf 1351843)) (node (lf 13893165199) (lf 1098968476816801800) (lf 13893165199) (lf 13893165199)) (node (lf 13724904574675183108148) (lf 7231970444888118886438) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 13825761358))) (node (node (node (lf 1138699) (lf 837755300919853084) (lf 1138699) (lf 1138699)) (node (lf 62125695688745) (lf 860285396368900132) (lf 62125695688745) (lf 62125695688745)) (node (lf 138003407790235) (lf 990868890009862156) (lf 138003407790235) (lf 138003407790235)) (node (lf 3219847) (lf 8117414167024857743410) (lf 3219847) (lf 3219847))) (node (node (lf 12013756563) (lf 14362001460) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 134148203995184) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 846774596413128754) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 990900776652734534) (lf 3506497) (lf 3506497))) (node (node (lf 6936696433977169445004) (lf 864793391358541882) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1728707) (lf 115455701016658) (lf 1728707) (lf 1728707)) (node (lf 15906717924) (lf 90166933192740) (lf 15906717924) (lf 15906717924)) (lf 3309941)) (node (node (lf 88859811084653856798556166) (lf 846753702135431180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438002440724053245970) (lf 107756703318024) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896633) (lf 1098971775351783466) (lf 16577896633) (lf 16577896633)) (lf 1008906383028650038))) (node (node (node (lf 1946296333) (lf 119858042454056) (lf 1946296333) (lf 1946296333)) (node (lf 133603213631667) (lf 990896932388569124) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510321749) (lf 9002857861673805905932) (lf 6510321749) (lf 6510321749)) (node (lf 3522833) (lf 8117477217419641045042) (lf 3522833) (lf 3522833))) (node (node (lf 5838921751) (lf 117660629778496) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 882808887433527356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778560549) (lf 1062950677062189112) (lf 6778560549) (lf 6778560549)) (lf 3391821)) (node (node (lf 1826977) (lf 963886876812034132) (lf 1826977) (lf 1826977)) (node (lf 14430036103) (lf 81373255794696) (lf 14430036103) (lf 14430036103)) (node (lf 16040714415) (lf 9002839860469435924516) (lf 16040714415) (lf 16040714415)) (lf 13087408144)) (node (node (lf 57727112241189) (lf 122604942589964) (lf 57727112241189) (lf 57727112241189)) (node (lf 5704933445) (lf 101162049536008) (lf 5704933445) (lf 5704933445)) (node (lf 16846250171) (lf 882803388063301680) (lf 16846250171) (lf 16846250171)) (lf 92368640737296))))) (node (node (node (node (node (lf 155655) (lf 756683910557270032) (lf 155655) (lf 155655)) (node (lf 31339370061861) (lf 1099000914021089292) (lf 31339370061861) (lf 31339370061861)) (node (lf 6241820741) (lf 990895278289027080) (lf 6241820741) (lf 6241820741)) (node (lf 68727329235005) (lf 1098976173398310960) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 702640716170477700) (lf 7822203205952626606120) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 1062939679261450276) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057693) (lf 891789699013197836) (lf 68725987057693) (lf 68725987057693)) (node (lf 3473689) (lf 945853785262669874) (lf 3473689) (lf 3473689))) (node (node (lf 14429905047) (lf 116562057658446) (lf 14429905047) (lf 14429905047)) (node (lf 33539064504349) (lf 103361073111100) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443547813) (lf 945859285773598780) (lf 16443547813) (lf 16443547813)) (lf 3490127)) (node (node (lf 1237135) (lf 981902374833176662) (lf 1237135) (lf 1237135)) (node (lf 6107553867) (lf 801717702841434120) (lf 6107553867) (lf 6107553867)) (node (lf 13577380161132323242088) (lf 8707709969688055742500) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 954852740864573456))) (node (node (node (lf 872488965) (lf 954842294161932304) (lf 872488965) (lf 872488965)) (node (lf 10994520702000933650442) (lf 105015978131516) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1098995421161226388) (lf 801722106928054284) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105583) (lf 107759119401008) (lf 2105583) (lf 2105583))) (node (node (lf 13892706439) (lf 7896161319033439420456) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 1004418176765280294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 90169886441508) (lf 794719) (lf 794719)) (node (lf 3211559) (lf 8117459208518689669180) (lf 3211559) (lf 3211559))) (node (node (lf 14698111123) (lf 15033401440) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 1098986074036666436) (lf 516151) (lf 516151)) (node (lf 13282160193960349040680) (lf 1098989369685868618) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375457)) (node (node (lf 10805813393) (lf 107758515421192) (lf 10805813393) (lf 10805813393)) (node (lf 7315431437) (lf 765702099425329160) (lf 7315431437) (lf 7315431437)) (node (lf 16577880243) (lf 6936741474914936373286) (lf 16577880243) (lf 16577880243)) (lf 1008898681950724136))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 9932963935) (lf 96218744414351) (lf 96218744414351)) (node (lf 189122443133012) (lf 747674507178983436) (lf 189122443133012) (lf 189122443133012)) (node (lf 8657969217) (lf 120953259130928) (lf 8657969217) (lf 8657969217))) (node (node (lf 1204243) (lf 113261375242286) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 105015708942384) (lf 4362543159) (lf 4362543159)) (node (lf 942183) (lf 101165002326064) (lf 942183) (lf 942183)) (node (lf 3424567) (lf 8117513256112264724548) (lf 3424567) (lf 3424567))) (node (node (lf 121506572230797) (lf 963886874261880884) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231151800) (lf 1004423676739420234) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941613) (lf 747687705076613156) (lf 1941613) (lf 1941613)) (lf 3244397)) (node (node (lf 10773348927599102173218) (lf 860277698176778252) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 16175079631) (lf 990883183660941320) (lf 16175079631) (lf 16175079631)) (node (lf 134706416615636) (lf 882796793409601574) (lf 134706416615636) (lf 134706416615636)) (lf 14362894422))) (node (node (node (lf 9597722763) (lf 8265123215508996046876) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446953) (lf 860290893927120932) (lf 62126769446953) (lf 62126769446953)) (node (lf 9224371956382669815962) (lf 7453286323483111211020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326211) (lf 7453367409167124955186) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670533) (lf 105565330604086) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001394393267) (lf 882803389875388466) (lf 138001394393267) (lf 138001394393267)) (node (lf 8929278100447367282850) (lf 990889784489246770) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227973) (lf 8707854105766852788298) (lf 3227973) (lf 3227973))) (node (node (lf 8117414157133615890572) (lf 8855392024062220468288) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15369543813) (lf 120959097700444) (lf 15369543813) (lf 15369543813)) (node (lf 7584211023) (lf 7231925407792333471780) (lf 7584211023) (lf 7584211023)) (lf 3219847)) (node (node (lf 127005875314855) (lf 891789698409218060) (lf 127005875314855) (lf 127005875314855)) (node (lf 118211795902611) (lf 6979715080) (lf 118211795902611) (lf 118211795902611)) (node (lf 16510779576) (lf 846770195413827626) (lf 16510779576) (lf 16510779576)) (lf 1080969474624847936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102264245534736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 105014501736486) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510330785989) (lf 107759119400968) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672658288700) (lf 101162049536048) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85771571798148) (lf 864783491727261736) (lf 85771571798148) (lf 85771571798148)) (node (lf 33538661834789) (lf 860280998456541222) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389369885) (lf 945832894541742092) (lf 8389369885) (lf 8389369885)) (node (lf 3522845) (lf 1098976173398753330) (lf 3522845) (lf 3522845))) (node (node (lf 466953) (lf 13825441870) (lf 466953) (lf 466953)) (node (lf 68723839311925) (lf 909834889686761540) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986815079) (lf 1098981673104474172) (lf 7986815079) (lf 7986815079)) (lf 3277139)) (node (node (lf 8191210140627507527822) (lf 122604941836296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 981897982089117834) (lf 1062926485121237000) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132188991536) (lf 8707745998485074772004) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 1080953530431176720))) (node (node (node (lf 4630618117) (lf 7084306414808068325404) (lf 4630618117) (lf 4630618117)) (node (lf 129205167055019) (lf 122608701046852) (lf 129205167055019) (lf 129205167055019)) (node (lf 7986667591) (lf 909808497985142796) (lf 7986667591) (lf 7986667591)) (node (lf 2056431) (lf 945864778902454320) (lf 2056431) (lf 2056431))) (node (node (lf 9346855575561) (lf 954855488301465640) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 1062972118746890278) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 801732003069575206) (lf 1843423) (lf 1843423)) (node (lf 3195179) (lf 8707773033276978577468) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 1008901980485484590) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 945864779774967878) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 1098993767732379730) (lf 7315742795) (lf 7315742795)) (lf 3490145)) (node (node (lf 15100813457) (lf 122609103093768) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 846766893925957640) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 91266444820518) (lf 2007157) (lf 2007157)) (lf 13087653934))) (node (node (node (lf 13355901063) (lf 10469998620) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 134153237594228) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357895706) (lf 8707628891700623392780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105537) (lf 134148204068912) (lf 2105537) (lf 2105537))) (node (node (lf 10109185075051814371347) (lf 131953073193006) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 4362543145) (lf 122608834625584) (lf 4362543145) (lf 4362543145)) (node (lf 1892581) (lf 111060607123504) (lf 1892581) (lf 1892581)) (node (lf 3506491) (lf 8707854102468317904964) (lf 3506491) (lf 3506491))) (node (node (lf 103914654638221) (lf 1080987063388209204) (lf 103914654638221) (lf 103914654638221)) (node (lf 565315) (lf 1062960575552520266) (lf 565315) (lf 565315)) (node (lf 7584194661) (lf 828752495148138532) (lf 7584194661) (lf 7584194661)) (lf 3441009)) (node (node (lf 125905424130181) (lf 860280996711710732) (lf 125905424130181) (lf 125905424130181)) (node (lf 1843345) (lf 882798990016725000) (lf 1843345) (lf 1843345)) (node (lf 2023667) (lf 990883184466690086) (lf 2023667) (lf 2023667)) (lf 16107044899))) (node (node (node (lf 11476787339) (lf 11274715176) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 1004410480049553444) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 68725987057755) (lf 6936804511016068513804) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326217) (lf 8707746006181656166450) (lf 3326217) (lf 3326217))) (node (node (lf 116558232961156) (lf 131953610063926) (lf 116558232961156) (lf 116558232961156)) (node (lf 102816351084699) (lf 105015306682418) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 846777894948012088) (lf 7047258181) (lf 7047258181)) (node (lf 3162439) (lf 990907373722501202) (lf 3162439) (lf 3162439))) (node (node (lf 221207) (lf 8265096221399022469198) (lf 221207) (lf 221207)) (node (lf 12027664488512300269574) (lf 1098999263142862940) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194343) (lf 8117369123332002562084) (lf 16175194343) (lf 16175194343)) (lf 3506557)) (node (node (lf 8486285992611741450374) (lf 1004413776973873164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929206034056162730178) (lf 891810587452260360) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389615731) (lf 909820590197129258) (lf 8389615731) (lf 8389615731)) (lf 113260637421646)))) (node (node (node (node (lf 1335429) (lf 117657408552976) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 122606956216362) (lf 57727649128457) (lf 57727649128457)) (node (lf 117112149942421) (lf 1062960569982205960) (lf 117112149942421) (lf 117112149942421)) (node (lf 1056891) (lf 909830483788398640) (lf 1056891) (lf 1056891))) (node (node (lf 5301985295) (lf 7822257249148155150376) (lf 5301985295) (lf 5301985295)) (node (lf 64325524332597) (lf 1004400584578973734) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733455517) (lf 1098955282677825548) (lf 121510733455517) (lf 121510733455517)) (node (lf 3522847) (lf 9002857885863061717048) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 14228095060) (lf 6107144219) (lf 6107144219)) (node (lf 106115557187741) (lf 1004418178778546244) (lf 106115557187741) (lf 106115557187741)) (node (lf 6912794663) (lf 107762072485956) (lf 6912794663) (lf 6912794663)) (lf 3277145)) (node (node (lf 4362346525) (lf 105014366601224) (lf 4362346525) (lf 4362346525)) (node (lf 6241738821) (lf 97866467393544) (lf 6241738821) (lf 6241738821)) (node (lf 7852679251) (lf 909817291662245924) (lf 7852679251) (lf 7852679251)) (lf 89620667072540))) (node (node (node (lf 13221601413) (lf 756690507627036700) (lf 13221601413) (lf 13221601413)) (node (lf 1053944578863022218) (lf 111060607295562) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 999917328870719638) (lf 6125057699778824273932) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023615) (lf 1098987168514752560) (lf 2023615) (lf 2023615))) (node (node (lf 10035172900632860393480) (lf 8265123222106065813544) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 882810541734133802) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 1098969578476568614) (lf 1843297) (lf 1843297)) (node (lf 3506479) (lf 9003002003250161090620) (lf 3506479) (lf 3506479))) (node (node (lf 10478164998020239958042) (lf 864791188308672564) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 96716463925156082222497824) (lf 108858631249990) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16846266603) (lf 129752305074280) (lf 16846266603) (lf 16846266603)) (lf 3195235)) (node (node (lf 319523) (lf 122610311200776) (lf 319523) (lf 319523)) (node (lf 16040714443) (lf 990882084149297160) (lf 16040714443) (lf 16040714443)) (node (lf 68727329169461) (lf 7231925408891845099558) (lf 68727329169461) (lf 68727329169461)) (lf 12886237248))) (node (node (node (lf 1140924421) (lf 1008892084880834588) (lf 1140924421) (lf 1140924421)) (node (lf 8781505959233624260750) (lf 1004393987374891044) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139083) (lf 891789696731316236) (lf 138003542139083) (lf 138003542139083)) (node (lf 3162371) (lf 9002839868166017318962) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 12885426228) (lf 14161191059) (lf 14161191059)) (node (lf 12953526441) (lf 14966128688) (lf 12953526441) (lf 12953526441)) (node (lf 1876131) (lf 129752305074224) (lf 1876131) (lf 1876131)) (node (lf 3408193) (lf 9003074065242245660740) (lf 3408193) (lf 3408193))) (node (node (lf 121506572181645) (lf 8265006136212335362102) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 1099000918181838922) (lf 1614019) (lf 1614019)) (node (lf 131957302051044) (lf 909817289648767012) (lf 131957302051044) (lf 131957302051044)) (lf 3539313)) (node (node (lf 125355399856260) (lf 860285394758287372) (lf 125355399856260) (lf 125355399856260)) (node (lf 63227623530515) (lf 97859890708488) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577880279) (lf 9003074048749571244070) (lf 16577880279) (lf 16577880279)) (lf 1335420))) (node (node (node (lf 13624500363) (lf 113260972589096) (lf 13624500363) (lf 13624500363)) (node (lf 32439150206995) (lf 1004413778584485924) (lf 32439150206995) (lf 32439150206995)) (node (lf 8389369947) (lf 8117414146134136815628) (lf 8389369947) (lf 8389369947)) (node (lf 3440913) (lf 8117459203021131530290) (lf 3440913) (lf 3440913))) (node (node (lf 450583) (lf 12483264570) (lf 450583) (lf 450583)) (node (lf 9224227824150620029098) (lf 1099000916571226162) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693605) (lf 945857086750343224) (lf 7315693605) (lf 7315693605)) (node (lf 3342663) (lf 1098999263142936668) (lf 3342663) (lf 3342663))) (node (node (lf 1319063) (lf 8265123242996786741326) (lf 1319063) (lf 1319063)) (node (lf 14430101703) (lf 134153237332072) (lf 14430101703) (lf 14430101703)) (node (lf 16040943791) (lf 6936804524210208047140) (lf 16040943791) (lf 16040943791)) (lf 3506559)) (node (node (lf 26940786663461) (lf 76972793782284) (lf 26940786663461) (lf 26940786663461)) (node (lf 8929206034056095482002) (lf 97863514603528) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 1062942977796407338) (lf 16846315739) (lf 16846315739)) (lf 6198808649475800924176)))) (node (node (node (node (lf 1335435) (lf 9664692240) (lf 1335435) (lf 1335435)) (node (lf 11342758052) (lf 105015307042866) (lf 11342758052) (lf 11342758052)) (node (lf 134705007206549) (lf 134148204068872) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007727) (lf 1062952873400696880) (lf 1007727) (lf 1007727))) (node (node (lf 13892722831) (lf 864783495753891880) (lf 13892722831) (lf 13892722831)) (node (lf 11363716799950966136868) (lf 1004406082137194534) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1008927827197329564) (lf 828752501322219556) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260709) (lf 8117450201319434911804) (lf 3260709) (lf 3260709))) (node (node (lf 10537361547) (lf 123159932829786) (lf 10537361547) (lf 10537361547)) (node (lf 12685099164) (lf 122608700686404) (lf 12685099164) (lf 12685099164)) (node (lf 16577781927) (lf 1062958373643583558) (lf 16577781927) (lf 16577781927)) (lf 3539291)) (node (node (lf 794657) (lf 12818186248) (lf 794657) (lf 794657)) (node (lf 6241738765) (lf 9932963848) (lf 6241738765) (lf 6241738765)) (node (lf 16846332147) (lf 9003001990056021557284) (lf 16846332147) (lf 16846332147)) (lf 13087604776))) (node (node (node (lf 882795696851353733) (lf 102265050841116) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 25841409253391) (lf 122609640570962) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510272597) (lf 7453223273088327909388) (lf 6510272597) (lf 6510272597)) (node (lf 8658067569) (lf 1098989367538040880) (lf 8658067569) (lf 8658067569))) (node (node (lf 10035244966473436856328) (lf 1080956277868068904) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1515577) (lf 105014769811498) (lf 1515577) (lf 1515577)) (node (lf 1153045214564941984) (lf 846770198366617642) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162419) (lf 891820485338775620) (lf 3162419) (lf 3162419))) (node (node (lf 86322065875085) (lf 102262903357492) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268019740704) (lf 1098987168514957382) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040943787) (lf 6936723459416915230756) (lf 16040943787) (lf 16040943787)) (lf 3228009)) (node (node (lf 1368227) (lf 134155384815624) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 91262686642184) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676543674628493180980) (lf 7453331373773036159014) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 14228414548))) (node (node (node (lf 2885787659) (lf 864776898684125212) (lf 2885787659) (lf 2885787659)) (node (lf 35737416622097) (lf 801730900001177636) (lf 35737416622097) (lf 35737416622097)) (node (lf 9224371956933029675210) (lf 76972793659404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 846774593460338738) (lf 3260675) (lf 3260675))) (node (node (lf 14161240211) (lf 14630469684) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 846774592856358962) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 882803393432158258) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 1062958370959196230) (lf 3522881) (lf 3522881))) (node (node (lf 8117288054694580748428) (lf 8265069188806141919290) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 122609640210514) (lf 1613893) (lf 1613893)) (node (lf 16108069092) (lf 1062939679261065252) (lf 16108069092) (lf 16108069092)) (lf 3342709)) (node (node (lf 88859811120682653817520134) (lf 1004406080392364044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020455122562727954) (lf 108856349163528) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248985273) (lf 7231925411090868355114) (lf 17248985273) (lf 17248985273)) (lf 1080963977066709046))) (node (node (node (lf 9887580933094851559428) (lf 123156577386536) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 837769598262853778) (lf 990882084351082532) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725987057749) (lf 7453367388276404027404) (lf 68725987057749) (lf 68725987057749)) (node (lf 3391763) (lf 909824988243640370) (lf 3391763) (lf 3391763))) (node (node (lf 12282159251) (lf 119859653066816) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 1004411581171810364) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 1098979474081218616) (lf 16443613413) (lf 16443613413)) (lf 3359055)) (node (node (lf 1269911) (lf 8265123246295321624660) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 738667307118723080) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 7231970443788607258660) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 819744752043212816)) (node (node (lf 26940786663433) (lf 1062954524816015372) (lf 26940786663433) (lf 26940786663433)) (node (lf 7852433491) (lf 882808885621522440) (lf 7852433491) (lf 7852433491)) (node (lf 16846119099) (lf 891810587452260400) (lf 16846119099) (lf 16846119099)) (lf 7822176171160722800656))))))
set_option maxRecDepth 524288 in
private def p26565 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dee1ad8f7a9efb0d6c7be4f878b5a3e1a7b2c35b1ec93fae27b8f409eb706ac7ad4f3183863cc27afc3251ebd3dbe1ad8f6e9ea70d447a94f33806e3cca1f4c4b107d10946198825084af0cc412b41d1837a07420e9c1bd03a50efe25a83be846307041184235838208d2119c1c10465117e258845e86d30d5c1b4439586b60e521c7c35b071d0e361ad838c9e0b070c78242b7865e0ada15dc32f05750af619782bc85fb0cb417e42f7865a0bda17ac32d05e907c60df81f083db06fc0f641f3837e07ca11bc1c1046d09fe0e1827e8507070c14143f786ba0fda1f8c35d07e107ae0df81ea887b12cc21e443b896610ea21cc4b308710ae619782b89e0f0cb4783428783860a1a140c1c305010a160e182848473070411c437f86b20dfa1c8c35b07210e4e1ad839287eb0d741fa4435896610d221bc4b3086d0d1e195834686930cac1a4434586560d1225fc4af097d119e258846688c712c4231446189621182232c4b108c935de1ad8d769fab0d647ea4fe98a063dfa1f7c35d07dd3eee0e08fba83ab141c0ea4f2f89663cba7abc1c31ead3cde1978f368e7b00ec39e46858ec61a127f3cf0907053f966b086031ab53f8e06b80f08d271a4c0b946c78ec61b1a7f0c5730b293f7e2de83610dd61d727eec1a906953f6e28083689fb301441c14fd78c7a09340c74fd580a214841bf4fd3814a02840114361869e0d827e8c3ff0816344a1f9c35d07e53f3e0cb83031f9b045409b4fcb83321ccc09b868f8dc21a3a7e4c56f0ada139a790c5091e410fce2d680e107e50be619682f88d671b4c3594fc7807a0da27e2c0d707e90fbe25884b307dd3f0e28f851b0c7909ee0dd827a9f830d7406b83f29f7f0d741f946f98e8219b6392866c8d6b1be435a4fbd8126091217dc32d05f53eee2a28077046d095619882549f730cac0d4834483af06f428381d69f6f13bc2944fb58372017c1134c898af615dc2734c818372017c11543bb87060eec1bf434d8caa0d3263fcc7f191232041cc8c92991331fc644839719093236277836099130e7463fcc8d19120e8c63f4fb3807203a27d8c62d0c4617a27d7c21703fe31227d6cbcb17d2080460e4fab8c7e183a7d4cdad040a389a7d3c32d0b3e168c17e4ecf873e0e6c7674fa3837a3e8a375c7250dd53e9601a81d09f4700d40eb4f21807a3c827d0c4d909b61802784c5211e113e7e32a81b10695090e2b4832904c6024c121474d8c7e17c42a884770c22162c3b5876d0e993e76321833a9f37129c32284b89f3306b41a54f9789e600a479f4f958d5a1a627c9c359096a12cc1bf4f9180ca08a235fc7650d7d3e3e2a8892683ab06f401c81d49f1b3e3427d84f71dad3e366c784f31b213e2e10481ff1a813e266a981fb1b593e1e07083f6854f0c9c1534f858cd61b927c1c359009602a41bf4f8185563c227bfc0351e413df6036838e9ef7048c08f838e9ef312cc2ad8023023a063a7bbc6d51eeb1dd435a4f73993607ec6564f718e521a263b68688811f1be437f408b8116004c04741ef837e07ba7b7c06d07213c260df8f089edb0cac32782d306993dae195834c9ed3045c2274f678ad2076c1224f6580da0e4a1f4c5f707d2118a7b1c4a7034a3d8c25c86dd0e5f1cc43974f63834a0cfa7b0c0331e52008a7afc5f502360b827aec32d0bfa15b431e4f5b895e126425f4f5989620cb42ff863c9eaf16b4070828282cf02740d680c482cb05940ba81669eab13c40e54f538a2e011c1b94f5183f63d3e0e48f4d80b61a6c335c7670cd53d2e01980e89e93112425145eb8066055407445e78bd618942f34f47842207227a2c6590dc53d0e10581c89e8306d401681cc9e7f06d479ec29b03991b9e37387478ec21d1a79dc145031d3ce614d86050b7d3cde2ed810705713cd60ab80ea9e67138c26983689e6316ac2ff82849e5f176c083843881e705e40bb82550c660aea076c0f3002a03b2796c06b01093a561ad8e949e573ca40744e958a8a01dc1c84dc59d2a086c6e24f2981a603440c74f178a521a9678b86a484a70cc41294f27896a15f41df4f0383863c0a792c73b0a513c8e712839d1c451bd639286f48df31dd43a546ef8eca1be232cc6590ddd3c860de81d49e3f1bbc78bc7650e751cf61ab8f168d5b1d9435646658dea14a433287408e1f0e7471246618cc21c3a32ec65d0e793c7629484c70b711bc632e86f09e370e0462b4f198a123c4a78bc50508420da2127c331049d1a9e35387670d5d3c3e7878c429e2b1d9435246b18ec21ac2789c1bd03ad3c4628985289e1f14246414f0d817e19e6396855f8ea619e22adc101020a008a081c55f09a2156a07fc10301fe008a1a5c32b06953c2e049825f01793c2602881f09e0f0c5c0d4834a867b0c8c19e4f0581aa0a0a781c0d50b460a0a6c4c17702fe058a6bbc11f02460e4a6b2c3a71d3931de63b8c7b074a3ad263bc3a7074631da0e4c1b50391358e0df84db04fa07ca63ec2891ac635da632cc6518760a4c63e4d639aca36241458e628513358c14b8289052a35d274bc62b0c46048417c4d65851a0a646b24d7d9aa20a4c6fd4d779aee358e6be82910536358a6becd7d051e395a6bbcd771ca60a4c74b4f01809201340c74eff806e0da277ec03301e1308e1fe84071a512df65be80270052308a5becb91005a2df277dc1a50675) (q (ReplayFast.packedGroup 6 0x432609685ff08c5431e32685e4a18b026404d8022a1871264860c64d200542fe807833e85c304542f982e0a17b173407e81dea17706b45ecc2d717b142e612a902f0c4e3c1a85bc30b11e942d66c38c0b0412387a859ce4d183a08246d04ff1841a3572707c4fd06c12ff67f8861497b3193c7b54bad975a2f646bc82091c1d2f6610b82111a9d2eb65ec8bfd04162eb2858c5f31fe542be2ad843a9ec301ac0e08f60a15b3e3c49250ab88f611d44c150a98d8e0a9221ec107087923ae2f88ff281f303dc07c88eaa14f136411b4ec198fe1d9c76083a71dcd037e06f80db031d42962a88882a147120c242846d10d142861f18434a13f120c242847d10c9427600880190119426e2f884731f5542660ce830f0c860b2c19d5097865a04840c7509582420bea15acd63056941b607e906ca1270534794503b80d614ec11a500b834a402a121c1a10486191c7ba86d5067d3cfe24785510c7e066481d8f3f1fe542460ca863f00fa3da2847c07d032a40ec33cc679017542361f184389ebf3d7c093827ea117010c0db506f8afa41ba7afcf571ebe0a02844c655097d421e2a18236a10b14247f75083826e05bc0885081832604da83fc199207541f62f88610a0f7098c2c550798e521a2409e46cf8d9e04da83bc29317d53d7e2d584628d9311fc36447058e0a1cb2360c2731ebd188607e8620853b0a743608682a0eb035413f5073820e10ea364cfab1fe23fb2310c4ab064a173413982a70d9218827f9c6411fe541c67e98254a0df02a412a506d8b9a0a9a835c01b01d141a633f8708a0cb0b447b586250c4e4192367c68d0d9d3cfe396861f1e7d419e32e84cca0cb078412a81870575418e1f18f2e9ff302a47fc5061806e3f6a826c32d2099417e091849502c540260d29008a0bb0354077505b8a0e074a809c6430aa2404a82cc33d0272415e34686dca05b025405d476da05a0d8238dc0831ef11ad62b4876d0d6a162a08fc11d023e008a15ac2b505051c0638d8700a0ab1bfc1d85053873638a2828c387209f15ac1d8504d8bf20be42d3c5a70c79412e0d486530695412601c8f12a08f14a4822c65d0d35410e2fe82fa9ed3154404985691ed1410608a8303027140fe1888643067940f6049825f017540ee243864106e540e631782faa06f14ec1195035867a40ce30890318e721b5a817c24f04aa15dc11b502d8d461bb22facf750ce9113e2fa8387089d40ae07f82baa053025c1d9502788ce11941f184a4a04b09ac80450238ace401a810c25f0126405280fc033010d405619e900f0175404e2b4826120261d5c2c547718aa218fc24781170be20e1c3089015089d1a3e34787709fe73fcc1b9501d8a06074a80dc12308c9406608b847b202f17c422750158da61dba2c7c12d0bfe11922c4c58f0c361622809c1972023191c19e500f8cf61b72806c09d04a5402e324833ca01319247ce833ca00f02541d8458d8e921632800c64920014016036808c9ee304e47b883728eaf1b7c3ab5003835612fa800c2cf0dc13ffe1b9872f0ea91c7e33e871e9ffb1bfc33a4ffb8ae6094a7fcc57d04a53fde7e88cd89feb19843744ff38c223fc639c87289fbf3fb433c80bc9faf08146ae434d86560d327dec33b1f3b1b7439783729f23384470583a718a53e2e0d48f6a9e1b3c347f64f8980fa154431f81951ed302ec2c58f678cfa1d5a7b1c4f91fbd3d561bb843a9ea3025405e4f438142093a79fc7490b153ce62b982509e3b03842d682849e171ce430a4efb86623f5a767c4ff0aa932362768f1c8ef300a47a847779fa2346a3bacf8b1f111dce27d8f388edb09747b3476b86463d8a3b3c3a11d9d1d960158c8c8ec70ca47de476186463e723adc5331f211d4e2548f6881e705ec079475189f63cfa398c1b51ea91c962e885e08e3b13c47a1433f86460cfa115c1b9045508a60dc822887130d4c1c444b983423c2a1b9c4a709710db61a8836c85530d441b941df864e0aa20dbc1b703bd07760db81dc848b0ca412242a5864e0a920e5c1b50395071e0da81c6844f06e411341cd836a0732370c3231df50cee191833a86730c8c19c433786460cda1eec35507b90dbe1a8836e86e30d441b8437586a20dd21ecc35507b10f861aa83e087b70d541ed444f8952113a1d8c4ad076119fe370867e8dbf1b8436f46c98dc21b2233ec6e10cf905ce39881728d1b1cc434647078e621c1a369c7310e3919ee398867a801f1b4c00746a38da61a8a337c6d30cdd198e39286628e331c9438c46738e4a19ca3a4c7530ea11c163a987048d871d8c36140cf8eda033a39cc76d0ed51c6e3b6871a8dfb1db437e46c18eda1b0234bc7750d2d199e3ba86668dff1dd437f46cb8eea1b2a362c7750d891cde3a4875a8e2f1d2438b46d18e921b4235ec7610d791c563b387148d771d9c35d46958eca1a5232bc7650cad1c2e3b2870a8c431de431047358eee188234bc7730c41133639b84cc8d2b1cd426646918e7213320b9c69502e519fe34b81728ccf1a440b940cf8cfe033a007c667001d198e331800e8cbf197c007465b8cb6003a32bc657001d3cf60da84f31e793fbe01d841d06d10b8619282e0889b12a422643b3895a0eca1efc35507bd3f6e1ab8fda869b06c41a64eff86ae3bfa7e3c3571f8d3f161ae8fc49f0314847c04fa5837a3e927f6c1a31f35) (ReplayFast.packedGroup 6 0x112c5a691511582095c56b893292f312bc25984b1088625e44be846f09362daa32fc6610cbd456e31486350bc143f626790fca2b312bc258841f0935455e2808feea2ab105c1f85153896612c425a838f071a007426f83f6a2a312c425a914f80ee15141ca5149896212d41c7838d002613441b4503184d64522306d0310c1945362838fa295af08f456b49fd93fa2d325bac6390c5216524fec4b1096a3df48a289fd074e2dd28a4c6470ace06842c6c33f0b1a1b6a4ead0310c1d21964e2914d229227544fe834f10ca1d043758765131d45361fc83fd07e227ca4eac9fd03ea07544ea514993fa281c2059148a297035c1fb514989de452c43287410dd645241b043f1896612c41f843ef8b420fba1f8c0d707e13e1e1ae8f86a29707d480e89d59396082c4ea495b8a4e256c02d49cd93d23f544e651498062272c4e291478a0641228a2c4b1096a14e41c65143895e12c424d486589de12cc25a90d913d23f5478889cc90c321942378860a28317fc09682faa06b190c2f89034a27f192c2f4513d89de080c2945107842e441a6b1c2ab1ac60a0a89dcb9705262e4289cc2e3055609fa89bc53b0ab944d629c8390a11716e42a88522a0b315141c95045a08a07227e2c2171ac13ede24d84a50246119a79acf2f0505383e288804506e132062988c8097170aac0f84a898a26422a541c5110a5129f6155828294f301d403b82fa887b176c21e4a6b80620732533c02d00522e2a531c6bd0d51297601980f114b300740464a2783ee072250fc4511f8928560188e0e925b2a5449649ff873227fa504c19720b10f7e066859b07bd24b64968a2693af13fc2e3492d92a627040bd8183125a275c0ae828f065a0cac4e3c8d511ae0c0c41d492d92a6270449649978a7215724adc26303b924b650f892d12b5258e18288d692b72ac450a492d851e0624196833105ba24b411e8a1892a728244e089c7132e2a545338a6314ba0cbc1958a5912a60c24139830112b5254e5358a6705222a2479a89530c5605ec89a8419083e29e453e84bf019a29ac0c4832d065e0cac16c81f51506144c7db873b0e160f7c23b846d12c544d619688f29e6b00cc1fc83fd080e29e453e80d71e69254e019832d065e166c13a827914f2106406b895301e2101c0ab8a7c94b30cb454a8a67138229744e38ab114b20b740c48331226a24b2515c451071d265e0878996938328ac4e0832d065e41d45045135847a296a4e0c32d065e0a042698a3b1f462702572cf1503b928ae1388a2b09fa13ec5725133802a0074044513180320222897c01521d700740434a2b947628ac5224a3b865a0cbc83a4a2b865a0cbc83a8a2b21d628ec1fe803106c21bb4351871d143128ae196832f20ea28aa896c05b0df2149a895c5110a4d44a62d08fbea24f1084077512582aa02323b6c0310eda07227c2c02b06c23e1402d51138062444a348c6f50d21448e40591219182097c46b511f80223c4a87ec4d90ab943e6196832f0662215611990f9046106260c490fd10a94476436825f10e9446e0ac80eaa23314e47b750fda1fa0e0a88bc4db03d94456008801b01dd444e3b681caa2230cb41978331221f0a0413f84db164f006c0f94ae5865a0cbc5938a8f15c94436288910b8052411a884c6ed0d46072211cc54500ee08e2883c5830a4d411e82381c88313062428290e08e6300a41498730a2071664518d0670a511a562988694831321548818a3113220624881804507f20cb4315832f0c6e17842e184150502291451d8a1f0a2210b4066859b05520f7433086f2a20b13c482387309463215487e8a30a2071cf48705101808a144421684ed0ccb199415450ff8d4207220c4d0fd065a0cbc1988fc706d200440098015004a00ec01b81eb03e607d426c84db0472270431b818908763efc196832f050e28c41a88a451322282450a8a1f147613c402281b500be03340e486630d4143f6197833121f7148402881f2a1f3136400c81f2a1ef14e47b250f58032021a879c3b51d2943c6288836ca1df11447b250ed8a0a106c77f50eb865a0cbc07085ad050d43a629c855495630cb419890de955b0cb41989036953b0b7447b4a0f82aa0c6242ac855141d2a56196832b06352a3e2d1828094a7140c7d1493f860624fa42ad0e9065e0cb483a8a9510aa294c01c833106563c4c268850304662ab4547831b15620cb454e82910c0a0b7449f50e990aa294c0ebc03903ad439e20f90e582ae03b2445c01d01dd21660ab8efc90ab071410f888a90a72154429830510b1437e0358230a1bb144402282a8a1b718ac31b85e8a1b314447db4a918b3603341ee4937883224ae06b80ee9117222c86c8a94911f1cdc34f488b9522294c197832b21b60cbc447832b126e222c198892a95234374870492b952224aa447c32f06560b6444745bd8b3216f254cc5a11f89223e86f832b15320b24163888ea1c70cbc19582d8a1c318ac31b85e0a1bf18ac31b90df14a643742f050dfa1b22a54197832b21b70a2c86d50dd83aa283a86dc2d915312a4612c8a90a1b30cb41979075141d41ee2b4907aa1af0c3c3b04325864a17cc34b40fd860a03f42e6827305820a9c3b086c50da9435632381a104d64052869c1c1037e0942868c64b0b29169e2d585a6a19f17cc30850cd8a761552827c097209d432e31286330b29))) (q (q (ReplayFast.packedGroup 6 0x46e08d844ea07b068481e50258346409282fc6531ed53d1e0148f46951308145444a678062299a170c30b05c140fe0cb903e8ecb06ac82f434f869e1d923adc1b90eb51b8632486e09533106454c500f812a06843b0900f016d43de12d879ca1131edc12c879ca0e7070c0e0904186363fc6190812105f908565d68207042a2ee278cc05f0a6208a2755c4f906c13a76228839297fb00e488d4b5b8bb641ca58dc49716352cd6035806704a52cc61b9870507652c6e1f18af8962f19142a88bfd20fd2bfe00e8015018605440434af98246118a575c63b0c6612cc082843b159f012c0c74ab38bc6141c5d68aaf842608647f8409b834e026c0c74aa799c20a4c6904aa599d20a4c69c4aa38b4e0a12550c4b5013e063a54fca9f07460e647554a9f9d3e0e7474e467984c6024c33c8fec8ed719243b54a9b812a159c1d94a9783624222549c07508b20e4a548c06b046d0d260d4834894e7066409b4a6f832e41024fec26b103526764fe899c930f2614241898694af10b45484a1784d202f24e6c5a314f921864308862800300041b0499d8a1a25261b583828deb1bd43504947807a3c62286c50d22de12cc25a8a568a1b14344ce828b128e28d44a44947805213c488389470e85252625984b5155d251e3518f468a1b12cc25a8acf1faa2a4a264c0d501e10fbe2828efe8517144c288899d051608444a4428b8a1a144c288828b15460fbc54b894702fa45bc33289cd142e0a3c539428b8a2614441f78a97051629bc4a384b3096a3f542648a1705260a3c3328a3515662bfc8b1849f166a1cf41d18aa0899312d42598fd504363c841c1428b928e0a2c4a443ef8a22144c260817d22de199451a89cd142e0354019802915362acc87f83ef09921bac3b2912715412a6e8b78a170052458c33283ef0982131c2648a9b0eca2a840e4869f0e6e459459a841d22852a6e2609108952f12cc25a8a96929345bc50b49478a2614444a38a9b1565251e1f784af09662a7c33284211292110c4a34a9f95421444289817d146a273454f9162935b055c24e43ef8a22144c1fc8aa715660fbc55289ad07fa2a82553c5110a260ffc20489ad166a2d7c3324aa587f2144428983ef135a0fec0be8b3521da273254bcaeb1faa2a5a4d6c4b3096a2a9c7ea8b30933b12cc25a89ad1faa267254fc4b1096a0e647be8aa4953716bc8ad4a73806612cc25a8fd51f262a7c00c912494df12cc25a8af91faa2a6a398c2110e61273625984b51399290e1e8808a947f3c543344a3989be134c2ae4a3587e2456a50bc4b3096a29ca458c1b9047a1d6a1f8c66522de05f425883f1139643dc39e915914ee29bc1cb8a8090cb01ac11a43f18cca24cc432873d22b22c6c01883f116b613c41fe83610dda1a8c38e8ad290cb24cc278866502fa12c44fe886521ee285c4588b13006210041b086ed0d4612c487b871d15a1285e25890f708d20fc450b8b16945f055477e48b193fa112c8b78933095e12cc25884b507063f5410f8a231162110c45b4a23841607f45494a1b8cde1bda50bcb5b072e2d0a1f8c41907e1219643289e493fb1cf4332d16f02fa24cc4e28a0d13fa2934332915a94270aac140466589e21994517803114261bb4351871d1435284e25890f7142e28e2332c4f11426418420a8a3f0702265451a8211008a10b43324a1786c20e5c1fc9143148527f60be89c5096212d48b9916f141a06d450b89fd14a2288c4998a1309e20d4c266865d22d5285e29785311472454450b516b942626548838a1a93fb05f44e29171145e43b452189fd22d545c625884b522e145ce7be8a38a2df45b48b7917314a629328b9d16d22ee45cc5175177a2de45d62848fa2a2e745b425a916f096245c67be83991471288e25984b10b2e166451f8f87144545be0be89c522db075c8ad508b8eb2422a786c1a31e191a560dc84eb0d2945ae1ce8a388a4b419c292516983ea3c828b3c5490a45459630185b8a2c712cc25a85130a222aba5b5c01d01d12c7e15581ea8ef3010c3bc417d963e451403d86390c5216540be4b4790fe110c43d4b1f963e2dac5a3516181aa03a27e3c02d0e392dae314863522b217820c6c5091f8d05f60c684af02fa12d45b5515f8a26010c10281dc9e8f13c47a3515d89e20722557cb3d1faa2aba24fc159095e12c420f849ea0d314ec11b4b5f88260fc2539c5130a22295e52b8fd514e52d362d1841f13ad2d1e58f8a39168e18a431a85e1095e12c420d849a968f0e6c5174a13896612d4289851114263f5451a4aa5896612d42898511154a3f545964b0da0d20ec2550c4b3096a144c2888aa11faa2c3232fc353169a033432f4b419faa0e0a559c4b3096a2acc7ea8b40963f2c7c8ad4b3980763f6a59ac4b3096a144c2888aa995523f5459a4b1f96be1cf458f8b4716712dae06283d2968f0e7c58fcb1f168d2d7e521839f14712d3622583de96730e6c58d4b1f874a2c4a56bc5a3158303541424a6b85563c0a524c4fd14d527f625884b51ef924ce499915b13fa2dac20f8a48955712bc25884a093fb2aac58f839713f92aae499915b08422922499d15b12662c7c39e8a489267456c1f78b5f07fa24ca4bec5a30b8d25e6023851706e124ce4bc84af0966456c1f78b5f12f610b4257915b096a12cc59c8fd5155612c44bf83ef16be18e40c6914316d6) (ReplayFast.packedGroup 6 0x21b22c2c1cf230616148d2821f09a2133c1e2857f03c237128bccd990d5a45e26e2c4d306423b9c8c74585a34a0afc17f84d10c4e18cc2c28da11b8a46ae6c685050bc116162c185851776085c1e7887510fe069437086dd0e5e0dcc2418882a3530e841d851a780d2051404651a59dae15f48d3858307a6189c19091a5194d469e76b857d07a6189c1908ca9234b056480151a39af6160c6bc51a1842608528cfc659055146761748236a3370984468519991ce099c43851978c7618e4141828105ca03640c751958aa223928c9c15901d94646035824ea31f069c6e8518d874e325a8c5d18b04c2099c436518b90ea097446251898d5a1d6a8bfc63b0c720554795517b901609ac46b5127902a09ac47d4dd19ba243ae0c380c4a16f1be402d5067835a3daa7ccc57d07a53b9e124862f0c72189c319831b064204840a78ee71df53d0e0aa8f2da1d603a2773d15905f93b5e76b826304c2204276bc8c504d62022737c15b011537e64828de184d6207a6e4c8f911fe11dc1c38ee68a4b085c7d641cf8a4a37240e74dd783c20aea6e4d1810a0e14146e48d8c9ba709a43fc4dc989a237166e48dc49ba31344267863b1b9a0314550809d0afd37268c283991b2d37161d38c429b7f220c6b982671f3224126decdbd1022099c3fe4dbd84d209ac43a4d8b8aa235ce4418269103d32164818c3d8aa224120e7c525190a073c61e4c858a0e36820e7c5251d7232140e78da09a97234418288c29a87027412741cf9df230740e7821b09a618ec31786390c4e458c6a588b11a8609841358d731b16092c6de88e5103e0c34148884f1a6e3a3409081a71e0a0ab40c74dbd861e202c65a8dd09b170bec0c0824e9ae7230418788d09a97189c1a58fdd035a352c7968c95016a207c3fc83131015352e0bc81751ba618bc313824f1bee0bec11e8dc511860c244684d4391ae0a4469b8dd71d1932162928c851b41330e18788e299331cb43a48586990b45cc69b4c759ba607fc60e4c6b861e24a2625c2cb11c530fe12f88ce987b189c31985e28a4b189c2928a798c6617a247bc2490afd22c66e286a98d520c3c18088f68d5323c418489048a4b350c29286a88a9731d41cc8c728a4b160c2688525230214148b1854a8f9f1f3c6c583a118791f3e1d38399187d152e6bf83a7073230ec8c28d808a4b160c3e787d303ea134427485090a0e086c8b188e31252152c29288b114f213a42c187d30f9e24a42a58525198622c2292cea51b7a16c428985249163152c1cc8dbf18063ac428985b120ce441a358c6b11d451aa66a186a91162284c10f4a9d80d60222509c4d309a2133c317912705560a0c00d812503e6092417d48b18d52087c6c384d309a2189c85b8d4b142635cc16e8dc5153a0c3c18988f11fba20fa355c83904c22102354c4d10a12141c10d81cf0d52312c4588a79196a1aac6088c1707362e3a355c1cf0a12141c10d86a922c6312c4588cb509a229e42698dc918d63b5c6428ec50522009c05a80611cde346478280d505422a247d986ab025e19cc03f4c6b89a632641488de1073631ac6198f0501aa0a8454480ef0d560fe4375834e9bc3134c7408d251baf0b547824dc989a2133c4728dc9101637441e2857e9ba3059c04e88d7018a0c440d3883a9b9b05d40c080c49b9302b4131826b1182235c2be8f9f07a5326676b8eed0736326265ac4d309a218bc31c8db900d608d4046808904960484061917a9163189c2698dc5198632d46e488b11b9a0e6c76b82911cde2b0468c4dcd99320a446358ac118653726610829117f22b045d04cc389a2133c1db8fbb0afe3d0c1c848b189a613445489185196a22c46fc82911bc22b0466148b1847a22c4353915e996b3bb41488e8115823492625c62f0c4e134c26886391bae372465a8a791b9a0e6c1cb8c4b1ba236e40358235011a092c090815122f70be484b9177855a456606c82829b730bec84a8129011932d66e282911b722b0465a4dc591ca2354182830b11ae3f7441d46a9839e14240fa82bf1d46371460584d10d5237a48ac8a791d5e0e6c63d806b046a022411d80ad147d45665488fbb0d6331ec1cd8eae8d5308f48bb8a3f0d5202b405a86b118f61d6c044806d1d5d350e8c1917f0b0622041008217175e462428284d10c4e238c8ac88f522f6350a8acc307060245644264d439a820e6453c8d42a31324a43028bbca303189c8c0517fa30645fc10b8bba947f00ac021915f147e016a53cc62f076e29e41c8517fa30645fc6c35187834e05728c2c3b71edd460e3138507230318cc2f0517f8c4e220c437830f062621d47ee882aa2fb16dc471517b89a61344317913d224e0bec15580dd0505458e3139162a2f308ec124875b1a95458e32f9163125145de8af8c0aa27b1344267913ca2e700e40e85171834e03128b5c88310560c4443a516584ca240a8b1c8e3061e0c4c4818f071099197e49488f50cbe0c148accfdd1205256e02186e30dda1b9478a866f0cba256a8a8c2630a4d44f612481ef003208d2893c62f05ee0be41248073046942de12482328cbf213485b8928837706ec32f501583424052892c4f322c9441e275910691d711bc47542b5809a0ad2810c1a12041446e87b877aa213102c7554679834619e287fc02d039142ae289913ca0a311c4855424384d6090a227c09720a1)) (q (ReplayFast.packedGroup 6 0x36c4818259119e15f4098809d02d206bc0e78209038a1354268863b0c7202040418f6f075612640a38915031e156c1d6c44112350eae0418627075632d432f43aba16a300c1ce8c06853b05a40e780db041207dc098826723160a74364884105fe462c2be88f9035e133c482831d0aa21dc447f812d1df62f2a14ec6271b7e04c40e780db041605a413381af041207dc10381c5053a2104133918b0afa23e426883ab061623c48c285511796305c89e8387228223fa1d5c55121690a7631f918b0afa027426a84d10c7618e42b0808101060a747b791990aa2161c3a786c7217a23f42ad818f028e048c6e44169839e036c0fb8207026205a44818925125209640d28649119e0eac17f833b0dba1cbc364907f10990eae32481a5125213541d5884d0622121c7de43ab84b2233c04e8649034a24a431c8627034e0204041829d11de120c1b9872b0e661b1c36f90bd0dc2246c32f855b212d05a60fb820b040e13541338901120a05a4420856104db191483f872d0e921a1a0b4d18b0afa23e4322809d0ac218cc0d3808101060a748cc85510906161c3a787550d8e1cbc38390bd06e623f40b5855b2369036e09881cf1102189c0b49067079e21fc43a81a500f6071444180db105645ac83c40dba31615f443b8875034a0274323807b09aa134c268863b0c5e18e40d3808101063dbc2a8848306e61ca437e83ad07560d7c1c3887d0a16048c233818f08ca036c208855b1f7d05a6440807b0262073c36291bd105646fc43f88830c4e0ccc05684d109d2133c0b481c90d3a1af4136823b079215fa0b4c1ad06960bfc841413b827605a409e508380520afc1698871032603dc08886830d12420a8dfc1310d8a22048de807b105606b444181990c4e0d2c17f9078a37b189c0d6834b02b6055444191b122cb15442418d328d8b2204098918b0d8a3eae19086c9813a135436446c58d8a220443a864723160afc03d813109aa189c7d5882b032e0c3419d86dd0d1a36fc841c48f02793eae04e86c9834e0204041829d05b11b168d088808d0f15442c3429d8c7618e407f9097031e40bc08e81e9004504c60e791651f561b241038dbd0c4e20740988347069a3dac17f892503522134841892882633eac364820903ee081c14e884d11c636f440e8a630afa243409889250d0e0bfc0ca82d311de03dc08886810d061b1439c81df054a24a430c861d052646fc3074131812a12b409851b5a3660eca343c095095a3e7c492813182620b4c4774131832a0c9c07b81110d021a1c34286c50cce157c39581df016e18640988372853b08241038dbd0c4e3f74783892911c623d417f881d03360a74291c9250a46460214ec2d3218623bc48a80f704e616dc14e81109f571b246de86270c6646d47d5834d0bca09a48de881aa37f11a454b4fab84d207dc4058dd30412081c8df8fab05a620327d5c2ff032603dc08886810d061b1439c82a5217a077c1498273102e18744078d731f5611a423d848d103220541f190c8a37f374c0c982691f3e206c6b9907f05a61cac406868501ee04428dac6c904d208241058dbd09a6189c78381a91ed60b4c40591b5101d46f622285c510291b2644086c92302374c3fe85c501da01f48ddcc310b0630ca841c195090e41fc83c872b0e5202d4342868921051b268c08dbd10de22046b986271e0e1ff40d48f6b1fba21cc2f982ff09a60b4c2e286c910e20a048c982730aa233aa8dcc77110f946ce1b5843aa2cb073c8b28f43236646de1058209173d3bee31786390c4e18cc5d38efaa36b2034140827317ed46ce440918122ca36f404587fd05fe189c18b815b1ae621cc2f986c98b5e171480188790d9221fa83cc48720f241fa8d8ca9710fd45966de86271fba022a6e9cdd31055298e5318881103a096c4674dbd9b7a22048b2881ca35f056c19051a5809a07c28cbc493152d464603680889e3b3c7415e4d8f9b1e31141cd8d98a307104421c50f5825a0bf25d9c05103dd2e965d2820117712e9e02691a49567329c2c18ca894f302848c846a58a26457c35285268b0b04b4091831e853f0b9414241cfa30616140e7829e8fa7189c53c429f8446220431386331566085213ac6211235073e2c29183039e0a7c16b82748d87004487a427591020d0426782d311de09d446781ed03b6351c10b8ba484eb46bc13a45238b8a111448a427591de238c44087d309a613a440e805917762ee41008ba5227a3c241268ba71766465c2888bab0a4609d434a873a853f073c2c282ff1206238c15f86270c6617842d7892921321b64361829ea35f46042e291ab879e468e48a86b9888a24922c2d1830b0a1ae28d0c86f04ce235a6a4c2cb10e91ae635c862720ce0d341118f991a911ae68d18223234221d4165886e8b0b460c0e786b90b0945e640d826910fd371643c826910291ae616b86b89b17022c0ad8a968d731ae46a4c4d1099e15fc1e28a639b8a097413488088d730d04199823b0d72298c2c18bb91a8e07fc8524a639b422eec6a485250a26010c53180ad235d1ae626886270c661ae42c18d8b1ba246146cb839923551ae611d84d11b422eec10b91b1015a3744136918522f21ae28d8cda1042e1ff48d7c0b5188a32a47a1c0331e8546b6437825d11811a9e2a8884e83bb1a9c0ee4a6383ba298c13651a5855e07c26e2c7fd04c6) (ReplayFast.packedGroup 6 0x21cc438887f10f617cc32086209727206c12d88cc971f202c437825b11812e0e3fc825b10712b9640f825b11a129e653c902e954f3f2c1b94aa585a6178a537c19f0336200a50dc04521ba286c02d4a1397720a4c5fb48f582ea118a002c103000922c608083f48f7336341048c0e8ec305fc15e465b80b619ac32d474f8c923ef23a2caa5194d1c0e5538ca48dfb1b1c0ef46e19dae2074364cc3f120505a60b4918b1206096446746a78a224412291ca792172023213ad0b72255073e794810881b700cc8bf400589ae00141e7852304ea191c19984d7039e071400280db04460afc10f83cf0c4e18cc0ce86a706761b7436b872f0e7217842d785c50d92244c4938f8f09121852364c44506e61b1624189168d4f189c17f8a13116109d626b81cf038a001406d8223079e189c31982d71202111413a85e08d0f03740c7466d85960b1c4694663983a30541d08b8c8cbf24042c3c26111991356096812507e90aee0148f47008a3d32058cc93232630ca005d1a9016d00160e780db0016001440e81c5044602c42be81c7919e097c16b8902816313a40e780db03ea002c002881d038a087c0ec84d1099e15fc12480b10476071c87f80b50d321a6c356865d1e322f4c8958bd107020e9c5e741c7839e036c005800509d20714111821f03b21344267857f04760b5c0fa881d049202c426a8b83189a3d1c34d865d0a5902c611d80b103921a6434d86ad0cba0aec05a8c1d038e149c02f84c504510aee2968c94844f041c15d4005800a04c60e282d7044501065728698800b01041138004816300a40168b8e800b3b5c2be858703ea08ec0e2821f0492078409881d904460afc25681b509a213a42b08a6703921a6435086ad0cda19cc37580b1000a37b4627839b074a0d846f88df5071a11441fe8df2800b20443ad8005171e304460b805f1f6a0f4c1d2838d00fe0b6c60d849506060c7460540b19dae15f42b080b1038e02d462740b18d5a161c04a8ed704761d6c1d887030d0a09ac3dc8327057e12b407b819b016204422c3c8f904d6204a005c0db039e002c0e284cf0446087c168865f0b0e07ca32fc63b0c72189c0088019009201340428fdd03523cea2c3c6270afa022c1e98d8b1fb9071e5ea8249179501062a88df88017036c03d81f5039e07142748223043e0afc0058903103a097c467857d0492243402084d5038e1a6c32e821f1206097c46781e1049207d426984e90b0e3b9c2968de68b0f0bfc8b141c79252071c2c381c889ab14c4467857d121a02540e2821f03c223bc48181a10646088c15f81f509d2158407b84d50d5a1a643a281c70392154c2c3c029061e403a26ac4ad0eb608a40318b0c80832074481825f119e15f448684d10c4e010404583d31ede37c41c39003092a2482020c81d1206097c467857d09a213a47b78041039200a426a40418d321a6c356865d0eb614b4774400b838a087c2688ed70afa0924020858300163dbc6f78399044e37aa005c0410b0607d476b857d038a087c0f081d9044613442988f6f02623b5c2be823b057e13a42b0800b182a1d6c3568699039200c41138c0e801703dc1938ed7047606d401481c90d321a84356866d0eb608a45a5800b01620012020ced70afa071410f82490c5e189c020808b07a6400c73781471bd20bec458404183ea3b5c2be81c5043e07840ec822309a23dbc0988ed70afa08ec15f84e90ac21354014804103923ba48c4869889ab13a460b875b0d5a1a640e480311822089e2829180808303dc1938ed7047606d40148f470d321a84356866d0eb62d44002826b0f7202c2002c75b01ee0c9c408881300b606740028041044e2c341d882df21521c0a058c75b04d6066c02a80b111f22c3403186630232089a09cc707076504c6473826b1019036e09880db027206b46e843ab9dd232541cd8ed2853f037414f413981b604c409c890311020f3c49283ab231e21321d5c649034a12141b987330dbe4004152c311125105be0cb83110ec104e606d8131039e04e4105826702dd09d62e288fa82df462c04e8561018a0f3c0c881a712022104322848506e61cb43a48c3d0b0d04e609880db02720f3c43f41399ba221d40d28647034e20ac24283730e661b7c4158875034a19140b78139067505be43a82cb234105a68c5888082730c348d040db82620f3c0b789250262073c06d8207027224a43208169109a066431381ad06960bfc03d907882d3189c0d6834b09aa1344267863b0ac23c1c0408083028a23d447181690be615fc55080ff0ab609d4477426da2762e8a0b7c0db04ba04e40e7820903ee082c09884cf0ac205bc152883911a209b446642a58c4e06b41a582ff20ce01ec2b082a50756249c3228199090a0dcc394868902750eae268857d1ede133c31783ab094a12842c284671df6104c5c943ab89a23dbc17f829d0756242c3b8891e8757121c60c42a59096213c35386450906161c3aa872f033e0dca14ec58508c905be31381ad069602040a2815b02aa05a44689165119905a60d6862720ce027477d90b88273073c06d8207038a2eb406d8131053a240c12c88cf1f5604c414e80db12060964467809d02d206bc0e781f7040e01ec31d862f0c7224a41d5884d032e0c443b086d90dba1b1c346848f14de04e447a816f02260be40c78271055a0a9447743ab853a)))) (q (q (ReplayFast.packedGroup 6 0x2dc313875320ce0b4c85d81ad06960bfc8d682bf1836067c1938f07187e11143df8551090623ac7f986210be609744614327816e1d4c85d8c1b14e600143198c93088a231c22183270f7e15e42ba8d2d09c6139a539c7ad04ba1e72463c0b70ea642ec4638c3f016e189c3a990bb235a067c32281ad06960bfc2b08633090e110c696907f17721ca403d868914e605c40628b31030e46ca463c87704ba231a6b9c3770869351e0df81c3056d34b6465825d10f5324e415825d107130fe441825d11a11b3e465826111f90c2e8cd890485c30b8418581150d9d306e43f825d1199305e1308838971f00a47a68f469567232413088fa93fb235c13088c08f8714d42ac47bf9192097443c47538b0202dc76b8bcb14c5138e1bb83e4816f00142b984e30fa21f546448139016d1a0e1e78924816f138c05b857323551a061e786b8816f138c00280b70ae61f443ea8c890273170c8c040b78ae6138c40e89150d02138c2b983ad09c615cc05b8771120618cc00287d10faa3224471857d121a025431385610bc21684494843521320dac09c86dc854b0a9442646818d02138e34183cf0d061f0c1fc80b70ee215dc2bd80050f7e138c3a947c38d060f3c05b86830ee218cc002857b0aee1efc8bd91270ae615f4317862708821f0c8c085a30b42155c6fc8435087205fc0bb84bf0aa20e044fe90e501da464c3b282f9071a1aa435849fd9a5a0ff468c47cd862621023b8c1b117b1089e0f082d5044d1a0e34185770af6001431786270c661dc4480866713fa027447085e10b5e170c2d08913124e110484c830f12321b5c21c873902fe05dc84d80c5123e461423347c783c20b5411047c391fa09ac40b47bf8efa09ac3ddc7b70f76139a3b8c6830aee15ec0028633064e11143a9821509ce189c31985e10b8623ec46d8c11122d1d4e2bb857b000a189c31991270bc2170c3be8c8904d61eda1aec35d06b210d2341c627171e02da079c2d120ca078407946678f961f3427340db828e023205bc573016e36f41e78573016e36f410a80050c4e18cc06d86830faa199a341c0db0ae602dc6de8215000a189c31986830ea6099c3dd86668ea7189c3198c1b0b860b642f24683816e036c2b98dbd042a001434182670f7624046448c3f0e3f110c47e468381b6001460d8c3f168d036e2b980db23451a062b991a281b7044c05b8267182e240205bc0b7079e036c05b82150c4e001431983270ccf32d4644432786ba0d643e6843508861f1a10ac1c1037e350a06dc0db079e02da06dc0b7022615cc8d180050aee15ec10a83270f961f3427384411232189c83382d3000a074c2b985770c66178406d85a10aae10d478490ad1f590c9e22282158c4e419c169800503a6244c2218911000a1f0c2bd85770f7e139c2b986270c6617842d08557122e10d47848b830aa23eb206dc627035a0d2c04e8209042e059c06d8ca6822721fc2228878816f15cc2be8627042a3e7c17f81131eb62a5c2348493064e199c40e890d12522134490819b00b202542f8807d070e1d4c38f80b68ccf09a46b98dd310261dc440c4327910221dc44191b91055044e10a8f9f05fe0d3415f857305a62a5c0818469232639bc341800503a6324c2b9857d0c5e15848c085a11566207448688ef033601642568095064e03dc08886810dfe199c1d88113070a0e1c2338920956735cc2a88ab3041634da341c2bf0ae622043fe887101ee066c8c091bb0b5e02d444181110c7e15447858682842b324c3138633042a32d62e185e0994b110c48d4c938ae615dc2bd800518361df413487d10faa32223bec77d0ef6139a60dc79d0f3e32221f2c3e5086908562b98215088a306a627c4e7187f0f947974215a2f22492109c21504262eb260dcdc512292f565ea881a815702ac0c74b93972621fa310c62f0ac2188458d887c9793205412d8878916310ec45884348e0301bc11a411b82361c04227468f8d1e04da005c20b03ee2f22002c00b07a200125c1c21703fe08246a3400b80160f34002400b9706202c5c1800b1022206c40f8c118c9206742418f9d21312e0e5c1800b000a15cc8904b83801600142b885730c5e2f5460881a30c822e0c24183730e4e1ccc37f86df2132231447c8841089e413c47f83850246119424b8c17888a23ea608c8d104be24125eac90104be2332005cbcb00152f4e15f8222979f007400d80aa9797189c5c7c63305ae17a25c1c19b00fa2ee2005c0050ae6002c572cae51706204412c880897071ff4572d11d04ca096c4624a6f820e0af2005c005079a15c42b9862f0c4e15845c78a6f1726067c5c1904b1e0e0bfc57286410016204c404880f090617cc1b987270e521bfc39c904f089e183c1c288190b6e0a7424b8814801719040cf825b00b2231c4618095090617cc1b98ff30e4e1cb437f855f00152e0e0028573171e29bc1e68b930ae218bc5c18bcb102620245e7881e97a308246534bcf890a0c4c83f84430e4e1ca440b86ff0d12413c2278a73070a20640899026979700142b98b8f1706067c12d807d17722342537c0050ae62e3c1e685710c5e189c436887714de21fc5e5904b1e0e0bfc43988830be6190424183730e4e1ca437f8739209e113c307838510fa16dc14e849710f12f2e00283cd10fe29bc2b987fd171e20ac03e888317730c4c83c46219106) (q (ReplayFast.packedGroup 6 0xd160d6834486930b4c1a451bf825a17fc17c413d859604f28d1c5d31ea90d6e1ad84ff234546f601d8368824f049c0115033881229025b5c40b08120ffc58c845116290f960098b6a87170f8c1f290a1086e18b42ec817f0ab6139c1c58466867740cc19d45f78bee17ec27351bb89f6100c303829b0b7d46e600b802101d546d62048b18a36708ac4d551ad845643c6878918ea35714dc29c845ea2ff45fc8c151a38a72139a38ac40523061c3438a918ea34312b425480650a660e224bbc4ad095212ac253898506ee25da8cdc64b215d466632690aea31f12ac253844695fb3e5c57e518b825e022a8c4c157203d46162098a1ea30712a4255859707b145fe3858712a1e31c5c379422b895a12ac8784119808a0dba031c6ad00c608ac08c8656944f13f4513517b804e016a8bcc6991e8d459637b91638d463d1a3a7c60509e6154a0d2c1a50e9d44f619785d50c7944ee2e4863303be076412a505980ee4162893c5d30bc5448600b801f01113c0678081f29f2b3e540e6508785d6421a88ec5a70501442674a90eb072116962d485a50c7943de78f912aa1d70284129459d8b3e167431e50e59eca17f42a282faa17f03940738fd2a17b15ac0ed8762a17317442e784e6a16b159c2c5509b8342426a78ec5db1e3942be2e985e0a153068402c8265213742fc05e509184d63722833c64f20cd420e03d815ca0f310541b450658ba610ea817c51d0c7940a632684bea04f06fc12b501183420cf2807d0bf017540068bd88e29fff205447d826b1229258e47d88db060223ca46ac8d512c623927ebc30f0c86275484c4fd18a820e327e5cbe5073a2f827dec62f0c46165278ec10716b63cbc5d98f1c9f6b188c31685e09f5b26744994fab84123cea13ac0450b0613ac10b82749f3b05c41d84f8f826633224b6c6450c8225b215ac0d905693dc6131909091ef14fc47b4dc382ae370a6e8c5471ba11fee0cd87fa844f175411343e58bae0f927a7c56b20513d3601591089e7713dc87f4bb38a422eca785c53d23092c362568b0c8d6b0ca435a43bb86ae0eea760c57d06b63b043dd4efb88a20eda773c43307ed2446489844312213b5e665840b19b13b1629e838c9d83007c64447778eee3f441fe8d2e9b9f05fc2314d45813a03125dbcbb71a8a08440fd8dce9bf3146c0f64bbf8c8a3ffc2c5400b80162efa6fac40f03191a3e3478dc8916711044594c998c8a32641b948f78a3623da6e9c4f1008a374a6f9d0b31be32fa41088d5e978f21d43b5887e8eaf4044347c7570d1d2ede5e38bb703fa30626f7cc4303f631226f6cb8103fa2e3261bcc43040a30da6a2cd9d040a35125d2c23d147d002e5c1800b1749366e3bb8fd107fa366a6f4c4fb1ca1379e2788ef8947f081451f4dc38066104c7f14bbf9b5e2f9c5df8ba89b5f36bc7eb8d3c9b5f08440fd8dae841f2f9c1078ba89783333c66983971995296600a8a58977f08440fe8bbe8b7f165c2df46cf8d9e30245d781fd17811b3e3678d85040a34fa367c1fb0422370a124c2490d9d374e0148f4d03952f2e2d68bca9ba313d47c64d299a52101468a4dc98c8e0cfa347c6470b1504d60c9813486af0d641ab8382889b17c408b847b0899184634786109b8b42342504dbf88de1e3a696c48306e50ede29e83b7071931fe0d18d2c8ecf31fc760876707520e947624d8b892a400a696c07d090a3dc242fc047036d0c1e183830910bd32d624a901a9927088c157821e8ff706740c987fa987f1ce430547058e0a0dca60dd12f1e952f2e07083f48f1f190459846878f1e09843c146398c7618e406c86869793191c19d4bb98a320dfa5c9c39b1a312c5e2a888ea9567168c1414a73852633aa467c0291e9d231e026837c90bb05dc87547d586ba42ba3dfc301061a0c3c42e43bb877614641c1413d861a1df482b813c86fb18ec31786390c4e0df23ddc53d07211ebe0348067031d1e7e06e82e504fd036e03480da8d9f14fc11a46c984e641b2340c0c5013a05a2310c073031d0df67e181f2857b04fc04641c781ae03a209cc0f5057902de6e9884c800b071c1e880b702722f2c3138633196a001205bc1c707a20df405b81c702722f2c1e68bd486fb071c1e880b702722f2c2228620864f0b0c4734005838e15bc2b680050d9e1eea09cc1c707a2071c05b8139079a2e4a09cc1c706fa02dc2228139064d138e019808c86171c1c36e41c78d020c2c3ea87d1000a189c31981c70af215d465a84e6838f0c2c34081c7079e24940cf890d0886246c05b830b119e025c31381c7079e24942b086330bc2138c494836b0c82120c59841c7861602dc531881d038e1f4a340c6c90616245418586808d930c2c48a80b714c6207436487710d711df60cb830d067515fe26d84df0afd1d4e1e7881c8d9f15bc2b680b7000a1df4367825f0f591b3e2b7856d016e00143be8fc904be1eba355c8f9070e23fa310c8fb1192097c40a437d800a15b42b7877d016e18842b7856d016e00143be837d1f91197e1cf904e8c431ebc12d879e86fb43dc3d6432797922322185c753079e02dc2c0832702d21d4c00286330cbe0c2c0d38443088a1b3c55987d323020b54271851906fa07cc10f8fa3209203146e681872306057a271c435082a0e0a185c0b7064e197c35591810b5e27f4185848706262c5a193c753079e) (ReplayFast.packedGroup 6 0x7226dbcf4506c1217e28b885e823711b408d4ce5862e339266eccdd23ad285e0cd8059142d363e15881f09ae3068c5df4d6d83522f6261bcc37042237ba6b5c623069535a67008e4b0526356a6a0c6531fc1339e0548f2699cb3a5c7ee4ce385a60d1a15cc2d30baa0ae40bb8f6c8d7f133c26d86be8f9f1f3c6c74ce1908209943fc493f8622214a3dfc8530f7e24fa64ecc9d0536475a64eccab0522327222dc63d08b62a9a65dcdc50949313e27f8bec97ef0ed489a4aa78b4a0fd22c2c58505da3e82238c19908e22a9a5b8cb71074e27e25fac305219d2d3e1d3839b169d2fce32685e897e301d41ca48af890611f445745358a6a14dc31e40ab8f5e02aa3b6c4fd0ed92fbe2d085c697db3224273853b04a524f649e82c7058625125cbc3e7171f04041aa4afb8b420fd2574c64f15f52b8e680840b1a1d25768378e9492b30c4c4ae493d927a0b2c4ac4ab19a36102468a451d8a3a174c1bf4aa983ae179a537c451084d28ae20f919280df14ec0374a1f943e35041008d8c943f082c0fb8dc686b30d641bd8c4e943b027c04c839090b72cd40464741847a0b74461406fa0d208cc0378254840f081c39fc4fd22251a5632685db8ba617a21ebc09d04a90d562e9843885c304ac85741b78b320a340db4191800a1652059c5db14dd02be2288bca80ef01dc05783a71bfa0e9c05780b30e8607d473680cb89d6160c2964077815e0e9c73683a7015e02cc0fa86a31e76359c5f68dfd00ee36dc087821b1ca902ce1d380af17da06441d380af05462ba41d48e6b0742399c0598e6908a203ec06f8383076a0e3c1c6807509be3b9c0c740b3874e02bc7368a1f015e0e9c1708e7106aa0f540138e6d15c60ea473583a11cce43cc1da8ddf0e7e06e402f85311b6e081402186950e821ab403186571e32032c1eb8241047e337c0ea841f1ace22845c780b316191d0634c8f471ace075466f4695840a144c1aa84eb0d290b861aa83d5074e02bc73684eb0742399c2cb82e11cca43cc1da8ddf0e7e36dc28982050d2b1a54792473f95623f52170c3a7015e28747364191815e0e9c6fe81790742399c73680771b6e06441e18e951ff60b841c18fd521f60b5479b42e197660e0a0c8c0af074e37f473680771b6e160c27583a91cd606441d08e67155207d41c190f317da377c05a852d0a62017c013873b0e821cfc35686730e8e320403f82e10aa501de05783a70b0613ac1d48e6b0742399c10085130a4e1cec356865910b6377c03b90f314563992554ce6d1bfa2fb41c18fe7016a085c87983b51faa2ecc4028f2f1df64032515cf5312f210b41d78a2b1cd11aee20891da8d5f1abc35d826e943f399450ecdfd0d27009c55444578a82115c1c944cda0b23fe41c740fb80e20ee41c740cf88ae3f42057cbef07420ea40578e7d19c639fc5f88fef0a1247246b540af97de0ea42668ce919ce2e5c27580af19ca00348e68ced204e00f48b28c9c815f2fbc02280270752339c5108a1d06a20f542078451031a416464e8cbb036a017c29882bb22f2459432b80b3015e018c86e80fb019e1a4a266cbef06d60e841d4873d007613347458bf51d1213cc0068e85082e035c0c6836909a6477a266c73d17de3fbc20e84e909a2134c2848a1f099a3a1c6b88bf71d1e00b4022842d07fe165c5f986990ea2464c72f4bf38cb21c2c1b783d9075e11241c644cd97de2fcc0068d7517f645948e6400d885a14441a883ff0b2e422c006800705521bcc32c86f10e6e1cec26691670b712fce6b691c917e52fbe1d083a923c213ac1c08bef19c239dc7398fef0e7a107426985091cf635a41088f470d3e1a6c39b865d0a5a154464683ff143e39d28f0c3811cf1422e2cb851109e610b41ee870d0e161974845400f86aa0114216800f0e220f728efcfbf0856477c8ec91e11add477e6b591df1ce5478673b91dfa2ca43728eed1651c1d476e2d091d988a20fd266ec293053633728ebcd0f051e33b28eac1e104a9474e16382610d1d470626891c08577084415d485b847a3c62429c8530f7e0c1c42d4a0f865a0cac50751d1847a457a8e7c4511531394e1398e52a1ab43f47f042878b4e0a1a841c551177d409e20d816b8a0a0da205fc1a702c102e605c816b017d3e3e2048cd89413190c08b847b1411352e04a90d48e1f0e643874b2189de3e12587c4cf09b6171a1a4c64f06911886118806f0c4117d613481db012615a43b185f501792bee16985d50bd1073e0e7818e86bb0d7421c818f01ae4312569c4e109ae1552566c1c1204d2ac67978f0893c3192c16a85e88d7f3f242ca42a395a62c841518ab113c20cb47dd83a1161d0a8e56682a30d7e2ade198832d11860cac55b88c495a72b34196833106561afc55682a31a96231255bc30111812a0684189c08d7f2a5457d42a3831208f455b427b9f1e30920dbc5130546080c294873b1e2a1afc0db800704f526de4db916f15012aa605a8274936f2b4c49991cf095e12d41e989b7015a2aa45c751cfa39e160456989330516149c3a186a31e8e26da8e7c4f112652aa625984b50086011455451cd885a43728e5c4ff226d2b4e499820b15a507760ee8228a39313c4886c2112219010602081c8a38f194c2ca51c5824606ac24a81608b87174c21a412b8b8a170c27341278256049a8e1c5d30c9e17a28e0c4df0b8d))) (q (q (ReplayFast.packedGroup 6 0x68c04982630cf602ec322872f06e60e7c811442f8ef6007c0d180b30f5a098c2b48eae864b098c0fcc56903463aba00fc44f0f961eb4059877b04c607e42c0801f0272135c27086550f26155c1c891211eb632d43a6424199b233141498c9a83f31f5c05987ad1ee21dea059c9190f9602cc0fc879304820c1e3da8e970f91090609c82ff022e1f5c320847083f31e6c3bd80b302720b6c18c801700423d143ce80e900b22e52059c7d703f224643bd87cb02720c5c3da87bd0be6190425387ad0652070c0de81bf0ad6090435b8735060e1f1405987b3159639a43ce43078b9a377a120c64103461cbc69641f98f36246409c82ff0f5a07e43c2878d0f0612b42b586492016402436e86d508d21c1c8278f4f070a1e4423f846f0f0e1e2c0918e9708c21e041f1842f064907e60fc87e90fea1ef43d6813905fe1924810900b0dba1c1c32f900883f309040fc83070fb606fc0e180b30fc50c1e09c82ff176907e609c82ff0f5a06f40df87e50c86404436e867b09720c1c3ee81f90f49090609c82ff0f5a3de43f287ed0c86404436a8f75159609043d24f7982720bfc3db8bb5890640223cdc7ad0f361dec12f87b68f3706f40df8e690f3524661e687d0889f1dec3de87b70fae1eb412f813905fe190c81090110dba1b5c3838739089e413c3e483a1073e3a5c5da87b492232444222844112312b3e0278ace9eef120c7cd4f699d5a0e747594f19823e057a30dc0bb0c36415433a40a7814e008a357c1a31fbd175e21a8b5b0bae0a0a1e5c06d006e0224280853907961562348c6af1e310dc63488370857b01a415e4e7588ee159c73a4f618c7e154483e4eb7892612fc0bb908c9d5f120c8414e53807637b606b841701dd2fb62d084151f7d14b686e86590e764362295c52d098214aa28cc519205d0d5e1ab8bec989f0d5c62746bf86ae1afa6e9c35720e10b861ab82e082570d5c09545f786ae17da1c5c3570715049e1ab81269b8b0d5c85f471b86ae1c6a08fc357023d36d61ab90b89b5f0d5c8154da786ae43126a1c3571ec132261ab8c889a7f0d5c7e4476f86ae3de207fc35701fd156e1ab855a80470d5c01144e786ae139a305c4770ace154431f85f11cea1dbc3054ce3892a2a5a64ece95099a3b148754bf58ba644fa0c2c18303091d8631f8760860b06841824bc588123aba5dac64317e91efe19987be97070bfc64e4a0986222822513c031144d2b2e12d90bc93ab41cc09c496d806237123f3c64f19c51d4601687508fb319244b6479ba2361eb23ccc06b210d1e5e1ab823b0f5a3f4a35ac25d0d691d861318f68827b067409e46fd8422374a183cb831b5d0c0618083068d0f1bf436c43398f5a0ce412f82630fcd0ce634387ac860b097c19f4245a0163ddc12242c587a21f42160c3010582394a09cc139048306f40df821e83f3070c0df82d5056d04e66a187b70f5a1e7412c82c51a8606f40df87d70f6a09043218dab159635440fc83390dba1b540ce813885bf06740cf87e484830c143db423f976a2f140fe8c1482731eb419481c3037e07046d58dd91bf6076c120823f05be1ecc19281730b9204e2162c2c50f561d843f081c303820bd4090879b0f5a076c6a187e904b206fc6d5830d0fb10b160e181c105ea04846a182c513aa1e64187879693ab350c16283110f6d0b163d689d5058a076c3ce49d58ec21eca162c1bf037a34fc0e18db50382369c17a812105ee17b474b82db1a861eb484487b70f3a1f243c982c508f6065c50489d5206a00b414984fb1f2a32026efc7b3159b070c0df8acc8ec3070c0df81c105ee0bd431687609a870d1c16b8b7e986f0b5c1a34b7f8f121e72566c2d3056d1eb63d681bf0382350c5664789837a06fc005442f885e1e22566c7ad159a3adc1e981bf03823ce23f1c7e508861f8a3f9c09521350c1618287b48fe330dc6f68b7e8fd7139426b8dde8e9b0bfc270801f0722139401084d7002e0da41fa85c70ece05643bb87f10fd61fcc2b3874c996b32d424a862320053b0616790a8959b02a42be8acc9d6f1eb410a81bf20de070479c90d3049e139426b8ec11d6e02442b087d10f261dec0028f890fad3ade31384d7002e3d6c1b4862f196a2b4c89087bd0f9200141c38c589cbb3adc6c182931cb93d160de81bf1cd135ae17a81751ad60bda74bc12d1d2d185e67b83fd19e118560d5849902bd184e30a86170c2525764ae8d429e6f0be417a854310c93c9e0ab8f2580da407a77dc41b1fb53b9e2c885930b393b2e28984f103fa14a2763cf8f19a5275632189d506713ad66be8e209d5f102c1ff8ec68903102420383fb1d9511d623a848d0902262a13dc27b19a53a5e0e181c10bfe0bf2711c4a508c1316662c8e23074e38f2743c19d066d1636323858c9d0b11f43b54e398c961782387ce490e1e38e21a2cfb9068a021a54fca9f1d5e3a8c1cb8eb49cff06748484e7d9e3e2a0a73bc09d23a939d638386d3070e3e7480b4c3f987e1ca268acc231a2939ce133876a9cd70fec6894e6985ae0872733c3112102415c84c4e658c9e0d2a72fc64f1fb917d60cd80590be939562168d06826f065c08b81368c1f17c4321860e9c0317545f94185830a18f215bc5d5056d37be09082f494930a54524493f895612a41f047bf927e1efa6efd0c30b8d0d1e327834693c317544f04dc589fa) (ReplayFast.packedGroup 6 0x43ec1c1449d9c4612724d4c1d90312063c07f877a934707c408f80ff031d263e2b98b35131d26760a88147031d19960618664933712dc22346658066199415e87bc932b04240c7498f87a2256a4c3c0d50b4d25e61df83d28377102c0dd8f4c92b700dc04449578b3a139a49cc3d1020524ce15590fa9233010c289912c91bf192c7d889e1116718d40f948a78efe0222410d13f0bce13fc6da47f589fe15723f7c0d50045182630186091c411fb6282841517dd1fae4fe88e2824f049c23147e981b2042212cc82104b2208a3f2c7e519ee103c67c47e5883a105c74d47e392820b1c49c47e18e2e111a2d3c5a705051f7e2fb84648fbb0a6c66c45e58bca173c14147db9fe20bda3ebc1a70e691f2e66e8ca0825308b4094903904a51f260e2878d0412082c60f42578f2e095a3e2c3b51fa91ef60268049031d038607085ad14f91ed62768f108f670bbc0c747b18a0a41e23d7c2170a26256a3d2c41f10b1100e21c810101dd10063d284011a5e103468944018802100c68d47a59a5234d23cdc5d515491e460cb82cb02211e366b08e4f04222faa3c5c391071e15042314665818619923c4c18f023e17ca0bec17d159d14660be85188f0f05f4773478582fa4472055c17d015514d60be853488b705f422d478382fa2a9a0e7c17d039d18860be862086bb05f41ae428782fa0a1a3c0c17d15451dfe0be87ae8b4b05f42d2459d82fa16723bdc17d1e011d2e0be913c813705f404d45a782fa169a39fc17d21251cd60be90968ccb05f46a140df82fa037a31ec17d209918d60be8fc28c5305f47ae45f382fa3caa2ebc17d1e5112c60be863c831f05f40c7420f857e2abc109820e879701b41e59134895f12bc4558443114d12be22288b2889705f409f8f2a87e30c440d2400d89da0032145c69b0cba44aa0bec28b02fa0fc48a189b682fb45bc4cd83f1136e0fe40be85af089626a4018899516be26cc2cb85d688970fc425889b682fb0fe41f889b7137e106c4d4916f133626fc0be873f22de24cc2258fac88e3045c238428ba2de05f4314863512661784145899d089612bc01491048baf05f44d48f63137d05f60be915a896310744ca449f883a464a0bec17d07e226dc24f866482fb175c25883f1136e17cc4d18995083e035442c817d131d17ce2eb84af1266175c7d68205051613c488545d78be6175a393c3fd0ed9175e2588af714a20fc44db817d0bae281a2f9c72709622b8451480d507e226dc0be85f313bd1c9e8b784b107e226dc14d8a61141a03540be89cb0be7055c7a5450d803a08da258c50d05220a3c2578a5122da2a32257c3f1136e12bc258916f0cca05f420f89ad13951436138850d0be6199238ec01120d517ce1f889b702b20fc455589b68a1b17cc286916f14d117ce51483f1136e107c25784b102fa26b44ef45d78066055c8b045cd8586255a286c50d16120a3c57b4557885a3d4a286c29305362b8225ac8df11c211bc472444b83b2288c102899a87e328d425a83f1072e0e745928381167a112c3938b62896b12c425a91450aae0e321f8c93307e212bc25a85f30b9a2c4c5a983a509de27bc1e980ad135e2b4410b85d7157a14ec81d823b0ab228fc27f850d16ae01142068f848baf24cc2eb916f14ed17ce39a871d0a762af41f885f3135e12d425783d3015a24cc56885d714a629da38ec93316a60e044d78b2d15a2160c10b871c8e6b24cc1f887350e9a2d4c2c18ad08e6b26bc49983f10e6a29dc108874b0e9b14042ac473592660fc428487350ab21d2e38e838116591c764998b5309d61c7239ac21715a11c76499828b0a4e1cec32c91cd0e4e2d0a2ebc0290e3a0aec34c85d70a190fc61f88b748e4f4554332467d8a02157233cc48308da248a333c3d10cbf004489845f382fa27ba259d0a31095112e25784b30962112c21689868baf3c548e843f18c6a0fc471c45cd87460e74589455789b212c425a91531efa0e3c2ab801922923e4c2e685d7075227a450389f309e6003449945d782fa280a2e6c557084229341d489c48aaf155c59283a913c9155e1d183a514051396241876a89c329cc65444b98c86123c03e813c889f120c0d2425f84be099444443398a124122183c73b1505087620b8b3883f3175c080843683771ba437287370cba323200bc0170f61007e1d48e28802f007c1e18016836718fc2a8907a802f005c3bd40b3987231441498c62802f007c10e80b3067207e43c48139038600840de81b3037e070400b81bb193603a40aa81591872356c1d48ad31abd06ee02b8055075e0c1c7038ddd19b203a4077815502b20fe46318e4b00be1db471584171c8a03340dd859b001e38fc1da8e36860f015c14984fb1b52331407783f903921db434c8dfd0cb225e416fc3811bfd07e60e181bd03b502ce566821d003e1eb40e181bd037e0b7c12d83c1016607e216fcf450f39087600f83c316fe113c3f5813905fe13940de84d709c206fc26e821d05ae0b7c18d82db060e1f5c3338b170fa1113e09c81bd037e087416b832083f31eb43ef877f0fba07e43f0442f8aa21a3a0edcba920ee2f5a059c1db1b5234f41498db2803f1eb4059801f0ef610bc0d1809304c6191438486ff0cfa1c9c3a580bb06e60ea483d442f8ef602cc21787ef2046007c3d68645089e1d5483d839d074219e2227c7ad0fde)) (q (ReplayFast.packedGroup 6 0x3e564d28ac9016a276a639cbff016a31ca310c7010c413e4e1dc818e9f23227418788bc9f1f0b1c41e460d8c8618327c4d1bf093538867108e1f0c06386a4f0c06713c13e1611e86a48d2302d43484f79890630fa751c1791b8a057a63bc84100fa20423f4cc7718e63a8c1d48e9e8f671fa43d94f7581ca04fc0be80229847088443d4431884e10cc21848e78efe021a2a9c4f50aa60d8243dcc230c8a239c790820f184619342ed887b069a0f341e78dbd0bce2bdc220842110f1239e61183cf1eea0d346de83c10706193470085e911ce1474008801901123e427bac3cd18453b9e852888095ef2bdc6634e3d872e38f2322c3cd020511c632284708863109c21484311975359e6b383829cd700ac5cc4dc98fc21ba22e0c5d71df916ee2e084c30b75023e85a808f153536460ce8dc89acf0f141bf4c23984621bc611888310fe2d1c2ed864f182221d26a4c0591015225e22188970aa22472611cc230bcd34567978f09086a10dc28f91a49847416c10740dd81ba0bea142c0d905090b3677382cd1a9111fe1418f57171d11ae23a847f08d52b666118e6b1a2918062ef859d0c012ac656c8ab0970734e41ff8d2a8c0318044f942e5855a0b940c747cb8f960a6c1478e708f9736441488d6682a72e0c3e5414982a605240c74f679aaa10b46ac4f63827205548dc4d1187a234440b44f61829e05140c748979236110c49247d18eda332a12ec7ad0f3a09743e840d981b2225a7aec5d701dd3d4e2ea85e09e8b11144704d11800a0f5a506cdfd0255281e5038a0d07420e9c6884f3789e2411a795c20b0ed93ca629e838c9e23137c1c64f019d3a137c8ec4ee791ae0b3c4374ecb9566168c434c0dd01b221a41404e0d9c1a331a712c8db0882237262ec53d072531567b390b4803f317462a801f1c49317662e83a3074a318262ece49074e31726e9c495218131666e98c589d3735443b68e129d2f101c6694e6987fa33423a6c5390e990e5635d8451082200748e0839494df29bc21449fd88a20d5229ec53d13f93916268839087db0fb41aa4e23800a40340b44e0d99360a6466c4e099d9613c48224dff8e9629a26fec5430a7e27ca6f4c74b05b10cbe19785d50a6936a62ef8da89bbf19342f04dd39ba6414c6304ce5a37e33942504dd38732374a6eec7bb07220e3c2fd89f29ba70e8462a4b639ff23eec67348e796c60b3c16488e69ba3246c22089149b6741648df82389b5f322412a4ce99a160a3c6744da98bba14d40954d8f91c235be22188dc98a7383462983a51c150d5e10a8356989f08546274983833a260a4f4c56f13d1359623b8f609a8f434c6e94cb58b5632d2094c0a10251085610a80169a87114420784d10726007426983f48c6b076431a4d3d8a3e12c24c1c56923a5018e0dc80628d4b08143524863a13e260c4314d2d853633fa56cc407081634d249dc4270852125c1fb48a985360a446b7446788ce119420784a4914300640f747df9a8e36ba373c467081e1f7a2a9c6e70aa517362e682c7059624ea44bc0dd031d221e56c83a713a5046e44b88a91142221c08d88aa8bc7192c2f149838916123c4c1433b861e0cea348c23d0d210cee321833a92b3415c09d430186022562694c55b087130fe3208c3f06e5349687e81ec8d7f192c35f4b9391ca2e4c46b48d58d5223523e6cb7f0f9a241231cc63904fd344e2b98df8996b0b9c1404c8d80ea0e3a617c0810106008a616c47d12252fbe24189048f030b9c3c047d786421f5c18d4bb5820a1c6a5d6c3211c112e4e188883a96ff0c3c186884e8c1b183419e4b75806e036a5b1c875058e21c2362c1d903da18d60c4863488fb11f436248b5a15e10541aa4833890620ca092c2fb024a169c17b488d89fe2a54446489b85064102449c89b1139224645a84431179223659689f2841f083c5d64833891e20ca442c88d11222254442811b11252d7e6a98e2b052637f2434c32d031d1dd63ba8bdc88d711ac4344b578bae037c2134245812e091248cc20512310ace159810896a7056c802400f87fe003a2a5c54b074235925a1c4850ed52cf66a88e1d04222f6a596c5370ab92c9e2e98108964b03946d39170962713dc6f44b0998a201dc7024af7821e2e52570c07323392b4e0d4905e9137110c44d4a6182aa296227cc4f909fa37446d249e180da0efa314c62914c118864f0862095a336d42f048dfa27e18dc46f471b81021c6a567c5ff21e91e1e27f87870b8d2b363bf808c9407251c1c149e98ada280a119c01913d1062e0bd818b018908c611882331597004c2688f128f37193c3cd4abd8f7a07aa55ac1a702bd2abe31a877a95571e2c3b34aa7964e0a0a552c0c30182063a551c33104a2094c0248a68951b01240f849a38106268a53bc2d90fa526ce0e881d3002226ca52cca591e9529ce0d190b094d318d40f841f99eae07e22e6c5cd128529862fc84e694a3137c11b4a4d85d60c6a51fc38307863f5251ad14d0bcd28a601a8a9c9447037c7df4a0d97263492503cc2d18660e64617457b84761eb42bd8577140704ac8c049fd8a8212c24f9c5dd0bbe12c24f7c53b09cd27a600e8108932b1cfc0a681411329279605483d293c30ba40c749df934a272e55a8ba5160927163e990d0836f13b40db49bf89be0a0a4dbc06b1e6e08c24d9c4cf03e126be28f8d8e935b) (ReplayFast.packedGroup 6 0x18247284ab59c9218147254283928e0a0a32dd14f05e90a0e1418a0714de0f141c78acb071907761a880450cb5011e11e804703b9287627984eb1c9d0fb65c3807717f10a0e1e881031dda35b41e78dcd1dda461c0c681a706362174550809b05aa0a0c74a8a068507373455a849b0706217456783ed1eae0a0c1aa8b5687db373455a91710706126c1f6837f09b228745034eeda1763a9c0c6821b03ea0f440568b931fb62c84769c00511f624541eb826111913a9e85d832092af42dc29447b984363e92039c0731bfa08da177c5050bbe37f44ab41858f723bc203ac3bf00ea0bbc0c24e238556445c53e4e1b87a2388a60bcc17109936ae70d8e13072e385a4dbc865136e137c43444e189c234ea27cc4f91f19360e0df805100451bf67538eb30dfa360a122c569048911f603a839088bb11f461642ef88ba0e4a142c07305de29441424b2197b636ac0218e1317b62c8470e4ce985de3ac263acc751c992eae5d5828f05362fea5c9c7cd172532366748ca688b3116464646b19f860e84761454b8a961ac26d2cda5190632541d18c909b4b369476983a51de936961d483a71d99188626984d10c42226a4a8c4ed0b71014e1558052925f13c427684eb1b49215e4a18951125e404c42b4e8d9df20a4c7464d999dda36641498e809d1343247dd82370bf6117a509ca13183d39e66c98ee1052639e26dacd9d1dee0a4c7444bb1865637340b38abc8d030f443404823833a066c4114b5b9176154445e4a1f906e432c71c4775943e1dd23dccbb10f710f9e00e83e71a5107e65ad81f89ad70a3c6624bc5800a475437047cb8f962f125c5c0050dc20cc42584837906e040a4a9c31b171520de6da8017106e0f0c87e8a3912a6275c8cd49dfa266360241bc38313d2192c1e190fd12a642bc17084ff1b52223429d8331030605ec79891471f4620da4a9c38313be0dfc281911e810b005c01189530109169e6b585a688fb11f424489268a87022c01985429f231e2c2304db5947236d427f85c71b6a005c8718e5ba1fa36a26dac103203a0f348cd864b1ea63fc45a342519ff62a341284daf8126025c4094d9f970a0814623494d929a110c4a84975894e12ac25689749b0300cc0774a3f8c6a07ca4efca3f043d1ebe27787ae906f05744ef48339f22225235fc8331b3e20da259c6bf096534f60f68df91f4234f2632cc65073e36026cfc48511792e4610582171721178e6da85e293df2e6c685821119410dee1bd85f6935336d42f449a39b3e34024a9c11f01c5112e0c1844a8f5f00ac3d746bf890a254a2ecc2151b5d11ce31184728a7f176472d43ed82020fb226ec4dd0d7d092e29f824a8fdf070c3f741c1838227ba162c2c5002d1ea600b83d10f5121860d389a2801f165c0074665a1f219921b8c35106e11b9e2fb86e68f0306fc4d4444b82ea112a239c62f0f0111ae430846b08e537864828de1125131f614a916118f941a6468881f04c624a203cc17f030e01e237ec6fd180d415e1898882a0ab239441d848711c1414e07380e50045037614180dd05010fde41c8263109905860b0811d02460fda826c07d10293e567ca91bf16c5411e14384b0a08b001412886e0a077206c492826b1201092e1258700a0730a446a64ff79fee258c664502f9912094a14ad02f052a328414b8caaa05f33bc696cd2d193d405e80b8cc6852b0a5414c8d0ea0570e0c1e0837ea02f336414b8cc89d63036413f4953891e254a72dc37b0869360672d8eb1052636021accf0919ce0d62805c4ed15053f161c08b5a9eeb391c5f28d5b239238c24bcc38112f1368e713876d1ab935ae196827e8bf335ac17d85f905052ef602288cf22f619a6260919f0cd1262e0a58f7492a711e44c547c985461db44a946398f92368c7e28bbc849b443c3c2824d0c713fc67f3800a9fbf04cc6854b5789b60dfa49dcb5712752ec610b820b17611ebe3d7834e9fb70fe40768ae29fa719345684f959ff241646734f9380562e4257cceb515f235341488d609e63087c16a90fa9de3354c713821117b93b46155910e9d4b3d2c60dcc1b01a2034c5524e159aa238745ed91dd1c292e9665f8d011a162e6c5d28cb0881b10346804bcd83c2087a564c1f305aa07ba4efcbcd03120a8c5648f9513bd3a7e0c0817902b926b610f82d513591dee10f82d50ef5379625089c69b83386c6e08c071d3e37945d28eb29cbb15ec6eac79704a5271e6ad8e4704222f92429c853138d2f36195832d0601271e14d8c1f03f63752429c29b042207f45e647bf87822d02180c9c710a61efc1804359976607ac6fc8049077d029e78483591fa9028e05180a695272a4c7c94e599d060e6c6364bcb8536346a445c013111501e603c855a978b35fc72c82931d4916ae83a8f050b5642525c5c28102a52be6147829b17f60844747486b80362e2a26acd830eda3a7a240c48109a916a67988af885ef45045e582f689ab2f1476883fd1de10bde17b82f50b521352433c12308c111ce435847310cd22a64548e5c97572ef41488baa817301f405c4d9f98560e6c682457f850215fc3c24427884e3d5c0a948a99152367c1478e8a90d321a41414fc982a63d5c3bb4fc387360e9c77445418a823dba2a1c14b114d14360a8814701550a1e2a182f10a1a0a1a7d6c01920d13e7640d807d10953e6e2d785ed1ef1))))) (q (q (q (ReplayFast.packedGroup 6 0x15442c084830c82027c3fc81a306e61ca439c82ff1fe6184c30f85af1ae202dc16b8098813f1904241864f07a206b485d884d105615440cf83730e561cb4363874920ce3db41a582bf107a0bfc07b8ff30c3a187c0ef858b0402326204cc64f224e110c42340918a723b3a010c0910d6a217404c80d706aa008204cc1ad018a1e746d34021804219fc25b8099022a12ba04cc57f035a1ad4062809f01ae373404c83430cfe3e4417f84b707a215b235aca610afd19fe8d88343812215fc0ac80e923261c7420e8a2b06862e5c3928d668aff06b4732444b8182112c5524115812206b419580e51b4e193c062809b069502460198039035a42ec1698bb1001615fc07681ad0c9e0b4c85d8033018a02441958dcd10ba2a840b380110d6a0dac28e886d10ee20ac4388329095a3d3c0c980f70e1219fc08b811510fa21cc7ac908d17711ad601d83828aff0f4485d8103006600e41e8803b0d6a0cac6e681ad10ba2a840b380130c9e0b4c1a58f070afe2ec40ac86f910e221bc44188730ece12242db82731bba3a2a37ccbb7080e1dd235ac03301ce0f448b8809102ce0b4c47488c9122e21e448a863f0aa21ad2140c27f050200745284621882624aa2b6c88110fa20ac238887e8a2f2d3c4ff89ea808f145c023443f87a20f34401843f1002005c32584dd0b2a15b417084450ffd10fe1e8864b0b2a005c1e6880313d210fc3ff460989260f8c75b84bf0c5a23d22c3c8eb120914967018bd70422353226acce11055119e15881ec877f0efc7ca8db287cf1ef44d7435d806e216a05fc52518e9026e0aa8ea4809f02fc1f3804f08ce188409c86090286069c42e84d51542026c1c180391e2614741ae85868c130f9c02781a708ce1822310c467009e0f9c05f8e531f6a0f3c310841d1fde3edc44583c51c8918860d386099b9a058a233c46707ce02fc0a081a7009e351416a90bb1f6a182401c8f1310ba133c310809b01ae2e3c6b3460987ce119c0d3804f09ab35144d6446787ce02fc0d3804f1a8a42ec01d8fb508ce0da482e80ef09a24104380873e88cf3ed44ea803b16490ce602d86f91505013e1f381a7017e00cc060844b010205542eb8aa50272008c02787bd043e0ce41c143e7a17602fc076871d079e3a9c09c83c51f6a2e4c23383830a3a135401c8fb31e260f9c2c3c4cf1acd135605f83cf1d4e42ec75280ed1f6a2e4c23383c509aa104c42e821f06aa2d0226ac0bf079e3a9c85d80ed1f6a2e4c23383c508460fe40fa821f09aa2d041f184b288cf04e438e80ed015a0ce4729803b083a0e048b08127096622a437e4431833e06744a1440198c60e9c71542fb89620ac445942859202161c49242618f6e09841624283899e134c5534109809e042205fc939017d091647088d709ca2392118c2ad050a063a05fd0bb017d054e0068d58817f0f3c11880bf057e100416a8fb52302030c060821f037e0f140a9805107023f5438d8b93086212944318d0882a7087c0df83d1070600dc141824503c6403438d846702a6363a122c245136e048442a424583b236e488788d502a61fac1224283870600dc0df8acd10b62e4c84e808d02fe0a0c0f9806b05f6136c4a9428385060e0a233cce91d6207e43de87b285070f4405690550dfa0a0c25084a510ae0d8c1c58443034a2502212c62f0f324032200c2310186030405f821f037e0f1420080510a420dfc38d8320880308c406180c1017e087c0df8383006e469c55287bd1f6a46042008b3510b61dbc011815b01be1094488440199261dec26c84db10ca4564820431991a224141308928854b0a944814231879e02fc118821f1b9a461c42e83c523022e4c18c900d1d2a10041c0854a88033ed483283831b1e2444233815309420384212431997260f44798906507923432136c58304dd08c61368231013a45c418c82e323024032118c26d017e087c1558cb51b9a08c40d7864d155d08c605f821f04da038479883d110ba10dc11883c9912e42b2118cca91a3e08c469b426d90ba09b404e87d684db373405f821f1e6209b40d7877b0a3e377a136cb7d04da090417f81d907a20f14122c8d71182238c470824511b109b61e880ad0fd609b43a28703057609d46544283928a06944a74231a3922e8205fc28314a602fa0b0c161084902fe85d80bf07f218241418035043606f40fa80ad0182030c4a38f1309a2134c1188865152201ac1eb862f000a2c845c981210e6a0be407f91588463134c1fc80ad07922c845c98081046210a21e4c4d307922e4c46a8def22ee1cd21e4c0ad174908c64ce855b1275047660b8840817f42ec3048283006a086c0fa80c1031a21a478984d109a608c41e48f6f14f202fc8e2811d02420fd42008963144529e65c98a9e944702b45658b20846300d478984d309a2288c05f8d77023a048c09083f514f208c45ab840112c636aa511c0ad011a2e4c0358dc110c72b8c43148698506182410d83cf006a036c5528f1309a6063406180c1037a129424d80810ab603fc5118869237e29e41188ff716af02b446a8ba48c131824141917508520a0c06186091f46134c2689175006a086c0de8bd90186030419087d7063602042ad8a23080243247b28bc115970f44769460985063e8c269803502b646bc18f81ad05a20304434808d00d62b3c1e784a0850724e414146078c0e) (q (ReplayFast.packedGroup 6 0x75c4ef84230066022403684d50a8641242698fb52036452c21983828aff44bc078456d82ae296226ac4d521c115560ec822089ab075c26a90e321b51356507813903ea18ac0bd8637006601ec87384d5097e222c4958d29122113561fc84210f9112be1028f17151111de1e8855488db0ebc7b743f383f20fca233c5511ef1119601b919088a711b423b88bc85eb04842d582f488773c0c2f243f7809e088a1b9c5d30b861ec42f0433f805a07f60fe8e08866b18b4312863508cd0c163bf806b055a16aa106cc13041a3a6212bc65f0a1a022a116c01d002608b412b41f78412233a0e5c4fb00520a6410681ca8083381c1828d75066a36ec0208e711d1e2fec2898a270d36197434c8f1509fa07dc8af91510ef1010619a8dbb060a35d40fb8e8f17f60e0427885130052010c73d87790082098c14543359c0e3a3c19a858306e50cd6182833507ee3a4419f80ad086f20dc08a43359d1e0c146ba8bfb05160cd21fbc3051aea3a3c1fb8e7b05162fea1fbc381067e02b41828d751c0e3a3c10584f11ce225b434d865d073244ac7418e7b1e560e9c1d18c6d1d160ed47938f7d06b711443bb433f860a35d47038e8f04160cfc738896d0d3a1af41ad8bfb057639ec5d9823b04de09b41b9c58102063a421adc3051aea381c747820b067e39c44b6869b0cba2bd4111804f106e032c748433f97f60c146ba8e8f05760cd61c08e7a865310b402288cf0cd2016a145c4f104220a2c7a34305860a251c738832918da00d45298e9107460e647458b531d050ca603d89471ce20e9c72c8e910a06265a182c305068e398c1828e571c0e001419a8ced228e3a3c748858321a2240a182c947060a2bd480e8307809e20da182ce8f060a251c7384305860a2bd4183804f1f490c1e74884f5060a2fec7d2821b1b76381c2c186a5145208f46f143059d2201dc63642c988a24162162ccc90fba326a0b9c2c9020600143298305060e05cc26c853b04a105ce2c082c502e62b42183c103000a194c1958581058a167472d89d6860b0b2480e8d2500150b260818653065640741e8800b056214d433e883685830ed41c1427197963402134ca9115c2057a121c139176a3622113c43b086e189431684650f05077e0b981028367123c242892682e7140c08a812587a2140441b411d89a6133c4358a7c822b088c43d41119eae43247af40fd87a2287a07cc00521a21b8207ac74b164d027e0ab85c0813309cc46d40798cea1bfc81140578132015c4258079109a027c3fc8443088a2ba442388451082418c1358b932146402204cc09901f2210204fc09f2176210403c80f5023a1f1c07ccf8f1082213c02b884b1726113a07ac09f2176210403c884d109e015c425819f1d5e13942b480fd0f8e20e204fc079109a015c425884f0c82067c41580991082023c36e872f1eed026603c884d00ae212c4278099109e015c04f884a80f30f4407a90d1011628e487e80f9108e174c32583d100ae212c3c98445227e1784422883709fe07041b288b506b601e207cc0570886212a05bc2e7063d023e13382cf067d015e0888057079a0f044268843011e02da02bc84101f20f3c3fc819d00ae20e441d884f21ae1b6c3a481b306e503f641e8f8f0592210485d882a816f1dc4415405780ae211c0b980fd1076089c16a883d016e0f3408a8841109a364436c86c70d9220fc83682710dae1ce44278b93064246fc6b2884881fb193405b8057108e2fcc2f38e011f62173c2e8883d1082067419887931076077c190812b109e049407e822f107d049641d883d01ea037409282c1107d089e05b8841057e38047c74173879e1fe44158059016e2104167837309aa1fe442086470fe605ca05bc0b702e70f0442140b783622f6441583cd109a0444047c19b04d2016404a80bd0cf61d54427863f0aa242d202bc3cd109a0f3c1e087f910860254427863f00ae06c45ec882b016e154462a8a1680af0f344268057109e18fc1e787f90782210c04a819b10820454760882b044e3e3c1a14057879a21341e787f90782210c2b38095095a066c2e9879510720fdc194808f1082191c760882b17e60afc16a830504861fcc818868f107a1b7402a805709d614c407b870702e62a6c0318306811f03d41e08843079e1fe42e9864d06562a5c258884f0aa218fc0d9808f0eaa0dac73a843508a62122217c42517610dce1e6884c8687159c2174115909a21041358111879e1fe205dc68f0dba19ec38391a9017503d608a83cd109a03d4423811103bf11044224111822a0f3c3fc83c11086066c8c085af0c662fcc15f80050ac2213c2a8860b0d1e21248cb884081eb04541e08843230216bc42686270c6603d475b884f0c16212207ac42b022a0f3c3fc83c110860254426819b0c662fcc15f80050ac2077c07a882b05ae21043238e7f0d1e426c36e84eb0e0e0ecc73e90dc81eb02540cd82bf0ac2016450b86770cea1a1437f83b306d6419407a811083bf04541e088430c662fcc15f83cf0ff22134818884105ae20ac0768059173d045642581df109a067c08a41df90961114422879313d1045600285611d5e213a07cc2cb1075026604c87f9090619040d183730e5a1d240d988390aa2160439586c7022a3abc85a861f108630fc05485af0c9e0d1c3f390af057e20f407c913b0bc1045661b80b68133) (ReplayFast.packedGroup 6 0x3fac0fa81fb041a39e408e8dca830b165c1d48edd0d321a7c38587370ee63aa40ac84c900ee3d241ef41118702304a086c3811dc103c61c08d1c8193014c4a38c4280c7350c207836900260054780405d89ee1c4435181cc80a727e404d8381186200ec39e8c9700ba0a4c14c829b18d231c463c81c301aa07e42398063083a105c06484df01e20fa4088812702fe060402940f181aa070c07d8393003203a40a68995055a1e22064c0d508e63c1414f8ac108c603ec074814d05c9018e39e8c97052631a406a803b01dd01761c08c87030a1cf464b84f700c601740228b8c80c713dc1fc841d082e324464786030b2e16fc3ac875f0e161a8c1ee8003039901761c08c87030a0d440e281b513ee0e148de8b8d09a2134c014810f039a31c434c86ad0cb23c541b782a901e20ebc262851518d23a541c88c4d00ba018c32b82290192025c0868b0c830b10ac2168c8f082e3f0426991bc813715fc1cc83a1011a320c39f86b1038a30c420e803b0e7a3fbc1c08c9709a62e346438029021e31c404d86991e2a03c46348599083a00ec5c6802901361a7c39b91930c4231e464783ff0ee503c606a8f0514fa0a843f8885f1891026e27b8f3d039a31e41498159099231a2046c57f0732023404d8ed505461cfc0788d1718361e92078c57f0732023439f81571a2d026e2bf8399011a345c2bf8399011a1cfc35884f70546055c60d885908263b242cb83f9038a303c014818503921a7c39b877301363a82046c73f21da02345bb8c1f21da0c1c20e815718363bf2046c3810e7e03c45cf86b109ee1cfc0788d1d006e15fc0148045011a0fd41fc840f1a56165c216872b0d323cf4685815b0e99023601484f70a5e007466a820903ee0724046869f0d3a04bc0ad86d10e8e342c3a7829b0c0a09ac18a43f58e7e3ccc35884f701e23474022810f0afe14bc3aa812f02b6342c7cb829b0c0a1a6434f869d0cb21cdc36887470b7e0c543a78d2b06663efc1fa842b092a0aa41b78515206207dc218858c8eab1cfc35884f701e23474022874d811602b40fb8cd481e300dc078473f8afe0e7435883991d9a0e84648803716ce13dc39f873d1dee306404d8f691f2e0a6c302869f0e6e16fc6f68eee8e8b00dc20b8369099e2e9c2a1473f8afe0e7469846b18afe0e841cc839d0d623b3464891751b391cae32c870b06de0e1c1ec46b18afe0e841cc86b1190615b468b46b18afe0e641d086b1006e1cac078c41d09aa055c60d80f08e571cac2bf472d971e3cd2395c39907421ac48ba8ca68d633c3c7f78c308aff15fc64583a91dca151c3588d23083a00ec39e8fef031a464c77584e91b2e305475686051f2e0a6c34f87370b7e24ac77145bf87fe16fa2bfc57f1d860e8c772856d1a4515fe69189471b2e15fc20b8ee3083a3b942108eeb182a2d24014809b1d5a3cf444791ba8aff00dc0c683691b2e0e042748505182a3b64022872b0e5a3bac77286030812348c2bf81551d5a0a6c4a5472d9db201143958d2302ae15fa395c0ad03ee38ea392ca3b130d023e0ce808e87cf18dc1f3454389aa150a143c623050d1c6e0cf882288e718c42394709953a19fe1e8867e8e0707c426d81bf099e40bc0f547018ef6088a37fc1bf10c11bf6019898a814f06fc05346f99e62088a364c1a70e3519960608664849b444412642878c5e0a1a361cf9f19c91ad60b88c7e8d4b015c03e87fc8d1f013c16c46698a02265a1adc5c50bcd09be24d8d1b06b634ec13783a7186909be5d1835b1a76336469c85830d1e126c68d84f504de293c35282170cd20e641d18cab1a4e34d435a83610f5e1b9465b865d043644ac4568d21058229bc64e8bb28d6b0fe434987768d4b33641ad8d3b0936346c5278209074e1db461a839907f21ddc5588d270d2743bc22884df01f60fd457f80de8d1f126c68d802b174519fe0ef90cc8ceb0ebc1b7449b97460c1e66c8d39042e0c1c61a803706b634ec2758583093602b41c08d2122560a2c39d8cab0cb247346978df51a6a0e748c88d26893734e41ad8d3b0b0609bc40e8d3906b634ec2c184eb042e09bc5278381079e3484895873b021e196467f90dd009e110c45d435b84de040a183cd39060e349c1cf8d3506b602d401382170576286c655842d1bea34ba183cd39060e34ec137874c860f1a4c1ad426f974609bc69d8cd9060e30d469c86931a420e9c33a4437808a07da183c4371a4e09bc69d83070732346a183c26f1a7634e42758ba319b2085c21b8d27060e32ac2c083811a4244ac39d8659239a34bc1ce8df51a6910de1838cab006a0f448c84307860e346c5d185811a720a2c1adc3811a410c1e66c826f1a762e8c10483991a4e3c2c1af876d074634d41fc826f0b2a19441ad849a84df33641378ba3042e34e2137c26f195610dc5d1426f84de294c61a426f97460f441378cab19b202d43fe8947060d09be5d18d39038a0f442c08cd9016a3f1c14587fd0d3a348411186bd04de08ec798467789de085c87b8e0e886f34e40e28581051634841c083d1086d19d61c08d1a860f293c1838669821e33fa319c53908a23a741db801d07ea1e0c269859321d118760ec81890d860124026899c8c17393c71b8d6105162faa303c16500ad17960198088844f008c0be855b15d6089a2e0ce210c0e2ad22d5c3a31c79162e0458157128e))) (q (q (ReplayFast.packedGroup 6 0x34541cf8c5f12b6150c1578232801f35741008e2717ce00a414a8e4d070238cc66a873d0f1a014c72380631e4e390400783ff1c060a4c02e8a5680a70804713803b052a39346ae83a92322014a14ac2010cd2389a100c2011c9a0d7c136c837041d08061d383a318be391c7938cd482233354088826e83ff01bc45341d1881609ba05fc00b03a2081c0ff81f5203a0e9c05f41ff83a2002c0fa8201042e07fc7908dc68403074400581f504da08047908bc284db002c0fa8f21181d081e10381d1001607d413682011f4a2e02136c207001607d47d28b8c840f074400581f51f4a3eba0e8c00b03ea081c0e88fa518bd074610381d103ea002c7908fa9203a0e9c726420783a207d40058205040e3e94623420783a207d40058f211f5208141d3901d1b6107460fa800b17ce3c845ee81d1006a367c10383a717d1081e00581f5203907460fa81d10015079e87d8f2f1fa905461478f40828f01bc30040479a1605446508b9b005227bc8ae869b0cba054465089ef008e343427b81471a020e045418d0282a3051c4a38d00828f2e6c1038ca1008e343427a80db1992342c1d3858318560e8c1cc8a291a12341465f81471f0a32c430e821b04d9051e611806f0272011c06d8207194233246868d0b074e30ac1d18d090732341401a8f0b00da0d146778087028e054451485830c3a09b414a830703ce03fc3c083b90a190c1e66480471a1a342c06d83a31a120e9c615861d073234142c190fb03e6340c26c846d0ced0a560f090d1127909b67bf84cf09a20c1c0f742079992082403780471a1a1c9c3b683a707460e6468383f9185634243498d0481b7332403780ad008e343409c8b9b040e32841368d0107460e641d38d091a0a30ac036803501b62a942ad8d0b0056011c68684f50b0609d448c8d030f8a32c2136cb9b040e251c6504207808e343427b80ad005208240e4869d0d7a081c11d826d1a15081e05680471a1a13dc21b8d03021e33bc3bc8cb121f60b545d9406580520ca2023c32b008e0c0c6778d0119920194571820680cb0cac0238303229a0452023ccc9006e0e041e58b9b0e12342c6818d05042e32fc0328533008e32c45cd91c919421ee40878cee840f0a541038a5319410a565298294865730ac5cd8027199202d41958d0513460e7c1c08d091a06342c15d82171942286c6fa8e54865714e43348b9b1992342c10b8c2b0272340418183a51a121fd4137832b1942140c2f18558865701bc680876d13460fe420286331a0d0c0e49c88368547077c2ac429f85962564743423da09a015a11cc9690aa2259a101cca91936160c65341b780de00dc473418b89ee13c472641898e5a0eea0c1c5731f3105ee0d482d880df06240ec806f21b6087c871406f928e05ec037818b13a501be101817b00de2b6c0eb817b143101be0bd8183158e01bc0c481b7158a28ec50c4203854600bc037818902f6060c563820314b6457434d865d2155060e0bd899f03060a8c11c8837110d08e60bd818b89aa28620c1c06f0312081415180ad008505ee31d862b00de05ec03d84d5125a294c2ca818904020a8c318863706562e2c0568043132105ee198832d02f608e41518aad0a2d05ee86d82a3031605ec4e783a7106e2b0a0bdc189047a2adc1518a9513b6269405a829e80df2a54582832d0c7606240ec839300de2a540bd818306620cac56a8abf047a231446182dd06062bbc02b8a3b15010e4e0c4832d06620e4c03d90df13822b5455f874115dd0e4e5b882a28087010c01584ef0a26255a099c13300ad086610c8a828267343461981331a650dc61608e9486cf02d403f4351816a393219cc43f10090c5610287b4860f3fe47b742e5876a3dba14fc9cb031108360228338839b30c46988fdf00ad070e2978370830b0abc55e410d99aa04345ca803d1df609bc6fa8cd10702333466a8511239a13b432c873b22d214a2088c111199606143ae86eb1e9a2e520c2c1850a06335c0888ccb053e00d40e181cd0c06334c0ad90050732333a0e1c185041a0444665840b09d2140c66b85af199218142dd85b9202e131c2cb81c2853f06142818cd702220a361148cca841b0444665840b09d206142818cd7198a16642de912505220a346638cd319920834114c3a7184908367d282d7235d07360c281111996102c274850319ae13442dc859719a20e9c61283a30732334c8778cce838733447ab80e1054232b42578b94830b04442d781df0a150446284810d99360e04016cccd23922e52007c09b030a0444086802d018e0354007410d830a34ac01d81c2805b00b40888367021a070c24d410d805a03c4064809b06ce04340e1c41d20b904361ff84f7008a043c67d81c321fe07d40fd811d196500b604d818501e2011408880c91fde00b4063849b1a562e0c0878cfb021a070e21685970d321964385855706de0f6465983af08920aac4df838c805b3fbc088800f81e20114064802d036a026c24d8d2b1706165c007842d00be0f74660870d1d2a1bc433a4185881e02ba088c505083625f439e8b9f01e2032404d9027002a1aec00984570e7a34ac03b859b019a026c216810f19f6291408883e108920edc4f941118e221a8c086cfab19a903c6086873d01e10436064838101360ea408680f1022200ec2798edd1fde10742848d431b263b6c1ff818521fe) (ReplayFast.packedGroup 6 0x2bc58c839d1622180c12184a9094e097c248812f1e4a0e4a12fc1bd0afa2c8c0578b19073a2c442dc89e304be090c39186a30726162c79281550c010e4e0de86590afa2c8c0578b19073a2c44301825f095a046458583b5085225c212fc9a7037a102c05789b504860e4c2be81bd0746292c2c58a870062097a225ca470b162a121c9c0af0bc5090e0578243134e15f42bf4243815e16e42be81bd095617cc4f18b23163228b406180c10c0600cc1a283930bd6112c121891c8c032bf453645f3837a102c015825f0379178e2dc857d14020e8c4fa45d9879e0f144b7457f936a0e8c4dd445180da01ac2bf40af815e11442b68a2c8baf292c2cec399146d1146057856d08a212ee015899288a316740de43cb946646b452340af8b72278c4e185b9015e27240de80310b3902be2dc80af13e21c540de40af8b72104c2df80af0bae27b2057c5b913ba104c25484a708a20b240579185076e274417b89d907960b7425d89608baf16e42be8399140116fe06b8bfc8b7712b4253897507c625ba2ccc4ad095616ec37985bf0b322cda2dfc4ab094e08ac223917f165d16ee25584a70fc116e62dc857d037a16ec591838116762dcc4dd822b09da196439d8a8303ea08447908a868b7716e40de84ad095616ec2de8b1d166e26e4022836f0de619841d08b4b148e16fc1fc83ff081246f45ae8d4316d116fe8c18b5d00c60ea45b445bd87022c722ddc5b9037a16ec1c085bd07fe10245168b15163216fc1d08b108b7f0ed45b58f11230916f62dd8381037a16e425684a90956129c22387130e160e848c18b11162a0ed41d48b1908a224222ddc1bd0b7212ac25385bb161616f422387130e160e848c18b2b165e018c1d48b328b7b06f41ff8409165e2ccc03183a1165516ee27984ab094e08ac28886f30cb21c5c39d8447074214a41ff840903ea0e0c79085bb042226c472989928b7729d453f806314f516e60de802f0b39169620581bc854714e413a82a28b3b102c12f459986de01144dc457f95724684588425f8956129c12f43c7895a12a42538909078e247a12fcdc91d55096e12f889d04b624c22bec275020506f60de8275895a129c1e683c3121506f60de810316f506f64de857f07022ca40de83a7140906f62bf859916aa0e04594857d151606f413a45998afe0e641c08b288aff2cfc4de84ad095601141b786590e762de4288910715b915f62be8a050b3215fa2bec57d15b9046625684ab023115f62cc8b2907322d544de84f7041215f459f83b51efa0e8c5b784510e4e2d922ccc9bd005213dc5bc82110b321a640e4459996f212b432c8e0f07022cfa2bfc3a7165115f601884ad0956082402281c90dea0dba13acadd07462dbc01a806d0afa021c05680c304ea2cfc1da82e508b2136422b817d0ab60dfa13ac02b04ea2de22bec15704dd12768ca88e288c70684807433b8be20cea0a3d1c1028d113626d889a8657118c56842ef87aa1132062ceff07050266062809907a224543238879011e1b74397819d122e0f3c7bb8912813303143d688c901321672127c9470445026604c8917000a0ccc56581e10b3202741e78913049e0cac8b8826d00ad093e48b85af087e236c2f68c2d1fad026612785a501320bbc10d81e3013a07d419983bb0afe0c1c1908e9a860f13148b842ef843607d4199900d087e15fc5268e9a8133169412781e50a0a02641838c8905dd02662d2824f03ca0264177900c8133168c2cf824f03c20ccc1e8857d11ee15fc82087db1bf623cc04c88e8849f087c04e824f0cfe41bc1e785070bb2453478989470b4245c46e6801312ba127455545a58446075c57b459d809e179a2ccc2c711d115fe48b830f11b5031646488fb0afe06b404e90bb018a193c1a584251eda148e1a58523234e16361fa84488aff06b404e90bb018a193c1a58fa5084a3db42ac83d1002211241eb824f000a19fc5ca8cd71ee63b9a2acc535006603121efc5d30afa3d541bb8ce702020f7c2e14557800a094c3704543855632d2037c06f0d2514f6037868e830b01bc0c2422780de089a29ac06f1eb90c16037830487ef01bc1fb409f80de027a12bc06f04ad112e037844a848701bc121404f80de013a118c06f04610bee03782fa85df01bc177407380de01ca297c06f141914660378eb08a2f01bc823451580de34f2289c06f0df914360378a928a0701bc38044d580de2672143c06f050d13260378c5c81b301bc06c414980de0522262c06f0d9112c60378dfc895f01bc7b0449b80de14f223ac06f1e5111ce0378ddc88db01bc6ff446b80de36a2231c06f0f0d116e03786fe88af01bc552444980de29a221fc06f13e510160378abc87eb01bc3de417d80de05f21f8c06f0a310fa60378784815701bc05543e180de14d21efc06f08b5073e03781ce87bb01bc3bf43cb80de16921dcc06f0b39037e03780de872701bc2f9434580de175a198c06f0961063e037818e865b42341f18dce86574534111432988d6414423a8981090e25fa14cc29904dd062e64d8ccd19aa2e540c5910c84cb0994133881f07a224a205dc1a104d6159c04a80bb1cfd0c1e644900c85230a4413742958c5a18a213dc1df0ab909b624383f08403174c846405d84f6181a029cbd1173d003e007809b1c9a09b4007809b1c9a38ec05f81f5041e33548ab821d138e)) (q (ReplayFast.packedGroup 6 0x35c88a8022814700bc04f84190b423f04000806d07ba10cc6e18b33072e2caa043c1ab1fc5012e017809f0832035c025808702963bf2025c02f013e10642d08fc1015e005c06b8a990066000403380a3004616ec02584070895021e017809f083216847e080af00660334034813f010d0336017809f083216847e08001094e063c2198dc31666101c48940af81ae00cc7f18f63027e052c6178da7020a063a004c003000200bc04f8a330012030c06080df079e03341fc80af22522bec22a843308ad03361e285bb12ed0026001809f0012191452580cd08d2104408c40cd801219141c9400993260d7c0048a4b106e0332004c001146625dc001800912ea16ec1f1840702330e6412f4009800228cc1da859c8007000c5238003132628f41fe8009019b043c5124009813e12a4255834f0dc63c5438583db019a031c5108ab305420aac0e140038232000c0178033013e12b425484ab16ba0ff48738a15057a1b8c377870b07b60f640668009018e132c57885eb1e960e2456b85a921ca2d2a08cc00304562a12001c02f013e12a4255800313620ff41158999142a1b8c38583db019a031c0ea89a0800713bc04f802b00060d84371870b0232075c017809f095212ac53d83db019a031c52f81d59b022b5c1138ab2823313bc015836122c61bb2001c02f013e0ff413c4001813e12ac0008003023226c45ae852d147a07d410881d514f5046613b82a3013e168408c89d703f6000a08cc0030976046432c86e3148e13bc05783608547000c25d81190cb21b8c1fc836109de291a13bc09f04ee00ba13cc40721ce2d62001c003013e000458a802f145a09de019893684bf00bc51b806f148107ee017806f1b86175a003c02903f60722001c09f0a0a0004017873d1dfe105451e4001800200bc04f800707f20fec001873d21ce2c62003c0070e1a1bc408c4007895a12a425583db07b2001c26390f106e9070e5448a10800700bc04f83ef1459000625684a909560ff400083db07b2000c0e14001895a12ac38686610de21ba41b6836f098200020e1c007098636dc1b740af880e2902017c02f038602bc12f83a70546292a12fc02f038602bc1cd8a36805f070c057809f095a129c017827706ce0e6c1d3827916a22d3427f8aed094a05647c48b0104be257c89b82dd15750d9e0178367013d097e01783c304bd0d9e20f8279838602bc1cd83a5168909de01783cd04bf070c057839b074e040c5a841bd8c9a400c076402f805e0a8c13c40918c12189412f402f84ee027c8e7809f038602bc1d38091015e070c0178b6115e62dcc06683fd1fea06f213bc1c3015e027c25584a71e062b5c1138277239e2d3482e801306ce0ed41e0843d12f60e9c1fe8b6086cf0e44268897c84ef027c7818ad7044e4174009827707e62fdc13cc1c3015e0e9c1d28b6c84ef12a425584a7219209dc1da83c104f1089e04f84ad095212ac253841f08324324797822684f310f44c24277895a12a42558f2f12e509d6013836684bf188c19641c3838628b40e1838104be0fe41e5425f870206344c98a33148e47245054227930a0f044b941c3838602bc1138381134e16f47a38a6d0457075c04f4227813e0e0434c86ef044e2c441da825f0e161ab48798ab904ea09dc640822a84ef027c16d8ad715ce09e413b893f072a2c5213ac3810d321bbc1138b1116320a8c1d48b2284bf12b446c42438e7a2c2a115cb23012309d404841c383860e0a113c09f23420e8455c91cb1645070e39e809e823308ac08c89b8815f027c4e180af0e7a278a057c1c31386027c0578a1503ae27220e1c0af0956129c6e440af9386027c1fc840707fa27d44f885a1230a27b41cc80ae819b166c066893e837b13bc1b040af93ae280204fc5b9013e270c04f85b9015e090c4f840af815e105c2dc809f038627240de898c8387063405741bd8b72027c4fd82110b72027c05789fb037a15f450084f30702279c5418f1f0231027e057857d037a12b401b809f044e0fe40c68369070213a48198993148e0f545258a3d141628cc03781b5005208443538511008a28dc2d981c2844f027c0578381079508661c08a32813f027c1fc825e813f086406180c1068a02bc01b8f6306d2297404f83c5079e1344040813f12ea0e44113425f843202bc0de84ad094e463c38986590e16460c12f84170bb1086610c8243837a090c1eac3d507fe1662121c381015d086605782190cb20e0412191b31371090e05782190cb2097c20b803706d2134c7e08fc50702162c2be81bd02322cec59b80d70956129c1158a7104861a8438c84470812112e6e18b3284bf02bc25589b116ba43741c08b2e8433162c2be81bd0d3208644d88b6114f63e5c7a18b0284331cec34c80af006e15f40de841701ae0da41c084e909a63f047e2825f0432090c5b98b3b04222a0a10cc0af006e105c1b484e90702162c0de844b14e2086418a8a8314ca29540fa874484bf26e44d591ad0812370c4da42439f2e28bc5838f050e622b7a057c1bd015e090c8da85a50487090c057857d04be178c248857f074617cc1cb8b508be700cc8c8457f815e097c2f18243092200cc2be8b6d073246445a24491815e097c2be839394820e8c525425f848602bc2dc857d037a12a425389e316462c64301825f0e42462c248425f8b72278c0de857d1646) (ReplayFast.packedGroup 6 0x34443dc8b350476091c039809f0a163f4c1c183c51fb2148415080a708b602642528086816f028443d8d111c360bcc22b82af05b1028e325859504a214ec0958ad0814336f43258ae5013e00142ca8a3921fa077c0e084e7065e0942042c265120901ce33f8e1a809b280c111403f817e02dc0fa864f04260d0416e803f009a18bc224858d0022469c0b38182809b00fc0fa864f016e084c1a0804d05ba01cc7f083d31762109404e82a3066101ce4468fb5014616341748aa2807f00fc03a83cd020607d44d9849d1be5013616e8f0905722d8a01fc1f510f607d44d980b700ea193c1a0804d062e01cc042818102e600fc120408583ea193c05b8341009a0c5c4d980750b1a17fc7da803f14560212039ccb50f3e163201fc1f50c9e02dc1a0804d05ba0c5c4d9807500e616341fa862f05d617fc21781f104a62c3c04282e7007d02164e39029096500fe0c384110836038c3cb808b007d01ce2ee8317068201d432782ed025a0cc42bd84a3138e40a4194404d816e0d040fa89b300ea193c126831f03d6090416e81f5016e0d04327824d1e1206fc0268181030e029404e8a8d014216347d08b0f092e057c039802307d60212039c037070501362ee8f09037e07b40088019003601341fa87d5029201cc8148e5d122107b622481f10e0613647d08b0f092e09a20f5c1f50c9e02dc1a0831f1e1206fc0a0858d07ea0f9c20281f11f4207ac58790a11b8a073a0f5c1f5016e0d04327831f02823ed42c641738e3a0f9422490870e0502de03a864f03ea0d2c7ee8179016e02fc4d9817303d61c741f281f1214e1c0a0f5c2c5151e037a0b9c34703ea02fc327813902e617740f584ff07c207b41dc90fd09cd07b627f8d130f8507ae327834b02ee07d405f8f0902e6419409c81eb0a3637e42bb812b1c4907ae327834b017e02dc0d68f9f03d505ce05f80b70c9e0d2c0d68f9f02e646040f5c59507a607d47848b631016234c46085f511c505ce0fa80bf016e193c051c5e123023ed4051411d853640e205bc64f069605d40fa80bf016e07b40f584d90032006c11a85f8816f07d405f89b30c9e0d2c0ba8fdd1f3e01d409480b703e2006c2fc82490b4e46fc2598de4816f07d405f89b30c9e0d2c0bc8fdd1f3e01d42e8851b0c6a3d64129828709661b0c4e340758c9e07d40b980bf037e0af400280b706b23c244d9820f00ea0d2c0ba8179035a298c7fc8b630a8a18f417084e7023a0efa170c0bf03ea3c2400285d10a2e0efa03acf09000a0d0415c8b6303da101419a84d9030201d215cc35905723fe416ec1ed080a161436242b98a8a2b84175858c816f001432782d305721f9c3a58f8b016d0af61e18172842707d443d41738c9e05cc0d6834b04260b4c0fa80bf17620af4024804d095e42720b9c0bf03ea193c0b982dd04260b4c17083d3152e3e7c784801707060b945d38a8d03e2052438e805285cb133c26c8fd308362c3a170c1f509ba3f840f680be8427084c16ec1f51e4202fc82d879b1fcd014e5c88052857b112421281ea854718b419a89af0022148a0b9c1f502e64074109417383ea05ca150c033068a360a12fc3d1002e0a8412f84df057e208212fc2a1057e179c0ef85c7057e2b4c89f85d5218617342e982a308860b2c12f42a388861f8a150c2bf13890a7626784d105c1096e7918e2884b3096c12c880284f319fc806427781aa44e2133c703017d098607681a70ab1097e161895484af120c45b42318156002411842438b8616844584231a1a20f4400b918113d20e0c28280c482fb00dc0b585e682373a5c66540ab87a2046c0198f2d07860f44325811b0066002400b814b027e05f405581870a6a27a4325824281570f447f080aa8237046c004864b07a2005c103c9e90b29046e08d83d12265046e33383810012192c1e8807b14860f0c1e6851d046238e4587914d06fe16547de8fe10df22ecc103811b14ee3cbc0838f1d15f6095c2c7411b87a2412c7838e6f053a2bec56c811a848700242ca423189360b92099c165026508ae0148b9c844f0f4400b831b052a410210ccc41016a356a0fdcb93212a23520f7c30d008d07561188eca838718d40f741bd87a2005c69f417b85ba23ca000c0010d2d05b62ed89108233132439e8c5881bf33246b58c9a81af0fc41c140cd9996333c1cc8cd6815f0fd410f40a38d8a147c0f88fad1545027e13087ac810f0c845c98087081a343a043c32117263422034c07d00ad012e43f892504ce2402017c3fd1c31002600483d1002e012c017906121fa11ac43d402f87a220dc004804b1fd2164427f83d10cbe157429b802e8097294c004859104461fd429b843e805f192c111846d1845002600483d1106e179a004c3d12266197c04585910c9600dc280898f0bce2cb42f08f5305f6294c10f817b01ea07fa001c2d50b4d00060008003001208645164009801200bc0a580868013000c017807b013e12a40b6804b00da01a403583e502ae020400484610e7a11445888ab90df61acc1e38819124624843b0875a8097012c043ca59005d012e025802f0066027c25684a702aa055c09c8513126e14d41c08b1516320ef41fd81bd12dd012e0008243013d002604f85a108323f04000802f07ba10cc1214003805e027c0018009006610640258087014600bc019809f083216847e080af002e)))) (q (q (ReplayFast.packedGroup 6 0x1db46398bff1d422044406881f02163cdc0b7850f0d0d021e04c86e0802b021c02580ed05aa069c1098005007200ec01980130022087c0508015013240046f090c10c9a040c8c984950e4a13341e0854b0f9e0c3c14786ab18ce01dc74040a18dc203e456484d90141069e043804b007200cc6e68083009e03b40d38b0f0a0508561658904842707c4043c039010d07c616b804a83db0e9c6a9412ba30215d42bc812a83d715cc2b7857111421eea0efc5730ae22f3a0b5c3f902d63b1a0e1c04d11bd05f61e880830509036e02582d70131027610a8013166a3c6204cc083200240ec04c80db013a020c38d903b120637842228fff088623f42e9817d21422c5c47f417d86d60ddc47c80950ace2fbc3c740db813a020c800871b20760bfc06d89031bc22e4c46a844502523ffc38f804b000a05f483291a304020dac47c88ff012a159c6df417d85aa08540c381050ab60954129905306ca079410d852f084d036e0419001061e378204ec0831022400481d809998223782041c083009600141eb81e5201a085404c852f009d026602580991a8a28d41114099834e05dc02590bb013a088c2f387d71726075c06d4083813a098411d8099000a09e404183cf08ba0f442528d33088a42b2041c04b000a02748b88083038605ac027817c838702741eb81e3042a0c1c0f28d66838316bc2f341b9838a088a0dbc00d18ad06ce7d2914d009d06be74a85450a1905ce0258e1c82d32b0411687ee82cf2e4c5d64161852e09ba0afc0ab070505260a0814d031d04b60d080950c364052046c08d1a6d04960188f928247048446a41159c2e384c1cc8e1e8123124c04840e381da011a06ec1c3017d02f61ee8c93046502de22982571171029e04d8ef4814722bc45e84891155022614d826e809b192c2b98fe1002a013405084d909a2137c29d832f06ae09440bc8bd9064203b45c98046809b15cc3258fe107a2005c044804d15d2029c09282d70145029e02680890c963f842b985e720be0ee40bc8c4e809b02242b983d1002e192c7f080a70bce44fc1dc85c5189e17542e98f83009a028a053c089002a15cc3258fe107a2005c15f812508d617847a98fb515a2173c05185390a762e4c19083571e7203740c0821b00ae0f3441b86e7014e06cc25088a88113192c86a401581120f4400b864b1fc220840928ad1002a43f40954089802a430c2b9864b1fc200242a383d1002e136426884df0a760cbc1ab825102f202246e28bd908d2125c74f871b04be0bfc05380b7034a161c47f40b7923e240419d8926814f235c470844f11c900563258fe1001215cc1e880a109b2134426f853b065e0d5c128817917b2029c41b8b3906d23a7c00a85a7044d029e3258fe1014247042f340a187a2005c3258821024a0caa044c1811d45021620281230a2901d604980bd1ffa413a039c947022901be663807300de33c42348b9900ea327c0c68cfb08361f941c0821704de44046794075973201bc03a8cf080df0214614806f19fa0e6c67a853904f502160428088810f088c025408580de294c67e406f810a07d47358cfb00de1b9432e80cb198d01ce6638089010e01cc6148b990702063467d8027016a33cc10b80451436016c216866f19ee1d0c20a900b04dd021e0398c29010e33e2044c2230109021e1d28cf080eb01d42788cfa80e733e40398cf1010e01cc6788cf902060f0c88c839719e9021e1d18cfc80e7179c67c807319ea021c01b850502d6105422f886708c217ec0ba817f073a06dc23b8cfc810f2e641a98cfb006e0e7467e90610e1232f466381b90a66085c04386f70d463d1c5298c9e810f0e0467985111732473486e8cf7085610547c3826f19b613b4881407380da00dc0448b99070233cc67d83c5198e446410b8cfd09d6179c3f6807319ed02160258cc680df13d41b083f9010a33c41d38399074630a467a8cf900de185a042c18d193e13dc5cc8075870233cc8868cfa80e739f48e6404b809601d432780730b020974002808710fe2d1c22285d310f20cc414e808506f64282042c04b00ea0214439886f00e6021c43f88830612067c58b887c810f012c03a887b05a621c4437808510e609cc07b82bf0c9e01cc2c081b11f3e12fc17f8469010e21f436086cd0d961b1c3b482a70c32220c77390ce810f125418f4085809601d443d886f0c9e01cc2c080051e0e015c0c9808510fe06c47cf84bf05fe220c31f808710fa3d6424985dd10f203b404fc5b704dd021e4418469022e17c47738610810b012c03a886f0c9e3c1c02b8073000a12dc5a385d31eb221f482b847080e7021403983cd11010216039804b11020f44329800510fe21ec22288790b2a20dc1c0836506e62d1a039c07500970284043885d00e60e0483283d10d0206bc0258d1102d2386c123917100ae21ec15f8b47010a09b438f407381420f440b480870d0206bc43d8d111c36091c8b8885d00e6027c1c183c51fb214841bf89af1975027e1b88766810f028443d8d1107a205a470d824700e6001459a808715223eec26c84d109be12c45d3809f079e3f646b389af08b632ec18e8301153d027e22b80c3006e0e045ba866506ba3bfc8d3906502c1021e050887b000a02dc21f8d1107a205a470d82470186021c1ae8735055e14f2043c0a1018621ec00280b7087e0f440b48e1b045e) (q (ReplayFast.packedGroup 6 0x4f651c90fd027a040c1818501037a2cb42ae8669029204fc08682bf0a8e164c1f0821f056243ec17d801b14fa0f340a582d707a2089c3ed8bd5224623541288c650349052e2c082bf0c160b5c113811d048905264a38302827f0134081413d82060f4400b846b13ad04e62808302821b040c086804b0b2640742c08303070204e40518e471ab62f941458e30827302fc11682b107c209ea086c30300960432072c0851ede007a071c64f1351021638785ab04b500260488139062e04f4004804d206d0026048813d203a002409c83170256012c0d4864b10de21cc0898ae901c621c413980e5060635340268e0318a2021416e833f195d03965fa8b46810b06a418b80e3203a012c07280e702b2021479c84210cfa08741e191ab014635a444240859a263754042413d825602443d481130c96081a09cd04b012104ae1e680908213012c5ca40e381c60fa2083c011003207a43ef40ff802a4172071c27f03be1462017c02f1c2503462c180bc819313dc6f340c582921c7205bc0c91929024605b8091075902de48a80b71252034447183cf018a04bc05e881d011601a425c8903152e107c61240d181a2031409783cf103a01a404580bd170903460718881018a24a4247812f017a0f3c2f3881d05ae01a44718b93053e240a062c0c501223742062c057218602de4928ca5012303fc48a80910bb60afc49480d1124a02dc0628902816f02f427240919252034449280910c46193c58d8903124211bc62580b681ff1ae4068c09101a219547ad83c119c6243449083870ba611d45748bf30bc20b5c121905b11023c24071823e81a3024486189031252245466180911252190c0ce80bd067a1b5c39c80d10c9a362c490917d0c1d038e02c875281a312244944091817a015c0c9892901a2240c152903f0dba1a3407188ef058e041c4928091122a0f3c40e848d00ae01a409d4091820e249407f8090820f121c05b40ff817a40fc36e86d3141211ec81a83a12031038e4948057017a0344481903f0dba1b4c08380e3040203fa071c0d1054a0c8407140918122248207fcf2f05de2482068c5d30c9e17a4062c2d705a600fc44040bd817a249402580c505aa3802062c8e301fe240c0628929017a2494068881d218212e402b40ff818a02f454b8924818b02f4492804b018a1dc448140c5925202f449280c5092a24842f88499122a11a447185b71fad031607f80c501a2207207fc0bd124a03de3b8804a818b015c47780c501ee11a449482bf1206190c0b786d90d0a238c09e80b50f21031647780bd124a0d3448182c7018a034440e832100d2022c1528c6e81a302f434140c5817a249486186951ba102f647180c512060b2c05e40c5818a015c6b6804a818b012c221891b0ba624a4320848720fe031439985e90dbe193c471890305961df2062c2bf05ae02dc48140bd816e120c49440b791c631ac0d240af922a154448b40a3815e02dc0518469218102de23480b7152e02f444140b788d202bc06288830906034405b80ff113a190c41981090bda187c80d8385113a200c09f90110dba1c1c1e19007114504260688883090620cc06280ff113a190c1918803034204ac09f90110dba1b5433d87070002172409c860d0296222481e839f209e04220a5c5af0c9615cc7da83308273190c2418138825703444418483018a03fc241812a82730ea48108138827f013412c412b825604e60268888825715ac084c3c3114503fe44e8643100606843d387a316b622ec1358895106640443ab86db0c3e158c2b287490c1a16242d885b51461034686180ae818b02bc1e780a3016e03143d5889107c62c6c29f8623045617da062c3cf017b120c43f40af8d7e0f3c35f8469015e2a5c41780bd059620b205ec7f7079a20d405d83c1106102be35f8469091e201c03e8a9722d6227c40383c1114a352c1e688be810302043fe805710fe012c441886f0626190435a908e8103220c437887f07a2220402b804b06263cfa035c1f504cd008e6f8821704162eea005c1572182002c040814b027e0fd4011858b02aa04e4019806b20a614d411880af13ca1be40f984cf018902be16a800a80d7002c040814b027e0fd4011858b07ba02f4649823100d60f4c7fc837706fa069a040c0230b16087c00540238016055409c813f029600cc04081b308ae034405780228017055409c813f0066002c084845701fe04ac116c03f05b104ae01082d882131794005c04b0102162c0a583dd00d601b4033801d02aa04e40ab90c104620f4c44583f9025608b44f089791bde0de41bb8ba702120d2446a800b1d3509761488cc884af0bfc84a86a884a3241440888f117de29ca126c02303c6351a124c0ed008e20445bf880a848f2fc432d411d823a35f2115c4d705390816311829480870814021418582fe0612086d157021905860b08d2c806300c41154233882616fa047c647011d077e1e881de845b052c18240f581ea0cc2109c35b1351076664a80c91b49069e4f083d28143028400f410b88023942050c1af18b1026612a82af031d00e64b5826b131100961358964802b005402580390076088c10f80250106013c20c83c503ce0e0a012c04b0072088c00a80e707f2084c01d8033004a0b54025821f03b2088c15f805717260c8404c804b044635fc61d83a7106e361a04cc04b03ea) (ReplayFast.packedGroup 6 0x470411b8dd91cbe23520ccc321020105ae0cc819503ed057e0648d40829f174c10a41459ac2318c7288f3b074e1a6c715865d07022a0c71b41258b3e17f40df411b802a071a062c08b042e040204ec0d5018900c60928031194501b61478cde80d708c4036806b00ce1934043406d80d6019c082815b2006021a035c1f100cf019c021815e80cf019c082800b0086056c214810d010a01b4160847280cf0434082815b0086002c08d80af19ad010e8ba8105029e0514021821f07ea056c005803702d6043412c824303fe019c649806b1dfe133c66b81f31ff602ba035c1052186010c082814f006e07fc6498259043e0e04082814f03fe090c113814507ea056c005810d00d6069c8e3809d1f7a11340f9406b8306231a021c105001604341188043020a05140a780bf07ea02fc01b8259048607fc03382af00d50a563e88c9a8523358c768413f9f962fa2060ce2b0746392a00bc0170181020e00b80828043008409f40e3802e038a043c021010d09260108248834f00840d3424d802e093207cc02101f10a1e0108de0850b0084232427f8042411213dc0210aad003e010800e847b008411e427980421a92139c0210ff5060e010818284db008419c42698042162a133c021178909960108b8a84c300846d74213802e084a093c017024d097e010906884bb00847ce425b804231da0ffc02103fd0966010895a84a3005c4f44245804228a2121c021153908fe01086e08457005c1c5411f802e047a113c021226508760108ffe842b005c3ea420d80422052103c021103d0816010880a83ef008440d41e9804220420e8c021101d06fe00b84e68367008440441ad8042204a0d4c0211051067e0108826833b00844124185804220620bec021102d05ce01083d2802f008400b41498192434204bc02f1d35022e0a4810109d6025c5ff808b17122f6c2c18173175e082c7e3869b0cba0e048958c0082e7025c5ff808b171204041d4818d180e0e0420d840f02e5025e0a4808b074e2e22045c097180e00840458157008d025e0728c0b02022f6c0be8baf041600841ce80a31806088c04b804682fb05240818c0302020e641ce8bff180e37d41c090ed02e73014600800d181905be01091908293039460541238b5a461206ec0c91f7a0372090c0c9219504560908614820b00840454101822a3a4c0868eb902020414604810100f60454749810d1d72011c39e8ebb09e60ea40788eb3008a10740c68d851c3a02d40fb4101804231e40918465020231e2091c1151d26043404d8eb8822b011c08a80e51d7200842c58c7902460ea475941238042162c63c83a7210a3a8208acbd302e504161d38ea082033a84010810107463acc04d806d2312011a081c021006a4642080c0e51d7103ae0e8876c81cb032408140d980fa40b2064c10d10f603241c183c301b204347ea8c2281b304345fa40c9821a093a060c2ff11aa081417c409780da06a2041c5df083614141dc91c1161e139a039c4fb0191013e5bf88e0807b002c52c402382462e4a010c02312720f440278021029212747088023079e0084218814907a2024446b88e111ca0b34757866d0ac215a473b88c08043008c01083cf07a200f40b7817d017a020c3ec8483033e30441e288c511f215a404b8949166100f601183cf07a2024401e80c100e616bc10a82cb12022fbc0cf80c3987e187c75740c187a20244056c551042901ce02785e6807b013c49c8e1107a20244027802300420f3c856803d1c15013e01183cf057e013c0398244809f0f440488023079e012c002816f02fa013c21f8551033e3e6a039c02312720084039808518b246bc2b680c1018606cc08a80df058a1f3406c8ab3055a1352039c3c51272008405685df0bba11cc24d84750706006403680e500e62ee4067843e815b0f1474a83d101220afc0118939079e013c29e80eb017e0aac0568af9036645cc12e8b0881d7061443a40ad80460c6c8208acf078a3f42039c939004221744fe8c5880873b9c66b4023a17606b47b6802107063c2405f90bb127200841e880ad00963b9c011403d8aa20e8c3b58904804739345f48db1008638a2010c02100e60fdc284803d1e260fda010c10100e60f1449c8f21004206fc07583cf0046227444c80a3033e159c0258bbe81d724e40808f21033a3f141c081bf004607a4075810483d31eb44c187a0830b061444141bf87a202420cec93900e604042f38f2100420afc01183c5079e0f4404888931122012c0c2c0a30ed6067445140218bce008c01081058096335a080c0730bce013c08083d11dcd040605f8381020241940bb80732302179c0fa81bf030a04140c3885d060e0d72080c3cf07a20f22075c03b20ca170c0828101030e217420b84c501d503ee013820c80e701cc07d83d1017a001402585af079e10fc16b817d02de17b40cf846681f7251c39e83811272335c0568cd509d6326c5ca8ccd005208441064023804642ca07ac0cf08b20e3c1db80fb031e006400e80f483bf026c1d5419d833a0d0a0dec31705e906a6005901e83270524800416f87a2020c18c414ba0ca2442049c09304c61aba0a4c3d101061faa09fcd4910dd03160058f4a80930124062413d85ae470a09cc30b066d04360868139226d043651c813f02060f4408681490606140459681bd027a197c2c982fb043d))) (q (q (ReplayFast.packedGroup 6 0x2c240ed8679083a0a4c10c40418006179c019801d075e251c0728007058a00f420e84170b8202442a780270702047470a81f905363d9c48e40359ada021a019c00303e2021a015c033005638ac0209017021a001c085803502de0e6471f40418082010e0728006808300ac200810502b60302019ce0d058a00ac715810d000e0e9c0358c628057251c1628e0d1ac204345898043004f393c31c8144803b000c0b94019838a047475a8009851e0102003cbe9000e00744a38007800e357c7268381239238d2003ccd700323944003800921ce0212004c03302dd001e00c8e511c5200746af84fd18c2316400f8009142a1bb43518a2b1c3e05440038a491c0a36c45358e10803338a400e8d5f1e9a102c37186ed0dd21b9432c86a30e2e19740e58e11007a318462c801f0ea2387c0ac80270032390a013c413047900767148cd704d2316400f800903ae39447a686e30dd21b9432c87170cba006472182c90466104c0918ddb1c3e0bdc0bd8e04803339340018315239a36c471a87c5076a10ac4cd81728013102c1fe8e51239e390a001c027038e000c31386530089000e0e38121004e006419883cd070200ac0018027057e160400e8009010100ae1e6856f000602fc5d38251029500660648003009600641188c5880330f0c00c401d8096028c5e34019800621ec0018581003200740ff81eb017e002200ec1c70032000c0648e9500960afc1c28581008a15842b981eb003a02fc12b826d10da21dc43a819b04c204e41d840198006032474a804b070a160402682d90c96175424d8391003201c47fd801d01ba09b443b8279005621d2026c00303fe07ac3dd83e5017e000c025823104f23092022c0030c9637a2015cb7f025900865d5808a803b230446c82050042066c03a4017872211f400c801d00e20acc0c740139abe35443028d60800708c402680030192160410b8013002e2fa41c08e35128e0a2c6af4017802e004c10b80030056144478d80030a220e041d08e2c8057000c27580170026085c0fa85810a4e0e0439d8659005607d427585270e861a8c79d89470742355a015cb8518ae473462d8e531849005e00b89470025005e1e1821f004e071c32581cd0c6a1eec00c8ac88027085c01583c3004e03241c18013043e005c0f3401380560f0c00987bb0291004e09080131e26141c71c4017802e007a015c21701923162013c121227d005e1e1839501f9000e00180f901560232001c0c9000632540ec809b07863a54067802b18620564080904b03f5000e1e180c900063a5404d805a800700ac07c81f50b02009c1d380030702303c6f580171e76013c6c6401780be0e04607812f0d4219cc13a8e268007032401383cd074e0ea40fa8017000636944a38c191b3a011405a8e46809f086c71386911b8d005e0788ebe8007009c04d83830786033c1e6802b1ef603e4027849706c60e3c1c68ec5003a136426f82d705aa192c001889b002e0402027c3c3009e409c0098472804f03240138df680b7077c05383cd1a6e1cf420e804fa3362442013c1f501920f340138da50702251c60e8edf1b420d44022c1f708862ef2013c02b079a017c09780f903ea032402781f7183a009c03f86710cd6016c02284451dbe34dc1068381083e03f2027c0c906a23072015c02b03ea032404d86631dd2077c64a89470702018403480271b423b7c0da81dd018e01144678bbd00ca01cc2158bed1de500ae1e683c31d2a00ac0af81831ff644240c0832120860c04080402b87863a5402b8385079a03e40648581022a0ccc027807d192a2e3405b8c4d190614c401585530622066203ec05702d601f412e81b3035a19242428705209d045607c811505ae096a08ac21718bd03e61278c231fb2070a046c07b0706032405b8105050a002c04640d98642045418d40a7813602dc053839f1dd102c619980b10c9a0b2c0978b7f032e0ccc072832101f207bc06c8421022d036619982cb032e193407c80d90bcd045e09783e509c61fa207cc12f16fe11a424980f9022e04dc7338689040e1b5c73f83370322024207cc9230972061206cc12f064207bc3268b7f04e60afc814817901b20cdc36e868d023603e423c8136823704bc326832103de40a40bc80d907ca138c38e810d003e394c01d8fb5024d03e60978321021a170449140d9825e0f94190810d009600140c880f9023609ec0df82550e4a02441438e89043622a4135847b030902c609780ed064207ba027c04f066604bc1fc80b105fe0922027c04f000a09ac0a48090809f0afc027812b025e01a424586471cfe118c36e81710d1a04d2027c2bf1d0a04bc199804f016302c404880570916065412d813b088a1a2c480855f0ca206440f480d9078223e20cac0b10122015c2458273057e065409d86890dae085c19b41958162024422283cd04b902c602b848b07f209cc15f80b117921b74222868d0276065412e83c10b02015c24583f904e60afc0588bc90dba1104346813b026e01a40be8185035a081c2e985ff068609940d2864d04b902c6082810d04b630f40588c7a832b015c2458273027606547e7806903a1085e0028148832b3f3447840d9832a036210ad1bf048d07fe06491c6832303240c841cd819216520e3c0c91f7905960b281cc8353035421d4039807206a2062c0c5167906fe133804a834f) (ReplayFast.packedGroup 6 0x1d202ac1f500a9018e7e4800e80ab0154436803f807e0b4c43d4055809603940038063007201540d9886d011e016436e867b0aa202e44284063807201c4025806301ca017a038c03900960394003855100aa012c436893500e221441678b4280e30b3c49a80710ed501ee54b90c1064101ce03981c880eb009c0034001800240c202dc20700b2220a016c02d000d0156072804b00b6001a017cd9b00530224023400f801e00a403088d680530394199802900e9000604a85670c8e09ac0d083230dba1b5436d867b0e0e1d247a883b3216a0154288854d0a9228c429485ef0e76000432c85cb0551008e13185690d6e15543b1400f91ca00bc47082050072008c7f6800f11ae1ca439c807b186e0b5c17f81c10c2501ee00788d70c9e238410280390046068c02580c30b5e42bc6b7402380462382007c00f20aa003c23483331e8a236c470844311ba12d458d80850bfe0c6a011c48311c9003e1998039040a09ac0438f4511b62384812876b001e2e4c15f866d118223542ea810703c20adc13e802301ce1f4c0b4402391c20ccc01c820504d6021c00788c10ed619b42ea82bf1bae05dc8128b9300460bfc0ae807b021e3c32043c8e100720ccc166886f1ce63d1446d887b08860b6446e90630969003e470803911ae08ec007876b040a043c04940858ba642341f1832d010a36246b98540810b0f8c100817f08c101860d886551ed60b5c025810d00c102068cc902a80ff003462c407d804e01a203cc255004d01d6017800680e3018c23480e500e200340424071803a0034160401f801a007c0868c5280c719346c581ab097e0f0407a80e500c6003462c8157019901a6006801e80c703dc01b405f8aa2001a001c003010d011600180d08087000c05e40398006024201bc003050d00d6001827e805f000c24e402d80063b9a014c0030325009e001823e804b000c10e400f80061faa005c03d001603b4210800f021a106420f800b003e04343b383b5021a1d9c00a83e501d2034c3c54013817e1db46d181fd1b59003e2108382801704340058013004a00d40074025a186004e005810d1116177c2ee80250026430424a81188027004c57482d7007e044a009c0030026043401280af000d004e4888013004e043400580251ca6007c72991cf18b1009e2ee80251e5e10d421c8f03070205dc01388d5005d004e0a6814102b20094005810d00260c6c7d385c70a0a007a013c0250016004c6f740258bba012c00a8d6d126e100c0138159218200940018445088200e2012c0030122244c22180250339009e0138005006a374c0a340278006005449b85dd0806445408f804b1ada03fc2d782f9032617b401a8287043a43042348fd7088223f2009c5df111608940098159034e009c78181d505e2092c3a5402780260564112888b034e1cf42ef814323820be4317810d111608d488a80270132073c1ef821518b1009e08681870141004e39e810d003d003e210841f003d00360218037005a004c0068c63001e009c61c8df5070206dc62d402780262e140e282110052309401d841d20ba0e0405986a718ad003601b802d0026003c27583a1008a00341088f470d3e1a6c39b865d1506009c03183811c5e38dc2cb83ff0a5615444a84027870238b2006c3a1005a00345f1806317c10036006838117bd003602281c5006e00b4009800f09d6151c0068026808b0e8401b802d0026003c02289471ac2054c1c08d54808b018c6fa8d56806f00b420d818d0e7a004c0078c9b184a2e541d08f47199e1a641c080630cb233348e68cd0802743b4009400f806e251c00740378e7a3352007cc5f1aba003c79d86990e1600b4078809b00c6390472783ff19aa295c01d841d20ba380a016c03700261cf466a8037128e004c1c0873d199a00dc009873d1936151c01b8013050a04fc03d802d05760a2c8ee839d033601e48164037806e0e0462b89470a8e07645c291c9187100de4a383a907023dd2016c73d19a5004e2f3810d128e0e0401e806b002601a41e08045006e46044f0814f1299004e0038013005a017a034c003020a05cc86185e7006e00f4088836880cf000c0488971047202ec0cf405f9c9e1814080404d809a015c189805f058a019602080ec80bf000c02f80331f3e0a1a02fcc7d002a0582026c003009a017c025800500ca3ee41448161047e235406a801502520932032c003009a017c18780351f3e06ac3b2823f004623540ae81630252005424c805b099a417429a8d9901521aaa01ac003006a012a026c003009a097c1438f9f01b63ee2026c007058a01040328d61009a0062032c29b023a30e482e803b03d9017e16280070026181400c8041009b0354077803b02150106020804d00961dc4001804d0122010407282870aa2430c5c981050642015c63d80b104b5013602f80e5000e013402d8041218e430c2ea866d02cd017e026804100060afc072800700b602442a8820701760f04487404d81ca001c020804d0699010607285e70066010402f8061809a001a02fc00301ca00cc00390ad057e016c3b58469085200f400180e5000e42b402d876b08d2007a02dc0031909013e1d380b2809b000c16982d7007e3b9a022c06b007a0b12020c0030122039402085e70066019c4a38007143a009c1c0836506c642b42a88207088624740fc822b0482)) (q (ReplayFast.packedGroup 6 0x940348000801b000c025803080132aa41114003801a002401b80e5008607d400189470702154402480190036018c01e800b00a2005449780fa8007000c01b8043004e004410d804f008a002c2a8804c8023000c013803500ea05e40c3805d205206bc10f8245008a002c5034009801a009c007822100120194072803a801b00344a38067002200f4005904909a2043415f801d003e01fc1e091991bbe12f400b401199aa00344a38067021a001c008914d05190046007800d128e019c0868007057e00e40fa802b199615441cc804103762f840818010801b0034033810d000e011c018803d074e0082034c1590641019e0728067007700ec2f381d700dd019e00780e5000e02b401c40658cda0c9a012c11d0049014600a80b5003101167da864d01ae0202008ced7000e00741e08010803b007403f403b805200ec0228050800300047f240638002080a013c23b004d0156079805480bb029402a4053845e0152028c0011af1013e0f18054809b0004654404980023682023c0011aa500ee0008d7a8063000464d402f80022ea2014c0011a9d00960008d608043000461c401b8002365200cc001177500560008c448027094c02a400983c20152000c08b001200b4007801500020714104820b0026002c50940158032004c00a8019801200b200ac00b0002071429286390526003a009d1b719aa08445ca4009838a088c0078013002a00040e28c8d0202002c004401580d6043400a80190016004c00781f5038a13e453381c90d421bac0008a13003600847a6918c8043000473682931da9006600a806b0026043468b8d37074e30c200ac06b001e043400980150016006400dc0011d19006600a800b093e003c00981c5000236d4007801905260ea464b4019800201dc634401580d604340098d3709ee2e7c66a8c31016a10dc07840138262043400781f50026005400c803d001e00040e280df00da00944b6801b0d36160c32e852a8033043400081c514ce457435086eb0052002c00c80090f9600840228f4d1d79005600a803d0026043400780298002071406f8025008a006a012c28f008d006e0008cea802b004c086800f0002005400580190012011473082931d79005600981c5021a003c00080df19ba011400280830265004e035801300160054086800f0036071410f801507061484028801300160204019401b800207140278006802701ac00a800f0026043400d8027000a00cc1e080d923824424503401b810e332a00ac06b002a002c086800f00360a4c0128beb008a3082012c00f00360a4c00a800b09e2443401483811c6d006e00a810d03ea009400d80298066127c03d402580020fb200dcf470d36197400084f115060b7a00ac06b0636003c0098505038a087c00d81e5024a0054002843e8037009c5ca81f5038a2df48ae869b0cba13c4086910d002a0e040658d1e802b04340e283810315004e086806b038a0004270826f052601dc613400980020a6c0044001800207140428013000304c40008089011e0b62009c08f0119000600981c50446087c0078001013a00a411389cc8003004c00081c50446043400a85050e7a25f420d805c802b00040e28223021a004c01c800f009a040400a803b0082417200ac2c50b063432009c001038a088c10f8015003601ac009401b8a860aac2d18505139a171c2ef843f003615ec51f401580020714111821f055600ec06a827720ba39740244013838a088c007821f055604340fa8b7d00e61a64356831b00260b6c00a803301b200dc04f8024802b001c65c8c811849004e1718280802300e42a8806680030714045810d0002002c00881f5017e3e04029818a802300b404580010016168c00881c5179a087c7ab9159002600cc1aa87be802707146658e69052900060078001038a004c062829b0c71004e016808b021a003c0088001038a07d45e6821f1eae078c0099075007a04a402687ef002a025a009c00f038a018c032401180d2022c0e28001002600440384013801e01a40458001002603540058e2300f200ba009c0690096003c0458001038a00c41628013163e006c4e6407990a600b2017c1c50d9e00b2008c3f9001e0384155828312fa00bc06a905d00220a42034c08b038a087c499838280cb1db41384001836a01e40348f0320ea3d5c17180911ff201f415f806502b206f40468423090200e40fa80ff0f82083448388fb122e00046c8409180f201a47ab8f0300aa01940ac8423090200e448b820d00f60c94489408d845a00b2024cf0509b641d40f982b50091019603c80691e06019203ec07900d23c0c2f3406980f2039403e804b011a05540ac8068811b023403c800b00cb0194007408d811201f60e28bcd00f202340aa815901ca06e4168807c811b06e4168832080f3023403c808b0b46023c5598cb508fe006c1dd843e811f0aac038408d80f20714045821f0a86071410f89cd003603842d18189087d022e0dc8089838a0216107802c803b0b0400e4079810a01ac03c408580f2021407581f500960434043c229000d021603c810d1996345c01c85831a3101e6007829900dd017602e8133008a0592027c04f16bd01d6002807880db01b40234071817e00b6072804b0059015602a806100e1015603a88c500aa21b4466813d0886232a03ac33300e3234401c80e50aa2) (ReplayFast.packedGroup 3 0x180610001000e002800100060b5c32781f70bb6110c0be4003800600b402c804b005e45cc0844005800200fc01640038002001416b864f0006110c2ed891c800b249c001c03901ca000c019805e8007000401c8d6d0c9e0d1c5ec8057063e05e4001907f0e5e008c00480050026014c07185e70b8a05b2001c0011ada003c1a3831f1f622f640ba864f0006015400381a901da0bf402982128007000401c8d6d000500260048af6800f23b4161806e80073dc402b4001800600048b9804b20b604440e940018006012c00782cd00520434003808d011e00bc006800b00b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26565 : (runProg 6 (evenMask 217) (s26565,get4 s26565 0) p26565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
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
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h12 h22 h38 h44 h68 h76 h86 h88 h90 h100 h102 h104 h108 h116 h124 h126
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26565 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4778,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z977,Z6095,Z977,Z977⟩,⟨Z2141,(R Z6830 u68 68),Z2141,Z2141⟩,⟨(R Z3175 u126 126),(R Z7497 u88 88),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z275,(R (R Z5205 u22 22) u86 86),Z275,Z275⟩,⟨(R Z1283 u90 90),Z6220,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2361,Z6997,Z2361,Z2361⟩,⟨Z3432,Z7610,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5369 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1501,Z6503,Z1501,Z1501⟩,⟨(R u113 Z2573 113),(R Z7118 u10 10),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3682⟩,⟨⟨(R u79 Z748 79),(R Z5846 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6715 u68 68),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2859,Z7240,Z2859,Z2859⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4809,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z6119 u10 10),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2182,(R Z6883 u68 68),Z2182,Z2182⟩,⟨(R u63 Z3247 63),(R Z7521 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z340 79),Z5285,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,Z6256,Z1341,Z1341⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z7042 u10 10),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3495,(R Z7694 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5409 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),Z6562,(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2636 113),(R Z7144 u10 10),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3742⟩,⟨⟨(R u15 Z766 15),(R Z5979 u68 68),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1934 38),(R (R Z6746 u10 10) u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2946 113),(R Z7290 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5077 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1142,(R Z6155 u10 10),Z1142,Z1142⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6913,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u63 Z3267 63),(R (R Z7554 u88 88) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u104 Z383 104),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1395,(R Z6340 u116 116),Z1395,Z1395⟩,⟨(R u49 Z2509 49),(R (R Z7079 u10 10) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3564,Z7744,Z3564,Z3564⟩⟩,⟨⟨Z703,(R Z5536 u90 90),Z703,Z703⟩,⟨Z1644,Z6600,Z1644,Z1644⟩,⟨(R u113 Z2743 113),Z7178,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3799⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6030 u10 10),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6768 u68 68),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2991 u60 60),Z7349,(R Z2991 u60 60),(R Z2991 u60 60)⟩,(R (R Z4287 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5173,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1191,Z6184,Z1191,Z1191⟩,⟨Z2343,(R Z6957 u88 88),Z2343,Z2343⟩,⟨Z3324,Z7586,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5336 u22 22) u86 86) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,Z6408,Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R Z7098 u10 10),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3620,(R Z7795 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z720,Z5698,Z720,Z720⟩,⟨(R Z1736 u36 36),Z6667,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2806,(R Z7214 u88 88),Z2806,Z2806⟩,Z3854⟩,⟨⟨Z948,Z6062,Z948,Z948⟩,⟨Z2109,(R (R Z6798 u68 68) u88 88),Z2109,Z2109⟩,⟨(R u124 (R (R Z3118 u108 108) u116 116) 124),Z7421,(R u124 (R (R Z3118 u108 108) u116 116) 124),(R u124 (R (R Z3118 u108 108) u116 116) 124)⟩,(R Z4466 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4784 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,(R Z6102 u10 10),Z982,Z982⟩,⟨(R u44 Z2148 44),(R (R Z6836 u68 68) u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3197,(R Z7501 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z5218,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1289,Z6230,Z1289,Z1289⟩,⟨(R u38 Z2365 38),Z7012,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3452,(R Z7627 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5392 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1507,Z6532,Z1507,Z1507⟩,⟨(R u113 Z2577 113),(R Z7124 u10 10),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3688⟩,⟨⟨(R u79 Z752 79),Z5857,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1897,(R Z6720 u68 68),Z1897,Z1897⟩,⟨(R Z2882 u40 40),Z7247,(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4890,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u22 22),(R Z6128 u10 10),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2188 u108 108),(R Z6889 u10 10),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3251 127),(R Z7529 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z346 79),Z5293,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1366,Z6280,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7051 u10 10),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3501,(R Z7702 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5416 u22 22) u86 86) u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6567,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z7159 u10 10),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3759⟩,⟨⟨(R u79 Z787 79),(R Z5992 u68 68),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1944 38),(R (R Z6750 u68 68) u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2955 113),(R Z7307 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5083 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,(R (R Z6160 u10 10) u116 116),Z1168,Z1168⟩,⟨Z2295,(R Z6929 u116 116),Z2295,Z2295⟩,⟨(R u63 Z3274 63),(R Z7562 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z5320 u22 22) u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u12 Z1402 12),(R Z6358 u88 88),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u49 Z2516 49),(R (R Z7084 u10 10) u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3579,(R Z7756 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z707,(R Z5568 u90 90),Z707,Z707⟩,⟨Z1655,(R Z6618 u116 116),Z1655,Z1655⟩,⟨Z2755,Z7186,Z2755,Z2755⟩,Z3823⟩,⟨⟨(R Z887 u22 22),Z6035,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 Z2065 104),(R (R Z6776 u68 68) u116 116),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3018,Z7360,Z3018,Z3018⟩,(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5186 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1201,Z6192,Z1201,Z1201⟩,⟨Z2348,(R Z6968 u116 116),Z2348,Z2348⟩,⟨Z3351,Z7591,Z3351,Z3351⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5345 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1481,Z6412,Z1481,Z1481⟩,⟨Z2541,(R (R Z7104 u10 10) u116 116),Z2541,Z2541⟩,⟨Z3637,(R Z7815 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z726 15),(R Z5737 u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1763 u102 102),(R Z6691 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 Z2815 63),Z7218,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3873⟩,⟨⟨Z960,Z6068,Z960,Z960⟩,⟨Z2115,(R (R Z6804 u68 68) u88 88),Z2115,Z2115⟩,⟨(R u124 (R (R Z3122 u108 108) u116 116) 124),Z7442,(R u124 (R (R Z3122 u108 108) u116 116) 124),(R u124 (R (R Z3122 u108 108) u116 116) 124)⟩,(R Z4550 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4788 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R Z6107 u10 10),Z986,Z986⟩,⟨Z2168,(R Z6846 u68 68),Z2168,Z2168⟩,⟨Z3201,(R Z7510 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z300,(R Z5227 u90 90),Z300,Z300⟩,⟨Z1295,(R Z6238 u88 88),Z1295,Z1295⟩,⟨Z2371,(R Z7031 u116 116),Z2371,Z2371⟩,⟨Z3460,Z7632,Z3460,Z3460⟩⟩,⟨⟨(R u12 (R Z586 u10 10) 12),(R (R Z5397 u22 22) u86 86),(R u12 (R Z586 u10 10) 12),(R u12 (R Z586 u10 10) 12)⟩,⟨Z1516,Z6539,Z1516,Z1516⟩,⟨(R u49 Z2597 49),(R Z7129 u10 10),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3706⟩,⟨⟨Z758,(R (R Z5958 u10 10) u68 68),Z758,Z758⟩,⟨(R Z1920 u102 102),(R (R Z6731 u10 10) u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 Z2888 104),Z7256,(R u104 Z2888 104),(R u104 Z2888 104)⟩,(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5065,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u86 86),(R Z6134 u10 10),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2229,(R (R Z6898 u10 10) u116 116),Z2229,Z2229⟩,⟨(R u127 Z3256 127),(R Z7535 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z359,Z5298,Z359,Z359⟩,⟨Z1376,Z6290,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7057 u10 10),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3521,Z7711,Z3521,Z3521⟩⟩,⟨⟨Z680,Z5460,Z680,Z680⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6580,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),(R (R Z7167 u10 10) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3763⟩,⟨⟨(R u79 Z794 79),(R Z6007 u68 68),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2001 u40 40),(R Z6754 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2972,(R Z7318 u88 88),Z2972,Z2972⟩,(R (R (R Z4258 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5101 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1177 u88 88),(R Z6168 u10 10),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2326,(R Z6946 u88 88),Z2326,Z2326⟩,⟨(R u127 Z3298 127),(R Z7566 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5326 u22 22) u86 86) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,(R Z6372 u88 88),Z1425,Z1425⟩,⟨(R u113 Z2526 113),(R (R Z7089 u10 10) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3602,Z7765,Z3602,Z3602⟩⟩,⟨⟨Z712,(R (R Z5583 u90 90) u126 126),Z712,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6623,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2767 38),(R Z7204 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3829⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z6043,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6784 u68 68),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7393,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5195 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,Z6199,Z1235,Z1235⟩,⟨Z2352,(R Z6979 u116 116),Z2352,Z2352⟩,⟨Z3373,Z7596,Z3373,Z3373⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5352 u22 22) u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1491,(R Z6439 u116 116),Z1491,Z1491⟩,⟨(R u49 Z2545 49),(R Z7108 u10 10),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3644,Z7839,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z732 15),(R Z5822 u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1788 u36 36),(R Z6702 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2840 127),(R Z7224 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3879⟩,⟨⟨Z967,Z6079,Z967,Z967⟩,⟨Z2131,(R Z6810 u68 68),Z2131,Z2131⟩,⟨(R u63 Z3127 63),Z7466,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4794 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,(R (R Z6114 u10 10) u88 88),Z990,Z990⟩,⟨Z2172,(R (R Z6878 u68 68) u116 116),Z2172,Z2172⟩,⟨(R u63 Z3233 63),(R Z7516 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z328 79),Z5260,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1303,Z6246,Z1303,Z1303⟩,⟨Z2387,Z7036,Z2387,Z2387⟩,⟨Z3488,(R Z7657 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5404 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6555,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2632 113),(R Z7135 u10 10),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3730⟩,⟨⟨(R u15 Z762 15),(R Z5963 u68 68),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1930 38),(R (R Z6736 u10 10) u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2921 49),Z7270,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5073 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,(R Z6140 u10 10),Z1075,Z1075⟩,⟨(R Z2238 u108 108),(R Z6903 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3260 127),(R Z7542 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z376 u40 40),(R Z5306 u126 126),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1390,Z6311,Z1390,Z1390⟩,⟨(R Z2478 u40 40),(R (R Z7068 u10 10) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3545,(R Z7730 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z695,(R Z5515 u90 90),Z695,Z695⟩,⟨Z1628,(R Z6592 u116 116),Z1628,Z1628⟩,⟨(R u113 Z2732 113),(R (R Z7171 u10 10) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6019 u68 68) u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2007 104),(R (R Z6761 u68 68) u116 116),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2986 u60 60),Z7330,(R Z2986 u60 60),(R Z2986 u60 60)⟩,(R (R Z4271 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5114 u90 90) u126 126),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1187,Z6174,Z1187,Z1187⟩,⟨Z2330,(R Z6951 u88 88),Z2330,Z2330⟩,⟨Z3318,Z7578,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5332 u22 22) u86 86) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6394 u88 88),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2530 113),(R (R Z7094 u10 10) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3616,(R Z7773 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z716,Z5605,Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6659,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7209 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3842⟩,⟨⟨Z917,Z6051,Z917,Z917⟩,⟨Z2104,(R (R Z6794 u68 68) u88 88),Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R Z7400 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4418 u90 90) u126 126)⟩⟩,⟨⟨⟨Z244,(R (R Z5201 u22 22) u86 86),Z244,Z244⟩,⟨Z1242,Z6210,Z1242,Z1242⟩,⟨(R u38 Z2357 38),(R Z6989 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3395,(R Z7602 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5365 u22 22) u86 86),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1496,Z6460,Z1496,Z1496⟩,⟨(R u49 Z2549 49),(R Z7114 u10 10),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3661,(R Z7852 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z744 79),Z5838,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1797 100),(R Z6707 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2849 127),(R Z7235 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3886⟩,⟨⟨Z972,(R Z6090 u116 116),Z972,Z972⟩,⟨Z2136,(R Z6816 u68 68),Z2136,Z2136⟩,⟨(R u127 Z3163 127),Z7488,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4752 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,Z6096,Z979,Z979⟩,⟨Z2142,(R Z6831 u68 68),Z2142,Z2142⟩,⟨Z3194,(R (R Z7498 u88 88) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z284,(R (R (R Z5207 u22 22) u86 86) u126 126),Z284,Z284⟩,⟨(R Z1285 u90 90),(R Z6222 u116 116),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2362 38),(R Z6998 u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3433,Z7611,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5370 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,Z6511,Z1503,Z1503⟩,⟨(R u113 Z2574 113),(R Z7119 u10 10),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3683⟩,⟨⟨(R u79 Z749 79),(R Z5849 u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R Z6716 u68 68),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116)⟩,⟨Z2872,Z7244,Z2872,Z2872⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4855,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z6120 u10 10),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R Z2183 u108 108),(R Z6884 u10 10),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3248 127),(R Z7523 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z341 79),Z5288,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1343,Z6260,Z1343,Z1343⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z7043 u10 10),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3496,Z7695,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5411 u22 22) u86 86) u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6563,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R Z7149 u10 10) u116 116),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3749⟩,⟨⟨(R u15 Z767 15),(R Z5980 u68 68),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1941 38),(R (R Z6747 u10 10) u68 68),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2947 113),(R Z7291 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4237⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5080 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1153,(R Z6156 u10 10),Z1153,Z1153⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6914 u116 116),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u63 Z3268 63),(R Z7555 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z5315 u22 22) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u12 Z1397 12),Z6342,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u49 Z2511 49),(R Z7080 u10 10),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3566,(R Z7745 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z704,(R Z5538 u90 90),Z704,Z704⟩,⟨Z1645,Z6608,Z1645,Z1645⟩,⟨(R u113 Z2744 113),Z7180,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3800⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6031 u10 10),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6769 u68 68),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u124 Z2994 124),(R Z7350 u116 116),(R u124 Z2994 124),(R u124 Z2994 124)⟩,(R (R Z4288 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5174,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1192,Z6186,Z1192,Z1192⟩,⟨Z2344,(R Z6958 u88 88),Z2344,Z2344⟩,⟨Z3325,Z7587,Z3325,Z3325⟩⟩,⟨⟨Z455,(R (R (R Z5337 u22 22) u86 86) u90 90),Z455,Z455⟩,⟨Z1478,Z6409,Z1478,Z1478⟩,⟨(R u113 Z2537 113),(R Z7099 u10 10),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3632,(R Z7805 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z721,(R Z5704 u126 126),Z721,Z721⟩,⟨(R u100 Z1752 100),Z6668,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u63 Z2808 63),Z7215,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3861⟩,⟨⟨Z949,Z6063,Z949,Z949⟩,⟨Z2110,(R (R Z6800 u68 68) u88 88),Z2110,Z2110⟩,⟨(R u124 (R Z3119 u116 116) 124),Z7422,(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4785 u22 22) u86 86) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z983,(R Z6103 u10 10),Z983,Z983⟩,⟨(R u44 Z2150 44),(R Z6837 u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3198,(R Z7502 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5222 u90 90),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1290,Z6231,Z1290,Z1290⟩,⟨(R u38 Z2366 38),(R Z7013 u116 116),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3455,Z7629,Z3455,Z3455⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z5393 u22 22) u86 86),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1510,Z6535,Z1510,Z1510⟩,⟨(R Z2593 u116 116),(R (R Z7125 u10 10) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3697⟩,⟨⟨(R u79 Z754 79),(R Z5865 u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1917,(R Z6721 u68 68),Z1917,Z1917⟩,⟨(R Z2883 u40 40),Z7249,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5057 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),(R Z6130 u10 10),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2189,(R Z6890 u10 10),Z2189,Z2189⟩,⟨(R u127 Z3252 127),(R Z7530 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z349,Z5294,Z349,Z349⟩,⟨Z1369,(R Z6284 u116 116),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7052 u10 10),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3505,Z7708,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z659 79),(R Z5418 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6571,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2672 u36 36) u60 60),(R (R Z7160 u10 10) u116 116),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3760⟩,⟨⟨(R u79 Z788 79),(R Z5995 u68 68),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z6751 u68 68),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u113 Z2956 113),(R Z7309 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4250 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5084 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,(R Z6163 u10 10),Z1171,Z1171⟩,⟨Z2300,Z6930,Z2300,Z2300⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7563 u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5321 u22 22) u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u12 Z1406 12),(R Z6359 u88 88),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u49 Z2518 49),(R (R Z7085 u10 10) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3589,Z7758,Z3589,Z3589⟩⟩,⟨⟨Z708,(R (R Z5571 u90 90) u126 126),Z708,Z708⟩,⟨(R Z1656 u88 88),(R Z6619 u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u38 Z2761 38),Z7200,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3826⟩,⟨⟨Z888,Z6036,Z888,Z888⟩,⟨(R u104 Z2066 104),(R Z6777 u68 68),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3030 63),(R Z7367 u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R (R Z4298 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5189 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1202,Z6194,Z1202,Z1202⟩,⟨Z2349,Z6969,Z2349,Z2349⟩,⟨Z3352,Z7593,Z3352,Z3352⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5346 u22 22) u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1482,Z6416,Z1482,Z1482⟩,⟨(R u49 Z2542 49),(R Z7105 u10 10),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3639,(R Z7816 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z728 15),Z5739,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,(R Z6692 u116 116),Z1765,Z1765⟩,⟨(R u63 Z2826 63),Z7219,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3874⟩,⟨⟨Z964,Z6070,Z964,Z964⟩,⟨Z2116,(R (R Z6805 u68 68) u88 88),Z2116,Z2116⟩,⟨(R u124 (R (R Z3123 u108 108) u116 116) 124),(R Z7450 u116 116),(R u124 (R (R Z3123 u108 108) u116 116) 124),(R u124 (R (R Z3123 u108 108) u116 116) 124)⟩,Z4622⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4791 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z987,(R Z6108 u10 10),Z987,Z987⟩,⟨Z2169,(R (R Z6853 u68 68) u116 116),Z2169,Z2169⟩,⟨Z3202,(R Z7512 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z308 15),(R Z5230 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1297,(R Z6240 u88 88),Z1297,Z1297⟩,⟨Z2375,Z7032,Z2375,Z2375⟩,⟨Z3462,(R Z7640 u116 116),Z3462,Z3462⟩⟩,⟨⟨Z618,(R (R Z5399 u22 22) u86 86),Z618,Z618⟩,⟨Z1519,Z6540,Z1519,Z1519⟩,⟨(R u49 Z2598 49),(R Z7131 u10 10),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3725⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5959 u10 10) u68 68),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z1922 u102 102),(R (R Z6732 u10 10) u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 Z2899 104),(R Z7262 u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩,(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5069,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1071 u86 86),(R Z6135 u10 10),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2230,(R Z6899 u10 10),Z2230,Z2230⟩,⟨(R u127 Z3257 127),(R (R Z7536 u88 88) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z364,Z5299,Z364,Z364⟩,⟨Z1377,Z6292,Z1377,Z1377⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7065 u10 10) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3525,(R Z7727 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z691,Z5490,Z691,Z691⟩,⟨Z1606,Z6587,Z1606,Z1606⟩,⟨(R u49 Z2719 49),(R Z7168 u10 10),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3764⟩,⟨⟨Z811,(R Z6008 u68 68),Z811,Z811⟩,⟨(R Z2002 u40 40),(R Z6755 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2975,(R Z7319 u88 88),Z2975,Z2975⟩,(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z5103 u90 90),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1179 u88 88),Z6170,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2327,(R Z6947 u88 88),Z2327,Z2327⟩,⟨(R u127 Z3299 127),Z7567,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5327 u22 22) u86 86) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u124 Z1427 124),(R Z6388 u88 88),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2527 113),(R (R Z7091 u10 10) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3613,(R Z7766 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z713,Z5591,Z713,Z713⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6624,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2775 u22 22),(R Z7205 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3830⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z6046 u88 88),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6790 u68 68) u116 116),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7395 u116 116),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R (R Z4303 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5196 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,Z6200,Z1236,Z1236⟩,⟨Z2354,Z6982,Z2354,Z2354⟩,⟨Z3378,Z7597,Z3378,Z3378⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5356 u22 22) u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1493,Z6443,Z1493,Z1493⟩,⟨(R u49 Z2546 49),(R Z7109 u10 10),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3647,(R Z7840 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z741 15),Z5823,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),(R Z6703 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2841 127),Z7225,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3880⟩,⟨⟨Z969,Z6080,Z969,Z969⟩,⟨Z2133,(R Z6812 u68 68),Z2133,Z2133⟩,⟨(R u63 Z3128 63),Z7477,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4670 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4795 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R (R Z6116 u10 10) u88 88),Z998,Z998⟩,⟨Z2179,(R Z6879 u68 68),Z2179,Z2179⟩,⟨(R u63 Z3234 63),(R Z7518 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z331 79),Z5262,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1306,Z6248,Z1306,Z1306⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z7039 u10 10) u88 88),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3489,Z7674,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5405 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),Z6556,(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2633 113),(R Z7136 u10 10),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3735⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z5964 u68 68),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u38 Z1931 38),(R (R Z6737 u10 10) u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2932 49),Z7282,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4186 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R Z6146 u10 10),Z1129,Z1129⟩,⟨(R Z2240 u108 108),Z6906,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3261 127),(R (R Z7543 u88 88) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z377 u40 40),Z5307,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1392,Z6319,Z1392,Z1392⟩,⟨(R u104 Z2494 104),(R Z7069 u10 10),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3546,(R Z7731 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z696 u10 10),(R Z5517 u90 90),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1629,Z6595,Z1629,Z1629⟩,⟨(R u113 Z2733 113),(R Z7172 u10 10),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6023 u68 68),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2009 104),(R Z6762 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2988 u60 60),Z7331,(R Z2988 u60 60),(R Z2988 u60 60)⟩,(R (R Z4272 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5127,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1188,(R Z6178 u88 88),Z1188,Z1188⟩,⟨Z2338,(R Z6953 u88 88),Z2338,Z2338⟩,⟨Z3319,Z7580,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5333 u22 22) u86 86) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R Z6398 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R Z7095 u10 10),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3617,(R Z7784 u116 116),Z3617,Z3617⟩⟩,⟨⟨Z717,(R Z5607 u126 126),Z717,Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6660,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),(R Z7211 u88 88),(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩,Z3847⟩,⟨⟨Z922,Z6058,Z922,Z922⟩,⟨Z2105,(R (R Z6795 u68 68) u88 88),Z2105,Z2105⟩,⟨(R u127 Z3063 127),(R Z7409 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4426⟩⟩,⟨⟨⟨Z247,(R (R Z5202 u22 22) u86 86),Z247,Z247⟩,⟨Z1259,Z6211,Z1259,Z1259⟩,⟨Z2358,Z6990,Z2358,Z2358⟩,⟨Z3397,Z7604,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5366 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1497,Z6494,Z1497,Z1497⟩,⟨(R u49 Z2550 49),(R (R Z7115 u10 10) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3670⟩,⟨⟨(R u79 Z745 79),Z5839,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1799 100),Z6711,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2850 127),Z7236,(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R Z3986 u22 22) u86 86)⟩,⟨⟨Z973,(R Z6091 u116 116),Z973,Z973⟩,⟨(R u44 Z2137 44),(R Z6817 u68 68),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3164 127),(R Z7490 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4781,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,Z6099,Z980,Z980⟩,⟨Z2144,(R Z6833 u68 68),Z2144,Z2144⟩,⟨Z3195,(R Z7499 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z294 u86 86),(R Z5208 u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1286 u90 90),(R Z6223 u116 116),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2363 38),Z6999,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3434,Z7619,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5372 u22 22) u86 86) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1504,(R Z6522 u116 116),Z1504,Z1504⟩,⟨(R u113 Z2575 113),(R Z7120 u10 10),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3684⟩,⟨⟨(R u79 Z750 79),Z5853,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R (R Z6717 u68 68) u88 88),Z1871,Z1871⟩,⟨Z2877,(R Z7245 u116 116),Z2877,Z2877⟩,Z4018⟩⟩,⟨⟨⟨Z35,Z4883,Z35,Z35⟩,⟨Z1023,(R Z6123 u10 10),Z1023,Z1023⟩,⟨(R Z2185 u108 108),(R (R Z6887 u10 10) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3249 127),(R Z7527 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5291 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1362,Z6264,Z1362,Z1362⟩,⟨(R (R Z2400 u102 102) u126 126),(R Z7044 u10 10),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3498,Z7696,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5412 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6564,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2669 u60 60),(R Z7150 u10 10),(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3756⟩,⟨⟨(R u15 Z768 15),(R Z5986 u68 68),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1942 38),(R Z6748 u68 68),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2952 113),Z7292,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4238⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5081 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,(R (R Z6158 u10 10) u116 116),Z1154,Z1154⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6915,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u63 Z3272 63),(R Z7556 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z5316 u22 22) u86 86),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1399,(R Z6350 u88 88),Z1399,Z1399⟩,⟨(R u49 Z2514 49),(R (R Z7082 u10 10) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3572,Z7746,Z3572,Z3572⟩⟩,⟨⟨Z705,(R Z5539 u90 90),Z705,Z705⟩,⟨(R Z1653 u88 88),Z6615,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2745 113),Z7184,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3810⟩,⟨⟨Z864,(R Z6032 u10 10),Z864,Z864⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6771 u68 68),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u124 Z3005 124),Z7351,(R u124 Z3005 124),(R u124 Z3005 124)⟩,(R (R Z4290 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5177 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1199,Z6187,Z1199,Z1199⟩,⟨Z2345,Z6960,Z2345,Z2345⟩,⟨Z3326,Z7588,Z3326,Z3326⟩⟩,⟨⟨Z492,(R (R (R (R Z5339 u22 22) u86 86) u90 90) u126 126),Z492,Z492⟩,⟨Z1479,Z6410,Z1479,Z1479⟩,⟨(R u113 Z2538 113),(R Z7101 u10 10),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3633,(R Z7812 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z722,Z5732,Z722,Z722⟩,⟨(R u100 Z1753 100),Z6671,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u63 Z2811 63),Z7216,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3866⟩,⟨⟨Z950,Z6064,Z950,Z950⟩,⟨Z2112,(R (R Z6802 u68 68) u88 88),Z2112,Z2112⟩,⟨(R u124 (R Z3120 u108 108) 124),Z7440,(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4786 u22 22) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z984,(R Z6104 u10 10),Z984,Z984⟩,⟨Z2153,(R Z6838 u68 68),Z2153,Z2153⟩,⟨Z3199,(R Z7508 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5223 u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1292,Z6232,Z1292,Z1292⟩,⟨Z2367,Z7014,Z2367,Z2367⟩,⟨Z3456,(R Z7630 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),(R (R Z5394 u22 22) u86 86),(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨Z1512,Z6536,Z1512,Z1512⟩,⟨Z2594,(R Z7126 u10 10),Z2594,Z2594⟩,Z3699⟩,⟨⟨(R u79 Z755 79),(R Z5955 u68 68),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1918 u102 102),(R (R Z6728 u68 68) u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2884 u40 40),(R Z7254 u116 116),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5059 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1063,(R Z6131 u10 10),Z1063,Z1063⟩,⟨(R u44 Z2191 44),(R Z6891 u10 10),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3253 127),(R Z7531 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z353,Z5295,Z353,Z353⟩,⟨Z1370,Z6286,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7054 u10 10) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3517,(R Z7709 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z660 79),(R Z5419 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6572,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z7161 u10 10),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3761⟩,⟨⟨(R u79 Z792 79),(R Z5996 u68 68),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6752 u68 68),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u113 Z2958 113),(R Z7310 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5085 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1174,(R Z6164 u10 10),Z1174,Z1174⟩,⟨Z2318,(R Z6943 u116 116),Z2318,Z2318⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7564 u88 88) u116 116),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5323 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u12 Z1408 12),(R Z6362 u88 88),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u49 Z2524 49),(R (R Z7086 u10 10) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3593,(R Z7763 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z709,(R (R Z5576 u90 90) u126 126),Z709,Z709⟩,⟨(R Z1657 u88 88),(R Z6620 u116 116),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2764,(R Z7202 u88 88),Z2764,Z2764⟩,Z3827⟩,⟨⟨(R Z889 u22 22),Z6040,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6778 u68 68),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u63 Z3037 63),Z7375,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4300 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5193 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1203 u22 22),Z6195,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u38 Z2350 38),Z6970,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3357,(R Z7594 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5348 u22 22) u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1483,Z6419,Z1483,Z1483⟩,⟨(R u49 Z2543 49),(R Z7106 u10 10),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3641,Z7817,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z730 15),(R Z5751 u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1786 u36 36),Z6695,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2834 127),Z7221,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3875⟩,⟨⟨Z965,Z6071,Z965,Z965⟩,⟨Z2122,(R Z6808 u68 68),Z2122,Z2122⟩,⟨Z3124,Z7451,Z3124,Z3124⟩,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4792 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,(R Z6110 u10 10),Z988,Z988⟩,⟨Z2170,(R (R Z6860 u68 68) u116 116),Z2170,Z2170⟩,⟨Z3203,(R Z7513 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z309 15),(R Z5231 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1299,Z6242,Z1299,Z1299⟩,⟨Z2378,(R Z7034 u116 116),Z2378,Z2378⟩,⟨Z3465,Z7641,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5400 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1526 u22 22),Z6547,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2606 49),(R Z7133 u10 10),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3726⟩,⟨⟨(R u15 Z760 15),(R (R Z5960 u10 10) u68 68),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,(R (R (R Z6734 u10 10) u68 68) u88 88),Z1923,Z1923⟩,⟨(R (R Z2907 u88 88) u116 116),Z7263,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,(R (R Z4127 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5070,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u86 86),(R Z6136 u10 10),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2236 u108 108),(R Z6900 u10 10),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3258 127),(R Z7537 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z365,(R Z5302 u126 126),Z365,Z365⟩,⟨Z1381,Z6306,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7066 u10 10),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3536,Z7728,Z3536,Z3536⟩⟩,⟨⟨(R Z693 u10 10),(R Z5505 u126 126),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1617,Z6588,Z1617,Z1617⟩,⟨(R u113 Z2727 113),(R Z7169 u10 10),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3765⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6015 u68 68),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2004 104),(R Z6756 u68 68),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2983,Z7321,Z2983,Z2983⟩,(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z5104 u90 90),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1180 u88 88),Z6171,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2328,(R Z6949 u88 88),Z2328,Z2328⟩,⟨(R u127 Z3300 127),Z7568,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1429 124),(R (R Z6390 u88 88) u116 116),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u113 Z2528 113),(R (R (R Z7092 u10 10) u88 88) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3614,(R Z7767 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z714,Z5602,Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6627,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z7206 u88 88),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3831⟩,⟨⟨(R Z914 u90 90),(R Z6048 u88 88),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2083,(R Z6791 u68 68),Z2083,Z2083⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7396 u116 116),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R (R Z4304 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5197 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1239,Z6203,Z1239,Z1239⟩,⟨Z2355,Z6984,Z2355,Z2355⟩,⟨Z3392,Z7599,Z3392,Z3392⟩⟩,⟨⟨Z512,(R (R Z5360 u22 22) u86 86),Z512,Z512⟩,⟨Z1494,Z6446,Z1494,Z1494⟩,⟨(R u49 Z2547 49),(R Z7110 u10 10),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3649,(R Z7849 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z742 79),Z5824,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,(R Z6704 u116 116),Z1791,Z1791⟩,⟨(R u127 Z2846 127),Z7226,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3881⟩,⟨⟨Z970,Z6087,Z970,Z970⟩,⟨Z2134,(R Z6814 u68 68),Z2134,Z2134⟩,⟨(R u63 Z3140 63),Z7484,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4718 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4796 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z6117 u10 10),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2180,(R (R Z6881 u68 68) u116 116),Z2180,Z2180⟩,⟨(R u63 Z3237 63),(R (R Z7519 u88 88) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z334 79),Z5264,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1311 u10 10),Z6250,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R Z2396 u102 102),(R Z7040 u10 10),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3491,Z7689,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5407 u22 22) u86 86) u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z6559 u116 116),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u113 Z2634 113),(R (R Z7142 u10 10) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3739⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z5968 u68 68),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u38 Z1932 38),(R (R Z6738 u10 10) u68 68),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2940 113),(R Z7287 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4190 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5075 u22 22) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1130,(R Z6147 u10 10),Z1130,Z1130⟩,⟨Z2241,Z6907,Z2241,Z2241⟩,⟨(R u127 Z3263 127),(R Z7544 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z5309 u126 126),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1393,Z6320,Z1393,Z1393⟩,⟨(R u104 Z2495 104),(R Z7070 u10 10),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3547,Z7732,Z3547,Z3547⟩⟩,⟨⟨(R Z697 u10 10),(R Z5518 u90 90),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1630,Z6596,Z1630,Z1630⟩,⟨(R u113 Z2738 113),(R Z7174 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6027 u68 68),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2010 104),(R Z6763 u68 68),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2989 u60 60),Z7343,(R Z2989 u60 60),(R Z2989 u60 60)⟩,(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,(R Z5137 u126 126),Z194,Z194⟩,⟨Z1189,Z6182,Z1189,Z1189⟩,⟨Z2341,(R Z6955 u88 88),Z2341,Z2341⟩,⟨Z3320,Z7584,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5334 u22 22) u86 86) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R Z6399 u88 88),Z1452,Z1452⟩,⟨(R u113 Z2533 113),(R Z7096 u10 10),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3618,(R Z7791 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z718,(R Z5662 u126 126),Z718,Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6663 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R Z7212 u88 88) u116 116),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩,Z3848⟩,⟨⟨Z940,Z6059,Z940,Z940⟩,⟨Z2107,(R (R Z6796 u68 68) u88 88),Z2107,Z2107⟩,⟨(R u124 Z3101 124),(R Z7410 u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩,Z4454⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R Z5203 u22 22) u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1274,Z6218,Z1274,Z1274⟩,⟨(R u38 Z2359 38),Z6991,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3399,Z7608,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5367 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,Z6495,Z1499,Z1499⟩,⟨(R u49 Z2551 49),(R Z7116 u10 10),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3672⟩,⟨⟨(R u79 Z746 79),(R Z5842 u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1800 100),(R (R Z6713 u10 10) u68 68),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2852 127),Z7237,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z3988 u22 22) u86 86)⟩,⟨⟨Z974,(R Z6092 u116 116),Z974,Z974⟩,⟨(R u44 Z2138 44),(R (R Z6826 u68 68) u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3165 127),(R Z7491 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4768 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4783 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z981,Z6100,Z981,Z981⟩,⟨(R u44 Z2147 44),(R Z6835 u68 68),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3196,(R Z7500 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R Z295 u102 102),Z5215,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1287,Z6227,Z1287,Z1287⟩,⟨Z2364,(R Z7006 u116 116),Z2364,Z2364⟩,⟨Z3436,(R Z7620 u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5390 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1506,(R Z6523 u116 116),Z1506,Z1506⟩,⟨(R u113 Z2576 113),(R Z7122 u10 10),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3686⟩,⟨⟨(R u79 Z751 79),(R Z5856 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1873 38),(R Z6718 u68 68),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2880 u40 40),Z7246,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4888 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1044 u22 22),(R Z6126 u10 10),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2186 u108 108),(R Z6888 u10 10),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3250 127),(R (R Z7528 u88 88) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z344 79),Z5292,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,Z6272,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7050 u10 10) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3500,Z7701,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5414 u22 22) u86 86) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6566,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2670 u36 36),(R Z7151 u10 10),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3758⟩,⟨⟨(R u79 Z786 79),(R Z5991 u68 68),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1943 38),(R Z6749 u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2953 113),Z7296,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4239⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5082 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z6159 u10 10) u116 116),Z1167,Z1167⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),(R Z6918 u88 88),(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u63 Z3273 63),(R (R Z7561 u88 88) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z406,(R (R Z5319 u22 22) u86 86),Z406,Z406⟩,⟨(R u12 Z1400 12),(R Z6354 u88 88),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u49 Z2515 49),(R (R Z7083 u10 10) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3575,Z7755,Z3575,Z3575⟩⟩,⟨⟨Z706,(R Z5566 u90 90),Z706,Z706⟩,⟨(R Z1654 u88 88),Z6616,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2753,(R Z7185 u116 116),Z2753,Z2753⟩,Z3813⟩,⟨⟨(R Z886 u22 22),Z6034,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u104 Z2064 104),(R Z6775 u68 68),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z3016 u90 90) u126 126),(R Z7359 u116 116),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩,(R (R Z4292 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5183,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,Z6190,Z1200,Z1200⟩,⟨Z2347,Z6963,Z2347,Z2347⟩,⟨Z3327,Z7589,Z3327,Z3327⟩⟩,⟨⟨Z503,(R (R Z5341 u22 22) u86 86),Z503,Z503⟩,⟨Z1480,Z6411,Z1480,Z1480⟩,⟨(R u113 Z2540 113),(R Z7103 u10 10),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3635,Z7813,Z3635,Z3635⟩⟩,⟨⟨Z723,Z5735,Z723,Z723⟩,⟨(R u100 Z1754 100),(R Z6690 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u63 Z2814 63),Z7217,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3868⟩,⟨⟨Z952,Z6067,Z952,Z952⟩,⟨Z2113,(R (R (R Z6803 u68 68) u88 88) u116 116),Z2113,Z2113⟩,⟨(R u124 (R (R Z3121 u108 108) u116 116) 124),(R Z7441 u116 116),(R u124 (R (R Z3121 u108 108) u116 116) 124),(R u124 (R (R Z3121 u108 108) u116 116) 124)⟩,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4787 u22 22) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,(R Z6106 u10 10),Z985,Z985⟩,⟨Z2167,(R (R Z6845 u68 68) u116 116),Z2167,Z2167⟩,⟨Z3200,(R (R Z7509 u88 88) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z5224 u90 90),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1293,Z6234,Z1293,Z1293⟩,⟨(R u38 Z2368 38),(R Z7024 u116 116),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3458,(R Z7631 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R (R Z5396 u22 22) u86 86) u126 126),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1513,Z6538,Z1513,Z1513⟩,⟨(R u49 Z2596 49),(R Z7127 u10 10),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3703⟩,⟨⟨(R u79 Z757 79),(R Z5956 u68 68),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1919 u102 102),(R Z6729 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2885 u40 40),Z7255,(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5062,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1064,(R Z6132 u10 10),Z1064,Z1064⟩,⟨(R u44 Z2197 44),(R Z6893 u10 10),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3254 127),(R Z7533 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z354,(R Z5297 u126 126),Z354,Z354⟩,⟨Z1375,Z6288,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7055 u10 10),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3519,Z7710,Z3519,Z3519⟩⟩,⟨⟨Z671,(R Z5427 u90 90),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6579,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),(R Z7162 u10 10),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3762⟩,⟨⟨(R u79 Z793 79),(R Z6000 u68 68),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1977,(R Z6753 u68 68),Z1977,Z1977⟩,⟨Z2965,(R (R Z7317 u88 88) u116 116),Z2965,Z2965⟩,(R (R Z4256 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5087 u22 22) u86 86) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1176 u88 88),(R Z6166 u10 10),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2319,Z6944,Z2319,Z2319⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7565 u88 88) u116 116),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z5324 u22 22) u86 86),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u12 Z1411 12),(R Z6368 u88 88),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u113 Z2525 113),(R (R Z7087 u10 10) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3595,Z7764,Z3595,Z3595⟩⟩,⟨⟨Z711,(R Z5581 u90 90),Z711,Z711⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6622,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2765 38),(R Z7203 u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3828⟩,⟨⟨Z906,Z6042,Z906,Z906⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6783 u68 68),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7392 u116 116),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R (R Z4301 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5194 u22 22) u86 86) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1205 u22 22),Z6196,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2351,Z6971,Z2351,Z2351⟩,⟨Z3359,Z7595,Z3359,Z3359⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5349 u22 22) u86 86),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1490,(R Z6438 u116 116),Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R Z7107 u10 10),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3642,(R Z7837 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z731 15),Z5819,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1787 u36 36),Z6699,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2837 127),Z7223,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3878⟩,⟨⟨Z966,Z6072,Z966,Z966⟩,⟨Z2130,(R Z6809 u68 68),Z2130,Z2130⟩,⟨(R u63 Z3125 63),(R Z7465 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4646 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4793 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z6112 u10 10),Z989,Z989⟩,⟨Z2171,(R Z6861 u68 68),Z2171,Z2171⟩,⟨(R u63 Z3232 63),(R Z7514 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z320 15),Z5251,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1301,Z6244,Z1301,Z1301⟩,⟨Z2381,(R Z7035 u116 116),Z2381,Z2381⟩,⟨Z3467,Z7642,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5402 u22 22) u86 86) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1529,Z6548,Z1529,Z1529⟩,⟨(R u49 Z2610 49),(R (R Z7134 u10 10) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3729⟩,⟨⟨(R u15 Z761 15),(R Z5962 u68 68),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1929 38),(R (R Z6735 u10 10) u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2920 49),(R Z7269 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4134 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5072 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1074 u86 86),(R Z6139 u10 10),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2237 u108 108),Z6901,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3259 127),(R Z7538 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z375 u40 40),Z5303,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1389,Z6310,Z1389,Z1389⟩,⟨Z2454,(R Z7067 u10 10),Z2454,Z2454⟩,⟨Z3542,Z7729,Z3542,Z3542⟩⟩,⟨⟨(R Z694 u10 10),(R Z5510 u90 90),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1627,(R Z6591 u116 116),Z1627,Z1627⟩,⟨(R u113 Z2731 113),(R (R Z7170 u10 10) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6016 u68 68),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2006 104),(R Z6760 u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2984,Z7322,Z2984,Z2984⟩,(R (R Z4270 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z5111 u90 90),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1181,Z6172,Z1181,Z1181⟩,⟨Z2329,(R Z6950 u88 88),Z2329,Z2329⟩,⟨Z3317,Z7577,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5329 u22 22) u86 86) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 Z1438 124),(R (R Z6392 u88 88) u116 116),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u113 Z2529 113),(R (R Z7093 u10 10) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3615,Z7768,Z3615,Z3615⟩⟩,⟨⟨Z715,Z5604,Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6628,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z7207 u88 88),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3832⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z6050,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2093,(R (R Z6793 u68 68) u88 88),Z2093,Z2093⟩,⟨(R u127 Z3056 127),Z7397,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R (R Z4310 u22 22) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5200 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1241,Z6204,Z1241,Z1241⟩,⟨(R u38 Z2356 38),Z6988,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3394,Z7601,Z3394,Z3394⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R (R Z5362 u22 22) u86 86) u126 126),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1495,Z6448,Z1495,Z1495⟩,⟨(R u49 Z2548 49),(R Z7112 u10 10),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3651,(R Z7850 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z743 79),Z5828,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1796 100),(R Z6706 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2847 127),Z7227,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3885⟩,⟨⟨Z971,(R Z6089 u116 116),Z971,Z971⟩,⟨Z2135,(R (R Z6815 u68 68) u116 116),Z2135,Z2135⟩,⟨(R u127 Z3162 127),(R Z7486 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4798 u22 22) u86 86) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z6118 u10 10),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2181,(R (R Z6882 u68 68) u116 116),Z2181,Z2181⟩,⟨(R u63 Z3238 63),(R Z7520 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z5267 u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1314 u10 10),Z6252,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R Z2397 u126 126),(R Z7041 u10 10),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3493,Z7693,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5408 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),(R Z6560 u116 116),(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,⟨(R u113 Z2635 113),(R Z7143 u10 10),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3741⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5974 u68 68) u88 88),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u38 Z1933 38),(R (R (R Z6745 u10 10) u68 68) u116 116),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2943 113),Z7289,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4192 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5076 u22 22) u86 86),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1141,(R Z6148 u10 10),Z1141,Z1141⟩,⟨(R u44 Z2243 44),Z6909,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3266 63),(R Z7545 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z379 u40 40),(R Z5311 u126 126),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1394,(R Z6338 u116 116),Z1394,Z1394⟩,⟨(R Z2503 u108 108),(R Z7071 u10 10),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3553,(R Z7738 u116 116),Z3553,Z3553⟩⟩,⟨⟨Z702,(R (R Z5531 u90 90) u126 126),Z702,Z702⟩,⟨Z1631,Z6599,Z1631,Z1631⟩,⟨(R u113 Z2739 113),Z7177,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3795⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6028 u68 68),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,(R (R Z6765 u68 68) u88 88),Z2029,Z2029⟩,⟨Z2990,Z7345,Z2990,Z2990⟩,(R (R Z4286 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5147 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1190,Z6183,Z1190,Z1190⟩,⟨Z2342,(R (R Z6956 u88 88) u116 116),Z2342,Z2342⟩,⟨Z3323,(R Z7585 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1464,Z6407,Z1464,Z1464⟩,⟨(R u113 Z2534 113),(R Z7097 u10 10),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3619,(R Z7794 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z719,Z5683,Z719,Z719⟩,⟨Z1712,(R Z6664 u116 116),Z1712,Z1712⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),(R Z7213 u88 88),(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,Z3849⟩,⟨⟨Z941,Z6060,Z941,Z941⟩,⟨Z2108,(R (R Z6797 u68 68) u88 88),Z2108,Z2108⟩,⟨(R u124 Z3110 124),Z7413,(R u124 Z3110 124),(R u124 Z3110 124)⟩,Z4458⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z5204 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1282 u90 90),Z6219,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2360,Z6993,Z2360,Z2360⟩,⟨Z3403,(R Z7609 u116 116),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5368 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,Z6500,Z1500,Z1500⟩,⟨(R u113 Z2572 113),(R Z7117 u10 10),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3680⟩,⟨⟨(R u79 Z747 79),Z5843,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,(R Z6714 u68 68),Z1817,Z1817⟩,⟨Z2855,Z7238,Z2855,Z2855⟩,Z3998⟩,⟨⟨Z976,Z6094,Z976,Z976⟩,⟨(R u44 Z2139 44),(R Z6829 u68 68),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3166 127),(R Z7492 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4777⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26565 ok26565)
