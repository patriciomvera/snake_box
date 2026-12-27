import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s20570 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 917571) (lf 57349) (lf 57349)) (node (lf 15839232170) (lf 105012488011784) (lf 15839232170) (lf 15839232170)) (node (lf 1549287205854937112) (lf 882786896999645204) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 1153058960071049406)) (node (node (lf 2885787659) (lf 1135012667535654928) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925142) (lf 1098983324385181746) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443613413) (lf 945859281344233520) (lf 16443613413) (lf 16443613413)) (lf 3440943)) (node (node (lf 116558702747780) (lf 10469621788) (lf 116558702747780) (lf 116558702747780)) (node (lf 96716463925156082222497824) (lf 9002677715489687502856) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449960527) (lf 7748515317645549535288) (lf 7449960527) (lf 7449960527)) (lf 3162467)) (node (node (lf 86441664369572614215221262) (lf 963870383332311094) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133605092925651) (lf 129749620228108) (lf 133605092925651) (lf 133605092925651)) (lf 66528440295481) (lf 102265520603160))) (node (node (node (lf 1335435) (lf 138551552344184) (lf 1335435) (lf 1335435)) (node (lf 1071961176664227982) (lf 111057050353676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605853) (lf 8560235087493820203028) (lf 68725718605853) (lf 68725718605853)) (lf 3260675)) (node (node (lf 1206980094371930116) (lf 864776894657298456) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12416630952) (lf 972885278027612228) (lf 12416630952) (lf 12416630952)) (node (lf 16040911015) (lf 972888576092618800) (lf 16040911015) (lf 16040911015)) (lf 3506491)) (node (node (lf 48929945329673) (lf 1376334) (lf 48929945329673) (lf 48929945329673)) (node (lf 1614019) (lf 9002812823478508863496) (lf 1614019) (lf 1614019)) (node (lf 7852679251) (lf 8707809059874974351416) (lf 7852679251) (lf 7852679251)) (lf 3441009)) (node (node (lf 4362346521) (lf 12885540928) (lf 4362346521) (lf 4362346521)) (node (lf 46734814781461) (lf 882808885621522444) (lf 46734814781461) (lf 46734814781461)) (lf 8389615675) (lf 878301993364799516))) (node (node (node (lf 13221568645) (lf 10469212176) (lf 13221568645) (lf 13221568645)) (node (lf 1089973376418857106) (lf 909808494965243924) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 942181) (lf 9002812839971183280166) (lf 942181) (lf 942181)) (lf 3391763)) (node (node (lf 1812111379) (lf 12482723864) (lf 1812111379) (lf 1812111379)) (node (lf 9224227823600260169882) (lf 1044946171204460618) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925227) (lf 6936804531906789441586) (lf 1925227) (lf 1925227)) (lf 3162439)) (node (node (lf 85232590957988797898440714) (lf 9297978763947629002798) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12027664488512300269574) (lf 9002920909869565952008) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121131123) (lf 945863680062013508) (lf 8121131123) (lf 8121131123)) (lf 3391869)) (node (node (lf 100616656707719) (lf 917582) (lf 100616656707719) (lf 100616656707719)) (node (lf 117112149942421) (lf 801722100888240148) (lf 117112149942421) (lf 117112149942421)) (lf 114852675792889672658288700) (lf 954870335063883822))) (node (node (node (lf 13356032135) (lf 1135002771930857488) (lf 13356032135) (lf 13356032135)) (node (lf 31339772698647) (lf 105015708942384) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990819) (lf 972875381952888880) (lf 1990819) (lf 1990819)) (lf 3277089)) (node (node (lf 1220629) (lf 11275567132) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 1062977062656868447) (lf 12953559197) (lf 12953559197)) (node (lf 68727060930661) (lf 9002902918560800620594) (lf 68727060930661) (lf 68727060930661)) (lf 3227987)) (node (node (lf 85837127663781805736280084) (lf 95665565319214) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053962173196812426) (lf 1044916484389896204) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147507) (lf 9002956974950468698186) (lf 8121147507) (lf 8121147507)) (lf 13086425104)) (node (node (lf 1044936279962468488) (lf 16912449656) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119311441748167) (lf 8560090972305744085012) (lf 119311441748167) (lf 119311441748167)) (lf 1007735) (lf 1135014320964337722)))) (node (node (node (node (lf 155659) (lf 16912449603) (lf 155659) (lf 155659)) (node (lf 26941189349415) (lf 1062924286098661384) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133398278219) (lf 7453376399873705295892) (lf 51133398278219) (lf 51133398278219)) (lf 8658034801)) (node (node (lf 5033517067) (lf 14630469648) (lf 5033517067) (lf 5033517067)) (node (lf 4362543159) (lf 945860937456959544) (lf 4362543159) (lf 4362543159)) (node (lf 1892455) (lf 1098981670956531760) (lf 1892455) (lf 1892455)) (lf 3162419)) (node (node (lf 3691192343) (lf 10469965852) (lf 3691192343) (lf 3691192343)) (node (lf 96718788228421268019740704) (lf 882780298319101960) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407344877742) (lf 7453376419664914595896) (lf 131407344877742) (lf 131407344877742)) (lf 3309923)) (node (node (lf 1564833) (lf 12482887738) (lf 1564833) (lf 1564833)) (node (lf 8929188018558074372242) (lf 972875381952888844) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 70926621024345) (lf 1335320))) (node (node (node (lf 7158066364012550996100) (lf 102258473893904) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62126769446929) (lf 127556167467020) (lf 62126769446929) (lf 62126769446929)) (node (lf 12839492372788973043740) (lf 8707836061681529323540) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3326211)) (node (node (lf 3154239499) (lf 1376280) (lf 3154239499) (lf 3154239499)) (node (lf 94902964506261946789871642) (lf 1044942872669577284) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9076870068535266164902) (lf 115454895603760) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408193)) (node (node (lf 84626873552489231146975240) (lf 1376368) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1613893) (lf 828737104401334280) (lf 1613893) (lf 1613893)) (node (lf 7718199347) (lf 8707836081472738623544) (lf 7718199347) (lf 7718199347)) (lf 3277173)) (node (node (lf 1319069) (lf 12885819456) (lf 1319069) (lf 1319069)) (node (lf 51133264076821) (lf 1098989367538040844) (lf 51133264076821) (lf 51133264076821)) (lf 16980599003) (lf 13087506460))) (node (node (node (lf 2617319431) (lf 1134992876326060048) (lf 2617319431) (lf 2617319431)) (node (lf 499763) (lf 1044916484390510612) (lf 499763) (lf 499763)) (node (lf 1892581) (lf 9002920926362240368678) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 5570453523) (lf 954868679756480536) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311931) (lf 1098989367538212938) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742763) (lf 7969822200036403380274) (lf 7315742763) (lf 7315742763)) (lf 3293511)) (node (node (lf 14698127515) (lf 105564793733166) (lf 14698127515) (lf 14698127515)) (node (lf 126458200121538) (lf 9002983960264349253640) (lf 126458200121538) (lf 126458200121538)) (node (lf 8121131093) (lf 8707836088069808390212) (lf 8121131093) (lf 8121131093)) (lf 3539325)) (node (node (lf 127005338427527) (lf 119860995244116) (lf 127005338427527) (lf 127005338427527)) (node (lf 134704738771093) (lf 891794094777827348) (lf 134704738771093) (lf 134704738771093)) (lf 139105067245757) (lf 878307492667850806))) (node (node (node (lf 13745036271621) (lf 963870381587218448) (lf 13745036271621) (lf 13745036271621)) (node (lf 93696104730989123407855654) (lf 111063492804656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852597349) (lf 1098976173398310960) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 46731190542357) (lf 95667980976156) (lf 46731190542357) (lf 46731190542357)) (node (lf 1135012671898730652) (lf 801715503818178568) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1639378441399517284) (lf 972875382221635634) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3490135)) (node (node (lf 846764701413228692) (lf 1135002771931398190) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1941701) (lf 828753594659684364) (lf 1941701) (lf 1941701)) (node (lf 7986896983) (lf 972892974407680082) (lf 7986896983) (lf 7986896983)) (lf 105564055535632)) (node (node (lf 58827831894059) (lf 1135024762163740750) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804116066455) (lf 7231952420594004721684) (lf 135804116066455) (lf 135804116066455)) (lf 974943) (lf 105564055650368)))) (node (node (node (node (lf 1204357) (lf 138551552344142) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122137102) (lf 12818186252) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410684874907) (lf 7748542319452104507412) (lf 120410684874907) (lf 120410684874907)) (lf 17249050817)) (node (node (lf 13624369291) (lf 116555749425168) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023607) (lf 1098983324787834936) (lf 66524816023607) (lf 66524816023607)) (node (lf 7986798663) (lf 972885277557686320) (lf 7986798663) (lf 7986798663)) (lf 3359031)) (node (node (lf 12282159251) (lf 11678318638) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231151800) (lf 1098953083654111240) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 70926084186217) (lf 9002902921859335503928) (lf 70926084186217) (lf 70926084186217)) (lf 3342697)) (node (node (lf 1237135) (lf 12483231802) (lf 1237135) (lf 1237135)) (node (lf 51133264076883) (lf 891813885987192844) (lf 51133264076883) (lf 51133264076883)) (lf 113643749955258445950812216) (lf 117660831105048))) (node (node (node (lf 4630585349) (lf 7516389392) (lf 4630585349) (lf 4630585349)) (node (lf 3959873587) (lf 134153237331980) (lf 3959873587) (lf 3959873587)) (node (lf 778319) (lf 1098959680724238356) (lf 778319) (lf 778319)) (lf 3227913)) (node (node (lf 95667109314694) (lf 837765192095219736) (lf 95667109314694) (lf 95667109314694)) (node (lf 103916399648939) (lf 909835989198389318) (lf 103916399648939) (lf 103916399648939)) (node (lf 13282196226605860044900) (lf 1044953867785797680) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522881)) (node (node (lf 84628054252200188107194376) (lf 116559507816532) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11953940565910645915652) (lf 7748515291257270468616) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443662515) (lf 1098979471933538360) (lf 16443662515) (lf 16443662515)) (lf 3375481)) (node (node (lf 1466531) (lf 954868682172563520) (lf 1466531) (lf 1466531)) (node (lf 64327672045637) (lf 134148203970572) (lf 64327672045637) (lf 64327672045637)) (lf 16846250203) (lf 1135014318951071772))) (node (node (node (lf 9597689991) (lf 117659019165712) (lf 9597689991) (lf 9597689991)) (node (lf 499769) (lf 882796792805621798) (lf 499769) (lf 499769)) (node (lf 1876131) (lf 9002812842170206535722) (lf 1876131) (lf 1876131)) (lf 3391773)) (node (node (lf 12013707411) (lf 917528) (lf 12013707411) (lf 12013707411)) (node (lf 4362575901) (lf 1062968266563772504) (lf 4362575901) (lf 4362575901)) (node (lf 15906726059) (lf 7231970451485188653106) (lf 15906726059) (lf 15906726059)) (lf 3260747)) (node (node (lf 14698373275) (lf 9298023799943902789678) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575395639430) (lf 801722100888010764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104664461525) (lf 1098986069003305028) (lf 139104664461525) (lf 139104664461525)) (lf 3441023)) (node (node (lf 8486322024707295297670) (lf 119861129461846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1098997070630109332) (lf 81370034864148) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1153060609606975724) (lf 107214598438966))) (node (node (node (lf 1188963496839159812) (lf 12482723856) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 101717107957911) (lf 134153237332016) (lf 101717107957911) (lf 101717107957911)) (node (lf 7315693637) (lf 909828284765110320) (lf 7315693637) (lf 7315693637)) (lf 3211559)) (node (node (lf 83418980732527781374738436) (lf 9297942725255005323292) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516151) (lf 666607514862911496) (lf 516151) (lf 516151)) (node (lf 1941739) (lf 8707908135768241799218) (lf 1941739) (lf 1941739)) (lf 3391835)) (node (node (lf 103364831715476) (lf 864791192066850870) (lf 103364831715476) (lf 103364831715476)) (node (lf 12322920488879339913230) (lf 103358119936012) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880279) (lf 9003074072938827055186) (lf 16577880279) (lf 16577880279)) (lf 117658683621392)) (node (node (lf 11745452171) (lf 74773166129160) (lf 11745452171) (lf 11745452171)) (node (lf 1108004270018969750) (lf 8560117993903508357140) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2105583) (lf 1335374)))) (node (node (node (node (lf 1204359) (lf 981902379597906006) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 105015708942348) (lf 131403384938639) (lf 131403384938639)) (node (lf 137453651968154) (lf 8707773011286746021908) (lf 137453651968154) (lf 137453651968154)) (lf 3195139)) (node (node (lf 15944059559941) (lf 8053981200) (lf 15944059559941) (lf 15944059559941)) (node (lf 8120639513) (lf 891820484734795844) (lf 8120639513) (lf 8120639513)) (node (lf 16577798375) (lf 1098986069003108400) (lf 16577798375) (lf 16577798375)) (lf 3522871)) (node (node (lf 14429905047) (lf 12886278208) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 7748434226463977652232) (lf 565315) (lf 565315)) (node (lf 13577380161132323242032) (lf 8707773031077955321912) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3309933)) (node (node (lf 2214830105) (lf 954865383637680186) (lf 2214830105) (lf 2214830105)) (node (lf 51132995625029) (lf 101161244229644) (lf 51132995625029) (lf 51132995625029)) (lf 2056315) (lf 8053612568))) (node (node (node (lf 172037) (lf 783712100156669968) (lf 172037) (lf 172037)) (node (lf 133603213598867) (lf 882810540257738772) (lf 133603213598867) (lf 133603213598867)) (node (lf 2105505) (lf 828753594659766310) (lf 2105505) (lf 2105505)) (lf 3244301)) (node (node (lf 26939175837705) (lf 864791188308672536) (lf 26939175837705) (lf 26939175837705)) (node (lf 138001394393259) (lf 945866978798223434) (lf 138001394393259) (lf 138001394393259)) (node (lf 128108541542568) (lf 134148203970608) (lf 128108541542568) (lf 128108541542568)) (lf 3227973)) (node (node (lf 6107144219) (lf 7822239238048180518958) (lf 6107144219) (lf 6107144219)) (node (lf 15369543813) (lf 7748524298456525225992) (lf 15369543813) (lf 15369543813)) (node (lf 16846315699) (lf 9002983988851651575868) (lf 16846315699) (lf 16846315699)) (lf 3539321)) (node (node (lf 1324114369164140550) (lf 1135012667536113728) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 119311307530437) (lf 7453232284685629177876) (lf 119311307530437) (lf 119311307530437)) (lf 2072701) (lf 11275624568))) (node (node (node (lf 11208351879) (lf 11677319184) (lf 11208351879) (lf 11208351879)) (node (lf 958525) (lf 891817740988891178) (lf 958525) (lf 958525)) (node (lf 1892515) (lf 846774590507466800) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 12013756563) (lf 116556286296088) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 129755190755420) (lf 12953559227) (lf 12953559227)) (node (lf 15772246187) (lf 882803389674061874) (lf 15772246187) (lf 15772246187)) (lf 3457359)) (node (node (lf 51129237020685) (lf 119858445107246) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175256455500754599946) (lf 909808493555515404) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 134706416615636) (lf 9002920943954426413126) (lf 134706416615636) (lf 134706416615636)) (lf 105564055560256)) (node (node (lf 128105521160329) (lf 14630649946) (lf 128105521160329) (lf 128105521160329)) (node (lf 48934106587207) (lf 6789203541226405904404) (lf 48934106587207) (lf 48934106587207)) (lf 1153060609204256956) (lf 12482797626))) (node (node (node (lf 11275411588) (lf 12885426192) (lf 11275411588) (lf 11275411588)) (node (lf 100617327796375) (lf 97862910967858) (lf 100617327796375) (lf 100617327796375)) (node (lf 827461) (lf 1044936275599491120) (lf 827461) (lf 827461)) (lf 3195179)) (node (node (lf 954848892909928580) (lf 837755300114546716) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564855) (lf 7969660047360073564168) (lf 1564855) (lf 1564855)) (node (lf 2072813) (lf 7453331383668640809016) (lf 2072813) (lf 2072813)) (lf 3277149)) (node (node (lf 221199) (lf 12214796342) (lf 221199) (lf 221199)) (node (lf 102157552558725185994768402) (lf 115454224236556) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 1099008059235991644) (lf 16577650871) (lf 16577650871)) (lf 138549404860432)) (node (node (lf 102816082649227) (lf 882810539452432392) (lf 102816082649227) (lf 102816082649227)) (node (lf 48934106603545) (lf 8560136008302017871892) (lf 48934106603545) (lf 48934106603545)) (lf 2056383) (lf 14362894422))))) (node (node (node (node (node (lf 90117) (lf 1597552) (lf 90117) (lf 90117)) (node (lf 1933482) (lf 74773166784520) (lf 1933482) (lf 1933482)) (node (lf 14564384981) (lf 8560172037099036901396) (lf 14564384981) (lf 14564384981)) (lf 8658067577)) (node (node (lf 5033271307) (lf 638992) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651826838) (lf 1098976173398679602) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906676933) (lf 972880879511109680) (lf 15906676933) (lf 15906676933)) (lf 3457327)) (node (node (lf 1237015) (lf 116558702215196) (lf 1237015) (lf 1237015)) (node (lf 96718788228421268288241712) (lf 7453232278088559411208) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449731119) (lf 7969876246530466807864) (lf 7449731119) (lf 7449731119)) (lf 3195235)) (node (node (lf 1319067) (lf 100063612108854) (lf 1319067) (lf 1319067)) (node (lf 133605092909203) (lf 134148203610124) (lf 133605092909203) (lf 133605092909203)) (lf 66528306077785) (lf 107214866432024))) (node (node (node (lf 1597579) (lf 85763786211344) (lf 1597579) (lf 1597579)) (node (lf 35737416622097) (lf 115455096930316) (lf 35737416622097) (lf 35737416622097)) (node (lf 68725718556701) (lf 8707809040083765051412) (lf 68725718556701) (lf 68725718556701)) (lf 3285391)) (node (node (lf 1171471) (lf 10469212184) (lf 1171471) (lf 1171471)) (node (lf 12886417576) (lf 107764958068804) (lf 12886417576) (lf 12886417576)) (node (lf 16577781959) (lf 1062960569982206000) (lf 16577781959) (lf 16577781959)) (lf 3522875)) (node (node (lf 48932092846101) (lf 14228455508) (lf 48932092846101) (lf 48932092846101)) (node (lf 1630403) (lf 7231952413996934955016) (lf 1630403) (lf 1630403)) (node (lf 7852679219) (lf 9002956965054864048184) (lf 7852679219) (lf 7852679219)) (lf 3457393)) (node (node (lf 4362346513) (lf 116561118134336) (lf 4362346513) (lf 4362346513)) (node (lf 64327135158293) (lf 945863679390810124) (lf 64327135158293) (lf 64327135158293)) (lf 8255135803) (lf 878304192388087836))) (node (node (node (lf 13221666949) (lf 954848888546885648) (lf 13221666949) (lf 13221666949)) (node (lf 8929061901273685835922) (lf 945837291984273428) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876647) (lf 7453313359374526644262) (lf 876647) (lf 876647)) (lf 3293461)) (node (node (lf 5570207763) (lf 102262098051096) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 1062960575552520266) (lf 1548349) (lf 1548349)) (node (lf 7449976939) (lf 7231952437086679138354) (lf 7449976939) (lf 7449976939)) (lf 3211591)) (node (node (lf 10537361555) (lf 102266258800686) (lf 10537361555) (lf 10537361555)) (node (lf 12027736546106338197510) (lf 7969939270536971042824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389566579) (lf 8560235113882099269700) (lf 8389566579) (lf 8389566579)) (lf 3416479)) (node (node (lf 127005875314855) (lf 983118) (lf 127005875314855) (lf 127005875314855)) (node (lf 134704470319253) (lf 828743699055116308) (lf 134704470319253) (lf 134704470319253)) (lf 114852675792889672121417788) (lf 107214061568046))) (node (node (node (lf 7305658333200028598407) (lf 837769590141796368) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424633258023) (lf 101161445556272) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929278100447367282850) (lf 97862709297200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 1677893651) (lf 954855490448949276) (lf 1677893651) (lf 1677893651)) (node (lf 16980123837) (lf 1099008059235991647) (lf 16980123837) (lf 16980123837)) (node (lf 13429788193594314408036) (lf 8560199075189475590194) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277139)) (node (node (lf 85837127663781805736280076) (lf 954858786031042606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663173) (lf 1062930883167813644) (lf 1663173) (lf 1663173)) (node (lf 8121147495) (lf 9002983996548232970314) (lf 8121147495) (lf 8121147495)) (lf 89620666875920)) (node (node (lf 127555698237576) (lf 116556286296142) (lf 127555698237576) (lf 127555698237576)) (node (lf 135804250415315) (lf 8707664924895688933396) (lf 135804250415315) (lf 135804250415315)) (lf 1007727) (lf 12886237248)))) (node (node (node (node (lf 9518817189505810874372) (lf 16913031292) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 26941189316623) (lf 1098983321566609416) (lf 26941189316623) (lf 26941189316623)) (node (lf 67626072694811) (lf 891794096254402580) (lf 67626072694811) (lf 67626072694811)) (lf 8658034753)) (node (node (lf 11476787339) (lf 917520) (lf 11476787339) (lf 11476787339)) (node (lf 3825655833) (lf 972882535221231672) (lf 3825655833) (lf 3825655833)) (node (lf 7449944167) (lf 891820483057057840) (lf 7449944167) (lf 7449944167)) (lf 3375413)) (node (node (lf 5838675991) (lf 138548935098396) (lf 5838675991) (lf 5838675991)) (node (lf 106115557171361) (lf 891787497708060680) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129856946281) (lf 7969885253729721565240) (lf 62129856946281) (lf 62129856946281)) (lf 3342691)) (node (node (lf 1269911) (lf 116560715481146) (lf 1269911) (lf 1269911)) (node (lf 8929206032956583854226) (lf 1044932977064558604) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 70926621024313) (lf 1597464))) (node (node (node (lf 1089541) (lf 105557411430416) (lf 1089541) (lf 1089541)) (node (lf 1369129474381430800) (lf 127550328922124) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1567320846287716380) (lf 9002983966861419020308) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3350935)) (node (node (lf 5301985295) (lf 11275206680) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550665770) (lf 1062957271447494724) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1908841) (lf 1062964968028782640) (lf 1908841) (lf 1908841)) (lf 3440961)) (node (node (lf 84628054252200188107210772) (lf 1376376) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1459221260487139394) (lf 8707691939896383438856) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16577896691) (lf 9002983986652628320312) (lf 16577896691) (lf 16577896691)) (lf 3309941)) (node (node (lf 1581217) (lf 12885884992) (lf 1581217) (lf 1581217)) (node (lf 64327403610181) (lf 115454895603724) (lf 64327403610181) (lf 64327403610181)) (lf 16980598971) (lf 954870333855924252))) (node (node (node (lf 4764803079) (lf 100066832859152) (lf 4764803079) (lf 4764803079)) (node (lf 417813) (lf 1062954525352886292) (lf 417813) (lf 417813)) (node (lf 1925349) (lf 1098969576328888358) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 82814444134824463330082835) (lf 105561169854488) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094124061) (lf 115455097012306) (lf 4094124061) (lf 4094124061)) (node (lf 7181262891) (lf 828760194145517618) (lf 7181262891) (lf 7181262891)) (lf 3342663)) (node (node (lf 12550627475) (lf 7822284274044454305838) (lf 12550627475) (lf 12550627475)) (node (lf 117661100425350) (lf 1098953083654471688) (lf 117661100425350) (lf 117661100425350)) (node (lf 8389566549) (lf 9002983993249698086980) (lf 8389566549) (lf 8389566549)) (lf 3359103)) (node (node (lf 6715398561535624495238) (lf 14227996756) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 134704470204565) (lf 909808493555744788) (lf 134704470204565) (lf 134704470204565)) (lf 141304224719085) (lf 13087719478))) (node (node (node (lf 1188959098322862084) (lf 100063074762768) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 93696104730989123407855638) (lf 12818546736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258181) (lf 846777889042399280) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 1677893637) (lf 7822203199355556839452) (lf 1677893637) (lf 1677893637)) (node (lf 1564735) (lf 828737101985054728) (lf 1564735) (lf 1564735)) (node (lf 1639378441600868452) (lf 8707836078174203740210) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3539287)) (node (node (lf 87971467575444) (lf 1135002771931463726) (lf 87971467575444) (lf 87971467575444)) (node (lf 15839346884) (lf 909818389160312844) (lf 15839346884) (lf 15839346884)) (node (lf 7986798647) (lf 9002984000946279481426) (lf 7986798647) (lf 7986798647)) (lf 1597456)) (node (node (lf 1342130966160039946) (lf 981902374564741206) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1108004270019068102) (lf 7453313349478921994260) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 115457138689183988937637950) (lf 981890282822516800)))) (node (node (node (node (lf 1335429) (lf 963886881576763476) (lf 1335429) (lf 1335429)) (node (lf 91277957943849737030778894) (lf 6375735308) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 137453652033738) (lf 7969903248337021779988) (lf 137453652033738) (lf 137453652033738)) (lf 2105537)) (node (node (lf 13624500363) (lf 116556286296080) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136281) (lf 882808887433527356) (lf 66524279136281) (lf 66524279136281)) (node (lf 7986798631) (lf 107758314094640) (lf 7986798631) (lf 7986798631)) (lf 3408183)) (node (node (lf 14429642899) (lf 864791195288076342) (lf 14429642899) (lf 14429642899)) (node (lf 9445602264933595545760) (lf 6789203534629336137736) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129722695729) (lf 7748542339243313807416) (lf 62129722695729) (lf 62129722695729)) (lf 3178861)) (node (node (lf 1564823) (lf 138550948364346) (lf 1564823) (lf 1564823)) (node (lf 48933972369477) (lf 909828284765110284) (lf 48933972369477) (lf 48933972369477)) (lf 113643491687329514818043960) (lf 119859854393368))) (node (node (node (lf 1409392645) (lf 8053260304) (lf 1409392645) (lf 1409392645)) (node (lf 11289920815357227327506) (lf 134148203995148) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 2105561) (lf 8707908119275567382548) (lf 2105561) (lf 2105561)) (lf 3293449)) (node (node (lf 9346855575561) (lf 11677319192) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916399648923) (lf 909835982755938374) (lf 103916399648923) (lf 103916399648923)) (node (lf 1621357445551800420) (lf 1062968266563715120) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3547567)) (node (node (lf 1269787) (lf 11275272304) (lf 1269787) (lf 1269787)) (node (lf 11953940565910645915652) (lf 7969876220142187741192) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577880275) (lf 8707908139066776682552) (lf 16577880275) (lf 16577880275)) (lf 3424633)) (node (node (lf 19596607492) (lf 963875880890449984) (lf 19596607492) (lf 19596607492)) (node (lf 51132995510293) (lf 1062977062656868364) (lf 51132995510293) (lf 51132995510293)) (lf 16846250171) (lf 1376419))) (node (node (node (lf 10134560903) (lf 11275272208) (lf 10134560903) (lf 10134560903)) (node (lf 466965) (lf 909818390569893926) (lf 466965) (lf 466965)) (node (lf 1925351) (lf 7453313361573549899818) (lf 1925351) (lf 1925351)) (lf 3440925)) (node (node (lf 14161191059) (lf 983064) (lf 14161191059) (lf 14161191059)) (node (lf 8389140541) (lf 1098997069152944216) (lf 8389140541) (lf 8389140541)) (node (lf 16040943819) (lf 8560136024794692288562) (lf 16040943819) (lf 16040943819)) (lf 3293515)) (node (node (lf 1286173) (lf 11677581358) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 828743699054886924) (lf 1663051) (lf 1663051)) (node (lf 1135041812513980628) (lf 8707908145663846449220) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 3473791)) (node (node (lf 101716168335497) (lf 14362214486) (lf 101716168335497) (lf 101716168335497)) (node (lf 1098995421161226388) (lf 1044916484390125588) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153060609606975676) (lf 1135014320695902262))) (node (node (node (lf 9195012228) (lf 954865381221548048) (lf 9195012228) (lf 9195012228)) (node (lf 135802102669491) (lf 860288695843356722) (lf 135802102669491) (lf 135802102669491)) (node (lf 893029) (lf 945857082320945200) (lf 893029) (lf 893029)) (lf 3309863)) (node (node (lf 117108525670547) (lf 100066027552796) (lf 117108525670547) (lf 117108525670547)) (node (lf 516143) (lf 6567707497755597504520) (lf 516143) (lf 516143)) (node (lf 16980484325) (lf 9003056040948131495986) (lf 16980484325) (lf 16980484325)) (lf 3490139)) (node (node (lf 270363) (lf 116560447045686) (lf 270363) (lf 270363)) (node (lf 1728595) (lf 107756703318028) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 1098997064119582808) (lf 16577880247) (lf 16577880247)) (lf 119857706909712)) (node (node (lf 15772016811) (lf 860268901815189512) (lf 15772016811) (lf 15772016811)) (node (lf 1108003719927611542) (lf 8707691946493453205524) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2105535) (lf 1597518)))) (node (node (node (node (lf 1335431) (lf 117660831383638) (lf 1335431) (lf 1335431)) (node (lf 855780147877691534) (lf 107764957872140) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1126020317460381850) (lf 9002920916466635718676) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3219847)) (node (node (lf 1206973497100812292) (lf 138546787516432) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 66524816023577) (lf 909834889686761540) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638257863) (lf 1044943972181000240) (lf 15638257863) (lf 15638257863)) (lf 3359035)) (node (node (lf 13745439023113) (lf 954868685393788992) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 7969795155348894924808) (lf 581699) (lf 581699)) (node (lf 13577380161132323209264) (lf 9002920936257845018680) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3342701)) (node (node (lf 2214830097) (lf 963872582355566650) (lf 2214830097) (lf 2214830097)) (node (lf 64327672045651) (lf 1044936275599491084) (lf 64327672045651) (lf 64327672045651)) (lf 8389615731) (lf 13087211544))) (node (node (node (lf 4630683653) (lf 819740897712504848) (lf 4630683653) (lf 4630683653)) (node (lf 837769598262853778) (lf 882786897200971796) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 17181638816) (lf 882796790993518630) (lf 17181638816) (lf 17181638816)) (lf 3293453)) (node (node (lf 26940249612301) (lf 12214255640) (lf 26940249612301) (lf 26940249612301)) (node (lf 7010609527555859234970) (lf 972888576562495562) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 128108541542568) (lf 1062977062656868400) (lf 128108541542568) (lf 128108541542568)) (lf 3260741)) (node (node (lf 3959644179) (lf 7896026214343152943150) (lf 3959644179) (lf 3959644179)) (node (lf 1026937276495052932) (lf 891787499184635912) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16309182643) (lf 9002902928456405270596) (lf 16309182643) (lf 16309182643)) (lf 3187075)) (node (node (lf 100617059377319) (lf 14227767374) (lf 100617059377319) (lf 100617059377319)) (node (lf 134704738771155) (lf 747678908178284564) (lf 134704738771155) (lf 134704738771155)) (lf 68727329366109) (lf 11678277678))) (node (node (node (lf 13355835527) (lf 954858784151683088) (lf 13355835527) (lf 13355835527)) (node (lf 958485) (lf 93464864456746) (lf 958485) (lf 958485)) (node (lf 1990891) (lf 882803388063301680) (lf 1990891) (lf 1990891)) (lf 3440927)) (node (node (lf 14161240211) (lf 117655797940248) (lf 14161240211) (lf 14161240211)) (node (lf 106115557187741) (lf 129749620613212) (lf 106115557187741) (lf 106115557187741)) (node (lf 9224444023324234301610) (lf 8560172053591711318066) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490127)) (node (node (lf 51131384569877) (lf 11677859886) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175328513094792527882) (lf 945837291111350284) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135041812513980628) (lf 9002956972751445442630) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1335363)) (node (node (lf 101166412513416) (lf 138553095848026) (lf 101166412513416) (lf 101166412513416)) (node (lf 65426781003799) (lf 7231925398996240449556) (lf 65426781003799) (lf 65426781003799)) (lf 1056891) (lf 13087752250))) (node (node (node (lf 1138699) (lf 954868679756480528) (lf 1138699) (lf 1138699)) (node (lf 135801968418983) (lf 1044940128856637490) (lf 135801968418983) (lf 135801968418983)) (node (lf 15906709733) (lf 1062950674377408560) (lf 15906709733) (lf 15906709733)) (lf 3309867)) (node (node (lf 116558702747794) (lf 9297996768450533867548) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564847) (lf 666607517815701512) (lf 1564847) (lf 1564847)) (node (lf 1957999) (lf 7969840217733447778360) (lf 1957999) (lf 1957999)) (lf 3293533)) (node (node (lf 778267) (lf 138550679928886) (lf 778267) (lf 778267)) (node (lf 102158438002440724053245970) (lf 118753161773068) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1112522164304265398) (lf 9003074085033454960744) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 107214061027352)) (node (node (lf 8633913991695749628042) (lf 882780300131205128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526426882073) (lf 9002857866071852417044) (lf 66526426882073) (lf 66526426882073)) (lf 2023663) (lf 14631067738))))) (node (node (node (node (node (lf 155653) (lf 1597560) (lf 155653) (lf 155653)) (node (lf 1933500) (lf 1044940126038065160) (lf 1933500) (lf 1933500)) (node (lf 14564376788) (lf 8707745989688981749780) (lf 14564376788) (lf 14564376788)) (lf 8658067569)) (node (node (lf 2885902347) (lf 14227767312) (lf 2885902347) (lf 2885902347)) (node (lf 9076653868811560468630) (lf 882810542673657912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443547845) (lf 1044938474622779440) (lf 16443547845) (lf 16443547845)) (lf 3522863)) (node (node (lf 1677910035) (lf 117658213859356) (lf 1677910035) (lf 1677910035)) (node (lf 96718788228421268288241696) (lf 801715503818473480) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943791) (lf 882806688208945208) (lf 16040943791) (lf 16040943791)) (lf 3228003)) (node (node (lf 1319063) (lf 1135007169977909302) (lf 1319063) (lf 1319063)) (node (lf 133605361344659) (lf 828760191729549324) (lf 133605361344659) (lf 133605361344659)) (lf 66528306077753) (lf 105564055535640))) (node (node (node (lf 1335443) (lf 11274485776) (lf 1335443) (lf 1335443)) (node (lf 62126769446959) (lf 118753631862796) (lf 62126769446959) (lf 62126769446959)) (node (lf 1567320846287716436) (lf 9002956945263654748180) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3293443)) (node (node (lf 3154255887) (lf 85769423388696) (lf 3154255887) (lf 3154255887)) (node (lf 1531963) (lf 107758515617860) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 1098989367538040880) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 48932092911641) (lf 14362673238) (lf 48932092911641) (lf 48932092911641)) (node (lf 1663171) (lf 7453313342881852227592) (lf 1663171) (lf 1663171)) (node (lf 7986896979) (lf 972878680756518968) (lf 7986896979) (lf 7986896979)) (lf 3482023)) (node (node (lf 10625612834976674545680) (lf 117660629778496) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 51133264076869) (lf 1098986069003108364) (lf 51133264076869) (lf 51133264076869)) (lf 16980599027) (lf 864780749122306076))) (node (node (node (lf 107762072748165) (lf 85769423388688) (lf 107762072748165) (lf 107762072748165)) (node (lf 466995) (lf 972858889748545556) (lf 466995) (lf 466995)) (node (lf 942187) (lf 828753597075750950) (lf 942187) (lf 942187)) (lf 3375385)) (node (node (lf 3422773267) (lf 102262634922008) (lf 3422773267) (lf 3422773267)) (node (lf 4362575931) (lf 1062960569982378058) (lf 4362575931) (lf 4362575931)) (node (lf 8255283307) (lf 7305739413381651562546) (lf 8255283307) (lf 8255283307)) (lf 3227975)) (node (node (lf 10537361547) (lf 837765196256067630) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504384708614) (lf 945830694713180168) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727597867093) (lf 9002956971651933814852) (lf 68727597867093) (lf 68727597867093)) (lf 3441021)) (node (node (lf 100617059360903) (lf 16912449614) (lf 100617059360903) (lf 100617059360903)) (node (lf 134704738771141) (lf 846758097833033748) (lf 134704738771141) (lf 134704738771141)) (lf 114852675792886373586534460) (lf 95665565229102))) (node (node (node (lf 1122313) (lf 12214255632) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 107758515421232) (lf 65424633159703) (lf 65424633159703)) (node (lf 1876069) (lf 1044932977064558640) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 1946329107) (lf 6715398554930970476572) (lf 1946329107) (lf 1946329107)) (node (lf 139101174472861) (lf 666607512983797768) (lf 139101174472861) (lf 139101174472861)) (node (lf 1639371844329750628) (lf 9002920932959310135346) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3293523)) (node (node (lf 103914386186389) (lf 963865985285799982) (lf 103914386186389) (lf 103914386186389)) (node (lf 1941707) (lf 1098959680723648524) (lf 1941707) (lf 1941707)) (node (lf 8121147479) (lf 1098989367538188362) (lf 8121147479) (lf 8121147479)) (lf 100066497314832)) (node (node (lf 1400875) (lf 1135023662652096590) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 9002812830075578630164) (lf 119311441748119) (lf 119311441748119)) (lf 1007711) (lf 12885450816)))) (node (node (node (node (lf 1106053) (lf 116561319460942) (lf 1106053) (lf 1106053)) (node (lf 61026184060967) (lf 81370235961356) (lf 61026184060967) (lf 61026184060967)) (node (lf 104576584825608357357961242) (lf 8707754996888236507156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8657969217)) (node (node (lf 13624270987) (lf 983056) (lf 13624270987) (lf 13624270987)) (node (lf 8120639543) (lf 1044940129259290680) (lf 8120639543) (lf 8120639543)) (node (lf 7047274567) (lf 909834881834975280) (lf 7047274567) (lf 7047274567)) (lf 3391797)) (node (node (lf 3691175943) (lf 954848890426392604) (lf 3691175943) (lf 3691175943)) (node (lf 141300197728441) (lf 972852292208689160) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129856946225) (lf 891813887463702584) (lf 62129856946225) (lf 62129856946225)) (lf 3178857)) (node (node (lf 1269903) (lf 117660227125306) (lf 1269903) (lf 1269903)) (node (lf 8929206034056095482002) (lf 1098976173398310924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66527500640313) (lf 116561319460888))) (node (node (node (lf 872488965) (lf 196624) (lf 872488965) (lf 872488965)) (node (lf 1369155862660497424) (lf 129755190755340) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 778331) (lf 1044916484390486036) (lf 778331) (lf 778331)) (lf 3178761)) (node (node (lf 11745222795) (lf 11275272216) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550665754) (lf 1098986074036666436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642343) (lf 1098993765584617520) (lf 66528037642343) (lf 66528037642343)) (lf 3473729)) (node (node (lf 84628054252196339615170568) (lf 16912810108) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1459212463387459588) (lf 9002839845076273135624) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846332147) (lf 1044936275599786040) (lf 16846332147) (lf 16846332147)) (lf 3252619)) (node (node (lf 1368227) (lf 138551351017536) (lf 1368227) (lf 1368227)) (node (lf 48933972254741) (lf 1098993765584617484) (lf 48933972254741) (lf 48933972254741)) (lf 16846315739) (lf 963877533110681628))) (node (node (node (lf 2617434119) (lf 1376272) (lf 2617434119) (lf 2617434119)) (node (lf 958515) (lf 1062930883168428052) (lf 958515) (lf 958515)) (node (lf 1990885) (lf 9003074048749571244070) (lf 1990885) (lf 1990885)) (lf 3244315)) (node (node (lf 10134659219) (lf 14227767320) (lf 10134659219) (lf 10134659219)) (node (lf 8389107771) (lf 1062964968028889170) (lf 8389107771) (lf 8389107771)) (node (lf 16040960235) (lf 8707691962986127622194) (lf 16040960235) (lf 16040960235)) (lf 3162443)) (node (node (lf 14698111123) (lf 7896071250339426730030) (lf 14698111123) (lf 14698111123)) (node (lf 126457193447558) (lf 9003074032256896827400) (lf 126457193447558) (lf 126457193447558)) (node (lf 112434676557187077582389332) (lf 1044942872669552708) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3383707)) (node (node (lf 8486322024707362447522) (lf 14228062292) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1098997070630109380) (lf 945837291111579668) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 141304224719037) (lf 954870335600754742))) (node (node (node (lf 1188963496369373188) (lf 100063611633680) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 93696104730989123407757334) (lf 6376095792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 860261) (lf 882806686598234160) (lf 860261) (lf 860261)) (lf 3326245)) (node (node (lf 5704458261) (lf 7895990175650529263644) (lf 5704458261) (lf 5704458261)) (node (lf 532543) (lf 882780298318807048) (lf 532543) (lf 532543)) (node (lf 16980484331) (lf 9002983983354093436978) (lf 16980484331) (lf 16980484331)) (lf 3277145)) (node (node (lf 103364831715482) (lf 102266795671606) (lf 103364831715482) (lf 103364831715482)) (node (lf 12322848423038629232654) (lf 97859890708492) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986667575) (lf 1044950569250947154) (lf 7986667575) (lf 7986667575)) (lf 10939383824)) (node (node (lf 1342130966965346314) (lf 138546787582064) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 972895731106496662) (lf 7969822183543728963604) (lf 972895731106496662) (lf 972895731106496662)) (lf 2105595) (lf 105564055928896)))) (node (node (node (node (lf 1597573) (lf 116561319755860) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 105015306240012) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410617757850) (lf 909808494763917332) (lf 120410617757850) (lf 120410617757850)) (lf 3162371)) (node (node (lf 909820593553129611) (lf 117655261069328) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 4362543129) (lf 103360469106748) (lf 4362543129) (lf 4362543129)) (node (lf 6912794663) (lf 1044942872669356080) (lf 6912794663) (lf 6912794663)) (lf 3424567)) (node (node (lf 12282159239) (lf 100066833399862) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231151776) (lf 7231925392399170682888) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 70926084186161) (lf 7969903268128231079992) (lf 70926084186161) (lf 70926084186161)) (lf 3244397)) (node (node (lf 855771900466610318) (lf 102262635085882) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 64327403610195) (lf 945857082320945164) (lf 64327403610195) (lf 64327403610195)) (lf 113643749955258445145505848) (lf 13087146008))) (node (node (node (lf 106501) (lf 138546786795536) (lf 106501) (lf 106501)) (node (lf 102816619585683) (lf 860285395295158292) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777825) (lf 9003056024455457079316) (lf 1777825) (lf 1777825)) (lf 3326217)) (node (node (lf 26939175854093) (lf 95665565057048) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001394393267) (lf 108858027245638) (lf 138001394393267) (lf 138001394393267)) (node (lf 1621361843598311524) (lf 1098997064119550000) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3178821)) (node (node (lf 1946378259) (lf 138549740404848) (lf 1946378259) (lf 1946378259)) (node (lf 15369674949) (lf 9002893888271801679880) (lf 15369674949) (lf 15369674949)) (node (lf 16577880243) (lf 9003074058645175894072) (lf 16577880243) (lf 16577880243)) (lf 3449251)) (node (node (lf 1368103) (lf 105561170247744) (lf 1368103) (lf 1368103)) (node (lf 64327672045589) (lf 1099008059235991564) (lf 64327672045589) (lf 64327672045589)) (lf 16846119099) (lf 1376323))) (node (node (node (lf 11208302727) (lf 138549740404752) (lf 11208302727) (lf 11208302727)) (node (lf 958521) (lf 882810541734133802) (lf 958521) (lf 958521)) (node (lf 1990887) (lf 7969822195638356869162) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 12013723795) (lf 16912449560) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311901) (lf 127556167467100) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943787) (lf 9002857882564526833714) (lf 16040943787) (lf 16040943787)) (lf 3342667)) (node (node (lf 51129505521677) (lf 116559910174766) (lf 51129505521677) (lf 51129505521677)) (node (lf 50033081278475) (lf 882786895388639244) (lf 50033081278475) (lf 50033081278475)) (node (lf 138554908754148) (lf 9003056050843736145988) (lf 138554908754148) (lf 138554908754148)) (lf 3506559)) (node (node (lf 128105521160359) (lf 14362280022) (lf 128105521160359) (lf 128105521160359)) (node (lf 1098997070629994644) (lf 1062930883168043028) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1153060609606910140) (lf 864793393975787578))) (node (node (node (lf 92368171745412) (lf 102262634922000) (lf 92368171745412) (lf 92368171745412)) (node (lf 101717107859607) (lf 882810542271004722) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852564549) (lf 972878680487821360) (lf 7852564549) (lf 7852564549)) (lf 3326247)) (node (node (lf 117108525670533) (lf 819740901605031964) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581247) (lf 7231790284410349322248) (lf 1581247) (lf 1581247)) (node (lf 16980484325) (lf 9003074055346641010738) (lf 16980484325) (lf 16980484325)) (lf 3178845)) (node (node (lf 270359) (lf 117659958689846) (lf 270359) (lf 270359)) (node (lf 63228026183699) (lf 108856349163532) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781975) (lf 8707908156658962727000) (lf 16577781975) (lf 16577781975)) (lf 10939662352)) (node (node (lf 12550758539) (lf 666607518017028104) (lf 12550758539) (lf 12550758539)) (node (lf 1777753) (lf 9002839851673342902292) (lf 1777753) (lf 1777753)) (lf 2056439) (lf 14227767363)))) (node (node (node (node (lf 1597575) (lf 13087211632) (lf 1597575) (lf 1597575)) (node (lf 1071961176664260774) (lf 107758515421196) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718605909) (lf 7969939277134040809492) (lf 68725718605909) (lf 68725718605909)) (lf 3227907)) (node (node (lf 1206980094371930122) (lf 138546787581968) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 106115288719529) (lf 909834883244310596) (lf 106115288719529) (lf 106115288719529)) (node (lf 15638257831) (lf 1062958370958917680) (lf 15638257831) (lf 15638257831)) (lf 3391803)) (node (node (lf 48929945346057) (lf 105564391538752) (lf 48929945346057) (lf 48929945346057)) (node (lf 614467) (lf 8560090965708674318344) (lf 614467) (lf 614467)) (node (lf 13577380161132188991536) (lf 7969939296925250109496) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3285391)) (node (node (lf 4362346525) (lf 981886981401952314) (lf 4362346525) (lf 4362346525)) (node (lf 51132995624981) (lf 1062950674377408524) (lf 51132995624981) (lf 51132995624981)) (lf 8389615723) (lf 138549404860440))) (node (node (node (lf 565253) (lf 837755296490422288) (lf 565253) (lf 565253)) (node (lf 1089973376620322978) (lf 891794096455729172) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 843877) (lf 909818389160394790) (lf 843877) (lf 843877)) (lf 3326221)) (node (node (lf 10035244966473436872716) (lf 100063074762776) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 9224227824150620029098) (lf 111057050501194) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638249640) (lf 1099005860212703280) (lf 15638249640) (lf 15638249640)) (lf 3293509)) (node (node (lf 6107127827) (lf 8043600166933097791534) (lf 6107127827) (lf 6107127827)) (node (lf 1630279) (lf 8707754990291166740488) (lf 1630279) (lf 1630279)) (node (lf 2007157) (lf 7969903274725300846660) (lf 2007157) (lf 2007157)) (lf 3219847)) (node (node (lf 96218610196615) (lf 14362001486) (lf 96218610196615) (lf 96218610196615)) (node (lf 119311307530389) (lf 8707610881700160389140) (lf 119311307530389) (lf 119311307530389)) (lf 68726792364093) (lf 13087653934))) (node (node (node (lf 11208417415) (lf 963865983540641808) (lf 11208417415) (lf 11208417415)) (node (lf 11363716799950966112276) (lf 1044940128319766570) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1925315) (lf 909824986230177840) (lf 1925315) (lf 1925315)) (lf 3490079)) (node (node (lf 14161436819) (lf 8053981208) (lf 14161436819) (lf 14161436819)) (node (lf 12685107357) (lf 134148203995228) (lf 12685107357) (lf 12685107357)) (node (lf 1941613) (lf 8707746006181656166450) (lf 1941613) (lf 1941613)) (lf 3539279)) (node (node (lf 51131384569869) (lf 11677925422) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328519691862294538) (lf 972858889278226444) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 138554908639444) (lf 1098987168514932806) (lf 138554908639444) (lf 138554908639444)) (lf 10939383875)) (node (node (lf 127555698237606) (lf 983152) (lf 127555698237606) (lf 127555698237606)) (node (lf 103367511432038939215151126) (lf 7305712375291212873748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1056887) (lf 107214866874426))) (node (node (node (lf 1006739467) (lf 963875879145439248) (lf 1006739467) (lf 1006739467)) (node (lf 7010591510958326464662) (lf 1062954527366152242) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443580645) (lf 1098979471933243440) (lf 16443580645) (lf 16443580645)) (lf 3326251)) (node (node (lf 116558232961156) (lf 105563585773596) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581121) (lf 8559955857719852957704) (lf 1581121) (lf 1581121)) (node (lf 7584211023) (lf 846777891189915704) (lf 7584211023) (lf 7584211023)) (lf 3318163)) (node (node (lf 188431) (lf 954863184077553718) (lf 188431) (lf 188431)) (node (lf 102158438020455122562727954) (lf 6174408716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 66528440393833) (lf 100066497314840)) (node (node (lf 15906349227) (lf 909801897895477256) (lf 15906349227) (lf 15906349227)) (node (lf 66526426865689) (lf 7748515297854340235284) (lf 66526426865689) (lf 66526426865689)) (lf 2023615) (lf 14631329882))))) (node (node (node (node (node (lf 90119) (lf 16912769148) (lf 90119) (lf 90119)) (node (lf 1433647) (lf 1062954524547579912) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 9002893894868871446548) (lf 1794139) (lf 1794139)) (lf 8658067521)) (node (node (lf 5033385995) (lf 14362001424) (lf 5033385995) (lf 5033385995)) (node (lf 1515577) (lf 891817741928415288) (lf 1515577) (lf 1515577)) (node (lf 1099008067021611204) (lf 1062952873400696880) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3244337)) (node (node (lf 1677910023) (lf 10469900316) (lf 1677910023) (lf 1677910023)) (node (lf 96718788228421268288176160) (lf 828737101985349640) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911023) (lf 9002893914660080746552) (lf 16040911023) (lf 16040911023)) (lf 3260771)) (node (node (lf 1319055) (lf 105565599039546) (lf 1319055) (lf 1319055)) (node (lf 8929206034056162730178) (lf 882803388063301644) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 66528305946681) (lf 107215269134360))) (node (node (node (lf 1597587) (lf 100059182202896) (lf 1597587) (lf 1597587)) (node (lf 62125695688721) (lf 6376095756) (lf 62125695688721) (lf 62125695688721)) (node (lf 1567303803656110108) (lf 972858889547218964) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3318163)) (node (node (lf 5301739535) (lf 105564391079960) (lf 5301739535) (lf 5301739535)) (node (lf 67623924883483) (lf 1044942878508122180) (lf 67623924883483) (lf 67623924883483)) (node (lf 15503777959) (lf 972892974139195440) (lf 15503777959) (lf 15503777959)) (lf 3375425)) (node (node (lf 48932092846089) (lf 14631108698) (lf 48932092846089) (lf 48932092846089)) (node (lf 1728707) (lf 7969822176946659196936) (lf 1728707) (lf 1728707)) (node (lf 7986896947) (lf 8560262128882793775160) (lf 7986896947) (lf 7986896947)) (lf 3539313)) (node (node (lf 12953329821) (lf 119859653066816) (lf 12953329821) (lf 12953329821)) (node (lf 64327672078421) (lf 1098987168514752524) (lf 64327672078421) (lf 64327672078421)) (lf 16980599019) (lf 10940022812))) (node (node (node (lf 1105927) (lf 85769960259600) (lf 1105927) (lf 1105927)) (node (lf 3825623061) (lf 81370236551188) (lf 3825623061) (lf 3825623061)) (node (lf 13060808272824844976194) (lf 909818390368567334) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3408153)) (node (node (lf 5570256915) (lf 12885426200) (lf 5570256915) (lf 5570256915)) (node (lf 35738222026781) (lf 1098989367538040895) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742795) (lf 7453313365971596410930) (lf 7315742795) (lf 7315742795)) (lf 3260743)) (node (node (lf 12550643867) (lf 9297996778346138517550) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768159698950) (lf 9002956938666584981512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389599349) (lf 972885277826285636) (lf 8389599349) (lf 8389599349)) (lf 3506557)) (node (node (lf 127005875364007) (lf 117661971955796) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311307415701) (lf 882786895388868628) (lf 119311307415701) (lf 119311307415701)) (lf 139105067245805) (lf 107214061633582))) (node (node (node (lf 13745036271623) (lf 954863182198259728) (lf 13745036271623) (lf 13745036271623)) (node (lf 93694038668630720082395158) (lf 108864469516336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7315726437) (lf 1062947375842476080) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 1946361877) (lf 6862972507520915324956) (lf 1946361877) (lf 1946361877)) (node (lf 16980091037) (lf 74770012012552) (lf 16980091037) (lf 16980091037)) (node (lf 1639378441600868458) (lf 9002956961756329164850) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3424599)) (node (node (lf 103914654638229) (lf 95665565597742) (lf 103914654638229) (lf 103914654638229)) (node (lf 15906463941) (lf 91262686642188) (lf 15906463941) (lf 15906463941)) (node (lf 8121147447) (lf 9003074068540780544074) (lf 8121147447) (lf 8121147447)) (lf 102265520603152)) (node (node (lf 32438747488267) (lf 981902372551442510) (lf 32438747488267) (lf 32438747488267)) (node (lf 119311441649815) (lf 6936804515414115024916) (lf 119311441649815) (lf 119311441649815)) (lf 974959) (lf 13087801408)))) (node (node (node (node (lf 1138821) (lf 13087146062) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169870) (lf 91265840758796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 104576584825608357357895706) (lf 9002902902068126203924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105597)) (node (node (lf 11476885643) (lf 16912449552) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558553) (lf 1062950674377728056) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047274535) (lf 945863679390810160) (lf 7047274535) (lf 7047274535)) (lf 3424565)) (node (node (lf 5838921751) (lf 1134992876326748188) (lf 5838921751) (lf 5838921751)) (node (lf 869299194305118368) (lf 1062924286098276360) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 62129856913457) (lf 8707755016679445807160) (lf 62129856913457) (lf 62129856913457)) (lf 3211625)) (node (node (lf 1564827) (lf 12483166266) (lf 1564827) (lf 1564827)) (node (lf 1744981) (lf 846777889042399244) (lf 1744981) (lf 1744981)) (lf 113643749955258445950943288) (lf 117658683621400))) (node (node (node (lf 73733) (lf 116553869885456) (lf 73733) (lf 73733)) (node (lf 1466419) (lf 129749620613132) (lf 1466419) (lf 1466419)) (node (lf 778327) (lf 1062930883168403476) (lf 778327) (lf 778327)) (lf 3211529)) (node (node (lf 11745222791) (lf 819750793317302296) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550600218) (lf 1098986069003329604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66528037642341) (lf 118753430536240) (lf 66528037642341) (lf 66528037642341)) (lf 3506497)) (node (node (lf 84628054252200188107210760) (lf 116559507750996) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1459221259480481796) (lf 7231970428395444469768) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443662547) (lf 1062950674377703480) (lf 16443662547) (lf 16443662547)) (lf 3309943)) (node (node (lf 1400995) (lf 954868681635692608) (lf 1400995) (lf 1400995)) (node (lf 64327403610133) (lf 1098997064119549964) (lf 64327403610133) (lf 64327403610133)) (lf 16846315707) (lf 107212853674012))) (node (node (node (lf 4765048839) (lf 116559507521552) (lf 4765048839) (lf 4765048839)) (node (lf 7852154901) (lf 860288695038050342) (lf 7852154901) (lf 7852154901)) (node (lf 1876163) (lf 882798990016774186) (lf 1876163) (lf 1876163)) (lf 3375389)) (node (node (lf 10403094675) (lf 14362001432) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860061) (lf 118753631895640) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846266603) (lf 9002839868166017318962) (lf 16846266603) (lf 16846266603)) (lf 3244363)) (node (node (lf 12550627467) (lf 864786794020339758) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575395639430) (lf 81367081844748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104664576213) (lf 1062957271447470148) (lf 139104664576213) (lf 139104664576213)) (lf 3408255)) (node (node (lf 8486322021408760414342) (lf 138552693194836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 972894631594852500) (lf 972858889278455828) (lf 972894631594852500) (lf 972894631594852500)) (lf 139104664527037) (lf 981891933365026870))) (node (node (node (lf 1188963496839159814) (lf 1135007169977434128) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 101717107957927) (lf 129755190755376) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852630117) (lf 891813885987192880) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 5704491029) (lf 783712105122873372) (lf 5704491029) (lf 5704491029)) (node (lf 516155) (lf 1098953083653816328) (lf 516155) (lf 516155)) (node (lf 16980484331) (lf 1098976173398655026) (lf 16980484331) (lf 16980484331)) (lf 3359067)) (node (node (lf 103364630364308) (lf 105565330604086) (lf 103364630364308) (lf 103364630364308)) (node (lf 12322920488879339945998) (lf 101158828245004) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 113038991888536552793096246) (lf 1098993765584699474) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 116561319460880)) (node (node (lf 12550791339) (lf 107764958093380) (lf 12550791339) (lf 12550791339)) (node (lf 1108004270019068054) (lf 828743701471100948) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2105591) (lf 107215269593152)))) (node (node (node (node (lf 1138823) (lf 1135023667417153620) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 97862910623756) (lf 131403384971431) (lf 131403384971431)) (node (lf 137453652033690) (lf 8560199058696801173524) (lf 137453652033690) (lf 137453652033690)) (lf 3187075)) (node (node (lf 15944059559947) (lf 117655797940240) (lf 15944059559947) (lf 15944059559947)) (node (lf 8120705081) (lf 891820491177246788) (lf 8120705081) (lf 8120705081)) (node (lf 16040927463) (lf 1062957271447273520) (lf 16040927463) (lf 16040927463)) (lf 3506487)) (node (node (lf 14429642887) (lf 12483625018) (lf 14429642887) (lf 14429642887)) (node (lf 1153027620231119008) (lf 7305712368694143107080) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13577312605488510992432) (lf 909828285973217336) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3260781)) (node (node (lf 1318945) (lf 954865383100809274) (lf 1318945) (lf 1318945)) (node (lf 48933972369429) (lf 972878680487821324) (lf 48933972369429) (lf 48933972369429)) (lf 113643749955257345633878072) (lf 10939727896))) (node (node (node (lf 4630618117) (lf 92369445945360) (lf 4630618117) (lf 4630618117)) (node (lf 133603213631667) (lf 860288693830090772) (lf 133603213631667) (lf 133603213631667)) (node (lf 17248755873) (lf 9003074038853966594068) (lf 17248755873) (lf 17248755873)) (lf 3178765)) (node (node (lf 26939175854089) (lf 1135002771930857496) (lf 26939175854089) (lf 26939175854089)) (node (lf 103916399583387) (lf 1062958370959122502) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638249700) (lf 129749620588592) (lf 15638249700) (lf 15638249700)) (lf 3195205)) (node (node (lf 3959660571) (lf 6863008546213539004462) (lf 3959660571) (lf 3959660571)) (node (lf 14295801989) (lf 7453376393276635529224) (lf 14295801989) (lf 14295801989)) (node (lf 16846315731) (lf 9002893916859104002108) (lf 16846315731) (lf 16846315731)) (lf 3506553)) (node (node (lf 1324114368627269638) (lf 1135012667536048192) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 64327135043605) (lf 747678905225494548) (lf 64327135043605) (lf 64327135043605)) (lf 9298289549712696230074) (lf 1597608))) (node (node (node (lf 13355786375) (lf 819750793317302288) (lf 13355786375) (lf 13355786375)) (node (lf 499733) (lf 882798991828877354) (lf 499733) (lf 499733)) (node (lf 1892547) (lf 828760191729549360) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 14161207443) (lf 8053702680) (lf 14161207443) (lf 14161207443)) (node (lf 8389107741) (lf 127550328922204) (lf 8389107741) (lf 8389107741)) (node (lf 16846250187) (lf 7305793456577180106802) (lf 16846250187) (lf 16846250187)) (lf 3408207)) (node (node (lf 33537050976269) (lf 117659421818926) (lf 33537050976269) (lf 33537050976269)) (node (lf 12175328519692063694914) (lf 891794094777597964) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 138554908754132) (lf 9003074065242245660740) (lf 138554908754132) (lf 138554908754132)) (lf 3539327)) (node (node (lf 128104447402121) (lf 138552827412566) (lf 128104447402121) (lf 128104447402121)) (node (lf 1761367) (lf 1098959680723877908) (lf 1761367) (lf 1761367)) (lf 1139548161054703804) (lf 12483584058))) (node (node (node (lf 11275411590) (lf 1135009369000722448) (lf 11275411590) (lf 11275411590)) (node (lf 135802102669479) (lf 909832140035276850) (lf 135802102669479) (lf 135802102669479)) (node (lf 958565) (lf 101161244229680) (lf 958565) (lf 958565)) (lf 3162411)) (node (node (lf 85771907383428) (lf 102265050841116) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564859) (lf 7748299118475156291592) (lf 1564859) (lf 1564859)) (node (lf 1941733) (lf 7231970454783723536440) (lf 1941733) (lf 1941733)) (lf 3244381)) (node (node (lf 221207) (lf 12214730806) (lf 221207) (lf 221207)) (node (lf 102158438020456222141603906) (lf 111055640854540) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 9003074076237361938520) (lf 16577781943) (lf 16577781943)) (lf 10939727888)) (node (node (lf 15772115115) (lf 860288693024784392) (lf 15772115115) (lf 15772115115)) (node (lf 66526426882133) (lf 7231970434992514236436) (lf 66526426882133) (lf 66526426882133)) (lf 2056431) (lf 14228676692)))) (node (node (node (node (lf 1204363) (lf 138551552344176) (lf 1204363) (lf 1204363)) (node (lf 1071961176664260750) (lf 108858027065356) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398294557) (lf 945837291782946836) (lf 51133398294557) (lf 51133398294557)) (lf 3252619)) (node (node (lf 1206980094170578948) (lf 783712100156669976) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12886417590) (lf 945863680263340100) (lf 12886417590) (lf 12886417590)) (node (lf 16040911047) (lf 1098987168514752560) (lf 16040911047) (lf 16040911047)) (lf 3440955)) (node (node (lf 31337759285257) (lf 1135012670488936512) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 8707664918298619166728) (lf 680003) (lf 680003)) (node (lf 1990771) (lf 945857082992246840) (lf 1990771) (lf 1990771)) (lf 3375473)) (node (node (lf 2214797329) (lf 1135009369001164858) (lf 2214797329) (lf 2214797329)) (node (lf 64327135158341) (lf 1098979471933243404) (lf 64327135158341) (lf 64327135158341)) (lf 8389615707) (lf 138551552344088))) (node (node (node (lf 10000343173) (lf 864776894657298448) (lf 10000343173) (lf 10000343173)) (node (lf 1089971177395601554) (lf 909808493555867668) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 876645) (lf 1062940778772693030) (lf 876645) (lf 876645)) (lf 3490065)) (node (node (lf 10035244966473436872712) (lf 100063611633688) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 9224227824150619963546) (lf 1044946177043005514) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638233256) (lf 1099008059235991600) (lf 15638233256) (lf 15638233256)) (lf 3342661)) (node (node (lf 6107389979) (lf 819750797746552878) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504854511682) (lf 9002902895471056437256) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727597867123) (lf 7969939303522319876164) (lf 68727597867123) (lf 68727597867123)) (lf 3375485)) (node (node (lf 127005338443943) (lf 14630469710) (lf 127005338443943) (lf 127005338443943)) (node (lf 134704470319301) (lf 765693303735009300) (lf 134704470319301) (lf 134704470319301)) (lf 114852675792889672658419772) (lf 107214061289518))) (node (node (node (lf 13355901063) (lf 95665565057040) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 105015306240048) (lf 1499191) (lf 1499191)) (node (lf 1990851) (lf 945853783786012720) (lf 1990851) (lf 1990851)) (lf 3522847)) (node (node (lf 7748434236364146507923) (lf 138546787516440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091067) (lf 1062977068226936936) (lf 16980091067) (lf 16980091067)) (node (lf 68727060930667) (lf 9002893911361545863218) (lf 68727060930667) (lf 68727060930667)) (lf 3162451)) (node (node (lf 85835946946058649289785356) (lf 138550143057966) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15772377291) (lf 81370034634764) (lf 15772377291) (lf 15772377291)) (node (lf 2023543) (lf 9003074066341757288518) (lf 2023543) (lf 2023543)) (lf 10938941456)) (node (node (lf 127554691580040) (lf 16912449648) (lf 127554691580040) (lf 127554691580040)) (node (lf 103367511432038939215052822) (lf 7969795161945964691476) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1056879) (lf 102265521111098))) (node (node (node (lf 1812045835) (lf 105561169854480) (lf 1812045835) (lf 1812045835)) (node (lf 9076653869361651925158) (lf 1098976173398417458) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15638241477) (lf 882808885621522480) (lf 15638241477) (lf 15638241477)) (lf 3359023)) (node (node (lf 954848892909928580) (lf 7822284264148849655836) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953509409) (lf 8707529810309797806088) (lf 35737953509409) (lf 35737953509409)) (node (lf 7584210991) (lf 9002857885863061717048) (lf 7584210991) (lf 7584210991)) (lf 3514795)) (node (node (lf 778263) (lf 954863184614424630) (lf 778263) (lf 778263)) (node (lf 120410953392339) (lf 127550328537100) (lf 120410953392339) (lf 120410953392339)) (lf 66528440295513) (lf 107214597963800)) (node (node (lf 1540266) (lf 972882532000006152) (lf 1540266) (lf 1540266)) (node (lf 1549304248486510676) (lf 7969876226739257507860) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 1958079) (lf 1335408))))))
set_option maxRecDepth 524288 in
private def p20570 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36ee0d88dba8e7b0bbc39e462f863618ba6ccc47f1b31087617d821c86c30c941b0455d8362157213fc2f904fd0a0e17c8282850b0be41424387864e0e1a160c2f705810aee17b82ba839f06b40e741cd835a07320e8c1ad03a108ee0d8823a847f06c411f438d864e0e320e5c1ad03950d3e191834e84fb0be413e428185f20a02121c1b1048508f60d8823c848306c412041fb835e07ea1a6c32306990d26191834886970c8c1a5438b864e0e2a188c2f506210c4e17a831286a30c8c1a842e5834e0b9238ac1b10e29347617c8d1c89d706b42754e1988fa1552324c7350c91385e06980fe9c2b00ec1984e1388aa1552374c6ff0dd11a5639a86949c23051c0b4435180c2129c1a84e0f815e02b4014433186320cc25ffcbff072a0ebc1d58bfc97ff383c1d1839f17fd383e60e83b71a7d0e2619383889c1b0e8c6a046578d66195a15ec5ab05790cee020833a8e671cd439944b9893a12e2705cc071a960e5c6a24e09986235441d08d6e9c0f17bc2fa85d0871314ec06e83889c0b0c9426c84628cfb1a9433e4e03894a12843004e0183de0af24a7c227129d37fe19380d3071137f619383888c671bf4319471f8646126c1a6467f835a12740e6462b8a361c7c33f4527814a0842131c4930a4e098c22381b90c561c2a15fc2f7057d37ee17b85ab057d37e60a3816c9bef180c2a385c084430bec110430f85ea069c1874df588d612d26f9c21d1be3141c2828462865b0c641964def810207b218bc613062d37b65e18b07024231d26f5c6050b8137a601b83329bcf02240f64de58aae14bc1e7433388e20cca35ec6fd0d79190e37e86429bc712042e78554968b2d141da839d168d2d165a283a31695378622984550b6d377e225844d0b6d244e25389129bbb03bc0b04ddb85ea184c0d583129bb3184c0d583149baf13fc1798227014a083a172c2e50c220c526e9c6070609373604481ea8d131cec3444dcb88ee11cc6ab4dc981ba0e32135c2f104d5138e27186b69b8f00c41974dc58d4e36f63a6867e8ca31d0c3284d278b4e16942314913835a244a62ac2f5062d2c9e2d485d4881f04e4207473d8b4604fc15647158a76037411f41718a5615620b7c16f030605c230bc4470c2e13a2317c495009e0d12313c1b300d6187e33284e38e7a18ba010c0211a4e11fc681847d08f634a46e38b9680430084593802f0c4e34542328c55090634a426381b30cce187c38a8dbd1b8a138a6decc55090634a46e58dd31a5531566818c5500422c9c681802f0c4e345418e84651b99189e31383191b79189e3138dbd86c6340a387cd0b0ccd189e38786bd0c4e19ac62acdbd172d1c4e2d485d08e1f1194197461b8b7613a2243c61f0e2a1392011c6c10d69008638784dd0c36372c25584870046008233bc4470c2f1c4c39d870080432e5c01a80210cee185c3318dc88043186c68a809318aa132425584dd1b96121c03d81ed054a00826eac51309c9374e2dd8d2497db131c272461b9b9634ac30d803f04b62fb230dc61b1b9634ac228844f0052096c1268bed01a233226e8c4c909c9186e30d8035172d373e12c8d2a8c37186c6e44d0b8e5a1c5230dc61b0e1f13dc694461b88ca199430d870f00ae342c2468dc50965372e23284851a060c6401e8dcb1b9b19ac31386bd065d372e2428d03007a372623281b29b8f137401a8d2b08ca114422683190652121c6e3825b19922fb412c80d1048233ec15282b118aa020426481ed0cee185c35a87130666152c2744dc788fa370e1268d2a9a3b15e408c82808d9b1b3439d86b480431134010801f090a34ac12682411991008e2418d29098e0c742428d2b08ca113403d8023003e370c5f68dc71a4a16ec6c887130c2e1b341ae840708120e2c68e4dc7890634a4263831d090a34ac23283c11a4a34742dd84091b2236741ae4dc58a2631d26e1c48504b634aa6e0c017001e01ca6dfc6cd0e76198a6dec03708f206ca6ddc5390b6a09026dcc57902320fba6dbc6cd0e7618da6dac159014136ce0858565025e16546d8c64b0dfe1cda6d7c3c900f104060c38185044217ec14140fb8b52105a03cc101002203ea03bc079001a01da275c49d03aa09d402e81ce89cf13ac21f84e69b5b176407b4d91898e13a22ecc0cf019a065210fc2fb043d175e2eb85ed0bb119d60d88d908c5718ac33a46c98dfa1b2238fc74d0e3d36ae39d86cc8d83185c3604da98d821cec3864da78e7619da371c4c903d5188e31186e29b4b12341a14da38c361c3a361c61b0d853686367872d0dc1367e2748d9d8d9a1cec3894d9b8c0a146a33cc679036d19c639e867084370bec10d46d38c4e1b4a33cc6710e7a19e26ccc3c71b2d19be39d866e9b2f0c8419d4d9581a60ef407f4d938226045c0144971822a0444014431585ea0c5248ac0a5044602fa489c061039d0c1e17683068abb034411f45578aba11342ab48cb91960a5c14489149197247414689129173364c4658299051a22e2465cd9312e20a2c4654d93852e0a2414a88be9b230344298823e9b1f061c0c6816c9b1b09bc14f4d899b1a362412a824519a936361288d8c9b1709446c54d899b12363612c8249199d362e12c8c7c9b1333041268cfe9b0f0a5414b879a9b0b016402e81949b070894114885e9b030e4c1d28c1e9aff0c641d6832c9afb00bc01c803515c9) (ReplayFast.packedGroup 6 0x10660a382be86bf05241af8418821f043c2e145d982ce1762744c2af1d0f1a743544e8585ce3a0e27c82049d030f2c2ac46298a62156225fc1a31bae18346de86a70611107e09c841f1bb912f625e8449097d15b6087856d03021a5c13541c5815e0714110412986fe0fba05bc13705de066c05b815f016a02e43208649025102de329864f0c9218a405b81289cff12042aa4e7d809206e273dc191050939e6073819902c139de32586969ce739cc0b04e75849a2c42005c00b11ae26aa6ddc2411b7614ec20b4deb8bea15cc2bc8dff082d278e01f807293330b746fc4143828603cc0b5499584620ab246dc10f11b525fe068823a926304641f848db885e0bbc2b6823104d61a6438448d785c23762462c0a7014a258245fc38d07a522b670782208f330c9c19284148cb714c46f145c38ada09aa005c909111a277400589aa8a1b00fc0398317803203da005c50d0016108c4e6400b9bb2066c0058179014e278c2a58ddd0caa1d1c6f585a105b22652005c00b0b72155c03c89cd0a9603bc5eb400b85ea0c5c6ec85b90aae01e416c800a8ad7152c0778c30801715ac0738c310a9624c44cc829d001625fa2b5c8c5115a002c14e88be8a1b0bd46ec83170c2610ec201865b05b2270c4c884310b42143409b82ef0336170c4bc856b0559170e11889788a1b0a74495400b8b4204dc302819b04620ab4350869b0caa1cfc0b085c301ce14343cc88d70862002a32dc0a7138515ae35081810212043c46d41358c9a1b72005c5a1026e0bbc302819b04620ab4350869b0d3a19540c0873f0e0e03940b1810d026a170c3a5856b012e026400584df0cb539a614e8c550bde17c47344e738caa1a82738c6490c8139be0f8821e9cdb368c32f4e678376087410d85fb1ccd39ae1b8836f091a19641ae4e6983760884733c191050539561bf8db88a870b6472a41358a86166c6f540e581ca04d235bcda30d6d399601f87570051398e32486ab06113986251834e9cbf0f2c6cb4e5d81a203f272dc44b08b6156272cc6550d5d395e05380bc9cab38ec0f783150306061c71b4e258bee38920a2c143028a00a2729c14902d9394637886d69c9f17bc2fa85d49c9b13a4725c63d0e35392630785ab0ba9391e2b886008a6b14d4300420f8a06083a722c4b51c87368c3324e39828e38e232cc6d30cb1390601b809e9c7f015c0394e3d83de38940c68dfa9c7707bc2f685f1057e06347124e3983de38de71285f7057d38d62428d969c670c1c2e18e318e3a1aa2717c4dd06d538b633686be89b707cc26d4e2b860a36d40974e2992e20a0a713c0ab06e1106e2da841a826b04d40b04dd389fa374a11cc3071be602f20a5c5af029608e4160474989fe08943a44e2583de087a3a4ce0b1b8e146232bc6570e91388e09f85a3055d3886085812e9c3f052420c4e1d89fa0dba2efc70f09d114760a885b50831145e28e85df0a2d382e0ce8e018c1a0c1a2f1c5e3055d37ce31f86ae9ba7029c1b74dcd8e46146a6e3c6b10e4d36d632586ae9b67140c1084da58c461aea206c59f081935fe17a8316922b00446fe467d8cfa196a3abc05100a606523aac6250cb11d4e0c087048ea3029c05f474f8d360ab23a6c0dd0a7609023a5c5c108de170a3a1c2fb1be5189e01786268e830fec6d9473b97fe382a39ac0331b69186e237861a8a4f0bcc293472f85f63802396c2ed1ba50cce18c83328e530c646e3472589963732207c42d081d04060c481008dff0c6c6d246fd88da06ca184c2ed0611083e179820e8de7068c48a433f86360cfa1a2c31b068909b6178826c84230bcc108435b863a0d6a134c2f104d1099e178826685570bbc155421385e6084a182c2ed06090c0e176830286030bb4180432f86320cba359c03b1afd0cae18c832a86f70c7c1bd434186360d021a1c31b06850d1e18d834686ef0c7c1bb4379863e0de21b7c43106dd1936359864c8d631acc35846a38d661a8a34cc6b30d311a16359868483031bfc0c046558dfe195236dc6ff0db51a9637f86f28c7f1bfc31f464b8dfe192a005c6a5001519b6352866c8c7b1a9431e46358d4a18d2312c6fd0c491bee37e86fa8c771bf431d46e58dfa1b92391c7250e451b6639286d88d071c94341468f8e6a1a3a373c7350dcd032e3a180ca8e3b1d0c3a046f18e861bc234ec7430d391a363a1868c8e031d3438046298e9a18a2377c74d0ddd1a6e3a6869a8d231d3434841a58e3a0692385c71d0e511be638e86f88ddb1c7437641418e5a050237bc72d0ded1b3e39686ce8d0f1cb434346398e5a18e232ec73b0cb9185639d86148dbf1cec36f45eb8ea617aa384c7570bd51c1e3a785ea8e0b1d542f547038ea217aa380c74b0bd515be397856e888f1c1c22346618e0a111a32fc703088d197638084468cb71c2c22346598e12111a0d2c6610349060632e81808c9b197c0c046418cb60602314c65903010506326814081971904065400b8c52002a312c62500151886310800a8c3b187400546198c32002a30ac61500150aa617782a8855b0bbc15642af85de0aba206c42d08190f7621783dc87bf10bc1ef436d88620db21b8c43106e10d6618e835886bb0c741ae4357863a0d5a1bec31f06f936061d68d80857b0bdc15e433b86420cea18bc1ab062d38160d78e049bcf132c6f34dc98a76372270dc1a90875)) (q (ReplayFast.packedGroup 6 0x2a4254bc043078e03f2107c0ab041d1d5606185210ea92a4630684fd03462a365438308951718e430e4a879b9a1ab2542c25f054101d602a807494fb0c9c6e44a7b8c1e386a53bc6070b3e38ca53ac3bf067512ce35b84b294e7013c0db4a718d3a0ab2537c24d04b62bca535c44506f929a6158826f0475299e2d4841294bf11540e74a5d8106026a52cc31f018e01fc30a4a55856209021adc08306b50d0e246804b06850d6e263835a949f123c73e4a4b891a12d251cc5791d2528d604184c71b3e0d6a516c035005e2bb2514cda50661286e01e832c942b182c1828a1193f21642505c52f0ab11c160648704940f11e401e81b2865711e419547058a520df2361c6c30e092816240855a9403132427449ff8c16164418489f98d621ce24f9c6b1061127be30583088e1f126c77346eb8cde06da315c47b096d121e264861a818b293c78180c48327020c204835c818b03140c9846d0c56121c7678a748c6719b40d944878c56031452f819308da0da41b181b314fa29dc3338513098e121a315c0c5006a2852175c70f09c90316315819308da293c77782eb036603143338a671a16375426484c714b23be455840c583261234175862b08da06cc331866b0cce19946d5863b1a16368c77a82eb018a18ac0c9846d14220d8c5348a6b1b22131c77542eb85d628b452780c50c56064c2368a6f036619ac31d836315862b64041809b013e02e40ac8a071432292a175c369018b18ac0c9846d149e3bbc17589f300ca06cc331866b0cca1b0431986bd1b461ca44f78a971436280418d848d1e1229541a2806b096a067c085861501660314064864d0dd60f724f9c62b032611b40d9862b032611b433586bd065e19ac31d8a4f143627e452a8055013e2a8c0ac89e3147118ae017803d00560914126862b13e627e475c8a0a8c57293c17c82fb00aa3ac40e88a8513fe2a4422484551d01064e0c98a4f0c563ac4546824514f518ae0c9862b15be28140c983691e2128160c9862b15be281401781b3032619ac35e872906d22a9a315c193145228140178473146a18ac55f808314ba198c33586671b5618ec685835d013e13a42108ad494bb11cc51bc02f036518ae0c98a35145211cc502802f1df229740d980810cc619ac3338da70c76342c0f5809b09ca13a427f80b90c0a18ac2934a358992131c52e8ef9157d28c624684b2943301544f14a0193f2012c54b467f844e08a44a441938326293c17c82fb0cfe07544ffcf0313fe28dc1258a7293ff094c51a49f3807200bc4f949f78a5e37f22f9c47d078a365a0c9c2f9149e0bec33f81d503ae28c40c9825513ed064e5188255005e064c518847705f2293c17d867f03aa3bec54241939462293c17c82fb093a07440068d9903260be452782fb0cfe075c4ff81d513ee161c2f9853d0bf20da450085d1140e16ec4f041938bfa0be452782fb0cfe0754518849d03a200346cc81931dde0fc423f8d97078229c412a8a6114322a1c05c888694e309545454a3185f2293c17d849d03a20034556847f1462397c5384a3185f2293c17d867f03ae075424e81d1001a2ab46cc80191e323c5c5058ad31462049c05c882c9e2f00640068f169e332a4478bc3cb01f92ab67898a4f05f20bec33f81d5150a2ab433a824514e928d61228f0314692a6e17c82f511712956040808314aa3be454d4f15840a07fc26881fa9e2700f423c8ecf9d9e06ca6f3c4cb0cfa379a53dcf0314f53c462368479154d3c3e34a86408963368c2584f0d82163a44785cdb10255252e114822712953c26025806c9e0f116c2aa4f058a5e034c1e18dfc9d63074c7584efb9df606ca781c2f705f20bec780c23d0476115400c81d09dff020404d4efd88a6074277dc66b0d7a1ca277cc2f705f63bde26c809303f53bd628984b29cdb39b425a4ef39c8612ca778c4cb06b52a2631186c6950f2a1c1ec8a888c3f187c0d946c3886202ac0c046198d861862372c6e50cd53bbe17c82fb1ddb129c03081d09dd7020c746809e9dd3020c770433f891a0cfa773c3e100ae0d3a772c083013d3b8e34b864b02553b86335863b013d3b7e29785529dbb010c6cc4dd588ce375276dc53104793b66040809e9daf13246f74ed58c72199a769c0431d713b4623e85589d9f19ac35e832e9d9b00fc75e4ecb85f20bd414f4ec98cca368c3338d0b08da144c272844309613b1e2468ec580960d126ffc3e11bfd3b0e29480c906f53b0601f8ebf87863af606980fc9d7712141e2833a9d73121472f4a4f85f20bd414f88b9149d3ade0218d969d6b121419d4eb388fe0cea758c2f905f601540e543dd87f60f72757c2d30e593ab617785a10e013aae0c3818d02d13aa616682d3130d3a9e34886a6847318340d1822904710cae01e832b1c5a06ca1c1c455069a0e0a752c1af035a08721c1c38307e514d629c85349d47159c118828d04d139be0148e0f1cdd087e2a785511be106fe10f822103e606fc2314ea1887617bc1f84e9f82a216d420b4df39be60c2274ec1371d3716841564e9985be37ea74bc60f09f20b7c2ea4e958aee0a1218ac2e106290f76085856507b909b614981090ace09b2699ce951a66161c6bd4e958b06163469a4e9382320fca748c5650b21035e06d80d703293a3e02080749d1b10841ae4e8b83420b4c30382950609170e17b81470329) (q (ReplayFast.packedGroup 6 0xb444854f4185a63d0272cc19d05a23ecc72c815e9f57115c7d54fcb85a20b4c4784fc985a20b4c4874fc79e420daa7e2c7e705a21ea27e1c0d9056608ea02dc05b06993f06118810e9f7f0c9c19083cc8fab06bc0d887eb07ce1f5232bc29b07fa195a7dec0e70332180c2a38fb09f7704e40c041618b3e108409c81608dd31ba43574fb9821615947cdc3fd05323e6a439c60310e53e461fe8f9a90e706641fe80e90a8a3ec2346c10910e63e4441e88431e56152407686930d1a3c627c8c873046220f2439c1990212159c0738f9b025621cc32282311f213d4e08485671ea51f263c382930f91107e168841e9f6f1b6c3574fb580360d327d9c19d05a20c127b2c45508b6142232bc0e903420b54211872d0d561abc32486551ec905860b086571bed3ec608485671e153ebe1b986e707b93e9e2fb85fb046e3e9c1424a1185363a2c2a38a109f5b0b2c05b4f8d88463e327d5c45d0a113ea609b82cb1bb93e9e0c582c09cef039c118812b1cee3caa7d2c1ad036209fa7b2cf65025539ce2118e97059e04dc7394fa3892e12da1c0c40307011a3e30185450b210976355868f04b93e8614a8e929f3f36c43c84e9383423a4a7cec5471e193e6e07685491e153e6631b809e9d27039c1688e929f2f06ec0ef43818702045e1f783eb022e0d327cac32706460faa734c1b1064e14ec2314101853a39a40dd81008b2f11cc0d945938b2e17742c94f938a8a17027c8c6911e55273e4f08549139d238e07688e29f1f167c09c8f8d8b82195c0b04e2b821638aa155c5a105553e16399871d0a8e3e127c5c69504d53be60ee8ef903c52a2e545809e9e173c2c2c842678d221a6c133820905553e2608c82849f0f0fd4498490d81ce03b4486464b83760772323c5470c06191c325871d0e6e3e162df85e10b213e0e0c184169f0327741fe89ca9eff042479543df8aca0f7a7bec10902553dee0ef81bb1ef30a7c0f14f718a8e277a738c1371beb39c4095412d8342039c1688df502591a5e34b81091ee13dde06c81949eeb36c40974f4d9e9a077a7b9c495068d3dc6325812e9edf046414142e585ca155a7b6c0411df11bae37586629ed73cbc7b0c01900e53d5e12f829e94e712545394eff81b23d5a76ac19d05aa1cb2619c03518663bfa678c035013a30ce76a81b296032bfc1258b1e95fb33c41258c3294df29bc580824b164104c60988afc8ca736fc1ae45c58a8e181432986550e661d1c6fb85c50bc23d827b4c03903653d9e2018e1a963b0dfc74f413184962c72096c13102ea04b27b2c17702c13d8e2018f109ec3144c2c74f5f869a02bc10d4f5d892a013c36481b6851f25dc14788d09eb73d6c14c828d104d3d6e436828b10653d667ac8299051a22f27acc9830516237202ec05d039d38ae0d08e2a8c3b22a407388e087cf054416040eb8a9203b41fe8c2a8183151c748400b801627b2043c5470c06029c218819f0b221cdc398864b0db606047568701025604bc1b780c1010e167c07380eb00ce05060a0861c869f017c1f3834e9eaf0acc1204f538c921a543998f529eab168446d4f539e5604ac12785909ea3180c2a385908ea7159c08487528d9319cc364862e9e9f0fd47884e2187f638827a6c1bb053d3d2e36083449e9319c4262865e9e8f04ac0bb815e9e8b16146bb40a18c76297204ec0a1000602727a1c0311e85015e02b871e9e8701ac271c4e30e513d062a3829719fd3cfe10b8508896712cc1974f3d871e155a79dc009013d3ce639885909bcf0c746f34f0d87f63c32737cea51cdd06fe6f881be8adb10bc2b64d3b834634ea740c46f1d013cde01b832e9deb119c77a47498c1a1d222b5c4230ad53cd61d58f30831f03640c74e1588d6385271cc037066112fe11484be9b8b0b7471c4115822a371274ec02f0df929d62428a74945b00f45164e97859e3a726ffc3bd1bfd394e2d58e969bd306a47294319863237a2799c46b0e511b8e04086e29e6311d41984f2f807e03f2498c57912613cb624b84990c010c560d383149e57159c1354f298292105a793c04100e53c9602f834a9e47062c0c2816a8707006408983829e43134c1b04f1f80b606526e2c1c1050534ee11183011b8a149a607c48f036d2f765ee824d0496303a5eecbdd04b6338261acc3519e6096c5f04c35849a092c61a4cd79a76093466b418f831e3c7629a82408f230684095478f8f1e1e442314f1b833a068c0d0882291ff1bdc37048c991fe03bc07388c891ff228407688fe9e3308c412e4f17814e13f41b84f118356184c21d4efb8be217dc2e84313834e0c4a77cc05500e53bbe298855494d7102453581929d3307bc74c49d187b210244e84eeb86862bce364866a8e232bcc3884ee781a203fa03ac04100e918d631a86ca9d1f01547474ecf84de08f275cc03d1d9d3ac614a8e93825637d66da83048d6f1adc6fa4e818b76153272fc0d101ed391601a86fc9c6739140d94dcd8c2a0dd432e4135826a0dba32cc31d0cb2064a310c31d1b2203243104dc9807e01d60e980749b3f13e42ab4d99806a06ca6c8c4090e092bce33686fc95db14c456fc0d104812b660ae809e95ab09bc33a4a558a622952310c6230c412b4e3668332958712141e28eb6957f0ee419d4ab188b60e32556c5b90aa92a9e04984d906c12a8e29882408d671aec3594a918452) (ReplayFast.packedGroup 6 0x129e03084a694e336140e849f384b609345ed44a7894e0d324e7c57507e127364958547125926de29a823c9043273c2a585471399205e4db88170a9220824dbc54b0a8e2052299c5370a6618024dacda9146126ce296852b0c0126be0ea84b8933f03cc07a8e0e89eb02ac6d944ef89de13d228cc4fd0a3102fe0d180be933715941fd8594932f29746db835a817f37cc05f487b845221121efc10b07f60f7a28dcdb5108901c62f3851a80df370c664400180e20004037412d852a04b242dc87b10b526161a48fdb1307128c30049819e5a12da4bec9390979253624e81da92673aa44a6491d9d4a00a470780550441214e48e8853045224ca4b4c1a311312596192832106d5258e2248d9692a3068c183494d935a0b144c949479be602f24a2cd4d073a350a4a0c47d096e1154768493983b624de24e84b6921f115425b445988b23ed2467c45500b5099e4678c9319720edc5e8417585ce13e42eb417382ea05cc13348298d561a9c34a869b105209aa47cc1d5097913562388f3689431354250483f833e20fa47ac2931efd23c62818e26870715c41c148eb80623cd2473c5791edd0d7e2d8835e863f0c7c6e64135886204d22c6c5850b0e163465e48df8e762ffc1d683931849105e0c584168d731bdc35c48cf919e2f5c1d88bc6919f0ed41d98c988e4b1824786467d899619f439248c3923224ac14d88a8912f225c4224727907218340d089f30e4d12862508f3e917b131c2648c529133380444bcdc7107102260448ef091270e5c1d48d6e91230ebc1d38395183d21f62368d7a90ef11b423984791aa521d62908523163121ce4888919044a24a2437c39307562d1a436c53b11e121ae01c8af490d313240408e4d0135219e3068a871c1521261498fb08d3b182c34e830887ef0fdc46789cd07f2275208bc5fb093e045c7ed4847983e0e7c60048458c1a0c2241ecf1319211f267f6829b0f9120ee2b382689073183428c458598ea32c42c28cb4857f07bc0a382dd057d20d60f782df040120ce2408eee8d472cb405c8b9e84cf099c795469985de159c14682310e121a6435188319e5620a60bb82ac904f224411488e68e9f151c34e8e8a8e0f0b8c102469d93f2164a349c9f91ea11a366e081de8cff06bc0ff408785320fec2b2810b010d17a602781b88b8b042c7ba8e90801717c40058315112915ae7ee81e28017002c44a84fb853a35fa0bfc3fb1d2503ae2018e54801713ec33f82c3112a0b6417180eb001615ac45e82f10ace0a342e288a51186237c11885a10c0605fa2e2c28d044e3d3c3a7456b833e17a42e28f5911ea261407386030a8e3c344c08f6300f2155c2b5897c8b8b067c304822711ca24dc4a080e7053204dc2a38f0d12763d8c49c84230b8a37722f4c4fb05e20a4c2b385e90d1a243c47c8603046216847bf86930d2a1a74381817b05591a36149819f01ce17944cf860310e6151c4cb8f0d1ec6266a2f2c0e702120a4c2f245e98212159c149819f09f6182411385e91f2221147b188ea8bd3089c14985e91e9e3ef22f4c1090526251c07385e5846204dc7d68f7f0bca099e5388692801720cc005894d1305002e17e8267044e06ac005426782120a2c4a288ef12d608c40738e971f5a1a7c2f48f8a81d713ec7ad884701d620c44138823105220d430482f10ace08c42d0817f9d2e1a7c34e86950e0e05fc79540eb89f6211c7ad826710d620ec43786090332039c2a38f0d10d23d8c03c85570d1a219c1fa80ea84cf13ec7a78109108e159c7ad886d1072212441e8f510462099a436cfbd0332042473b8876908f3d6c419889910da211c43a889d0332039c11885a10c0a39cc46d88931ec6225a33fcdd90cfe21f24a5c185087521f66ec887c82c30b5c0b048b183c609d40ef489f8a8e180c0d182971d5e27e4748487b929621ec4d7483f8342066441f474f913e22dc458874f115d2246473822312d121ee111896290b721ec448822510b5253e5f3824b19812186430888089eb13d4231494d844e24fa478c0dd071523b614c88c691cf26dc113895091bb013c7b9486385a60b4442447758eea08943b4474f8ace3d4409b85a104621d3c398484591ca239c4788f5511d91a3642286090d1a20ec433886f10c6066421185c51f51226e0cc80e71e8d218643082251135225633f887d90f22374445485d912a21f442e4895912a089c11189b2912b2534114896490fb21f411288948cff19fc7f848dd844a216243fc87f11ba26d4111896691bb360c4a7487f90fe226245ec8bd044e22ba419c8dd116a089c419461f8c3e01b27fac82d11a2089c459487f9b0621fa7f9c0d307993ee63048fb8908b211444c4ff192b6088c4d44fef86d20812422c84511363ef44354fed8f920a443bf4597806a165a7ebcfd711a13fae16589869fd30a7c0ee42678b42099c39845ff8bfe3dde06a8f769fcf0a040e982849fcb182c1824fe38a6208fa7f0c24d17c5271e0258626919f0ff41fd89c687ef233446783f711a53f7e26a81fa9fbb36340ef4fdb893e0d227ecc01b002e00340e0897100c523a647488fc9faf231c11288b292eb04ac3f7c10b021225d23c3cd870fde0a643c348fb858a0b4416988fa9d27042c7494fd581ee0f4a7e9c1af04053f46305860d13b923a6483822511d13f3e23d8fa2933b04e409b899c9f9b)))) (q (q (ReplayFast.packedGroup 6 0x106e3db832590161dec17980f90f62117c227845d08ae1e1c192879b0efe180c7a8873108061e3c21787950e023ab420d479589fe1e52192c325033e1daa192c3250fce1f1c3d685470c061e1c07c87b108be113c2aa8321064e0f4c0708f0d08061fe23d6c8d70f5d0c963c3845f089e155474586ab0c920c943d647c788be113c2aa87ce8f0f0a1c6bf87868f7b0a1c6bf441b8b3e106a3bdc7bd1b0e00743bd82990f8d1ef622f844f0aaa1ef43cd87c7102200723dec0f90c061ef44098565113e28443b0481381f21ec422f844f08ba115c19284030f1d0c9616980f906420c940d08e2f0cf1204674586ab0c921eb23e7c0270642005419381531fa91eb607c8321064e3efc1e9840301c2206c08587908eff117c227845d08ae0c8c19385650ace1e3c51c877e8f530a6c76a441b864a0c9c20d46c38a061b0a3cfc81914721f3a07cc3f506460c9c07c83ed030a3e542f7843a8d3f3e2c34f43f989fa226207cc3f508be113c22e845707f21e3c07c8a7b0f52206c1fe881281f30fd40138321002a0c9c7c283f90f5a117422b844f08be1e3c0138321002a0c9c40980f901d23604600839117f90fe61fa88110f3e0fe2408c3f514f61ea41fc480f9e2631b23f0c20504060b640fd43f98f160fe43fb476f814e1dba3edc4ff101d1f4e2cf86070b811f4601e8479145236420f5c03503d51396017847309c91ec619383211e2634fc1928d3d0fa2299c3d887fc8fa32014789845f089e0c8440585550a8e352a3dec01d0f791ec62048d4689c7185435a406d89c601b22f4c4950bd11e8e190832717fe352c3d0cc2b074235aa3c9c3f511bd1e0e3d187b102e61e8220dc79308361e0a3e6c325064e1f6c20d87fc8f6f0b8c6ec401d8ed61f9c46b801c8f53117c2278321064e15541e64753833e1d4a00ec01d0fcd1e7e0138321002a0c9c7c2401d803a1eda145cc63049a32e200ec01d0202150c12187d10fba207c0b9881c848713e44b2401d82020c84192801d0a860dac013845f048613e440887e10fa610c411887b1004e00543cf80f70212039c1458fad178100763028101064216e422f8027003a113c00a83271afe3c4407b8073050e15541fa83d3102e39443d485b9102e066c21188cd102a1f340738fb09ca32ec45a580b91971103e70e8e51081d3e26077854b1f193e1607b83ce94cf0c941938a669adb35b41d08c2c9eff35a46a3839f1ae51e660a487989eeb0c8c193810902163dce3e68a3910253a1e743873c8a6f2a8c3a680d901f50e1e29b83869edf15141fe8fb0871714cc1c54f5b9dee0daa708c2dd1c213d662228376899b133426786009e0f120476f4bdf985609345ef4d3984aa094469c48ab89ee13c423148a5921a03bc45248a788963c1a412c825114e08a44554f458a5e0e2a187c2e1061d35d67a28d74923708a448d4f558bee08727a3cf4718520eac61b4f47875a0edc6bb4f3f9a16139a787c45b1e1d3cde01d832e896711ac24784b29e6b15e47c44f2b98d2092c5eb4f198d6e3cca787c1f30e853c26307843a8c6b18d47844ef388aa3bc622684b69c9b029c0ce82ed086221ec54886af1f761ab439186af0db618fc114860d0346146427e80a708ce0dbc05e84c7012e13a46cecd9d06b9247e0848f0f11e9215642a8229123d37966f285548dc713a4726871a841308243714ad981062b62747c3b11c7112ee22a844d0975099e1c7807904cd15be312856e913308a444c4e89826e0aa2731c1190af234741428e4383760a8a705c1d7150f3f3c1104a4b807e2a1a038c6090d561ab4399872300e216524f9c0a7047120c61638e0b026e3a22414c5e105591cfe16c8dd886230b8c1884173859a05ca396c1a11cc51bae4f98cdf0496301a34cc60b02163e7c4cd46918172026a175c47305d6165a050c0a10cd518ce00f800f01ed18be1ec862e89cb1394319871a8d17075c74746798c0e0a5c39686ab1f0a1aa21bec52106f907ae040868b087e10f433c81ea8d1706cc0bd86630886369c0f5448b88da3a747218a4a82f71bac0d94173851a08c42b385a10c06151c348868b0e621cfc78c858f0b7e119c0b9869f055a05ec34c850b091600e477981b282e7151c2d0860304620a3434885670e62163c7a883f5105205cc396825f0d2a09a447a8831036a12ac7888fe890633c444534173851a08c40b946918d221a6c4184e9385f6141c3004e7795d209345774e7388fa12da718c5c11c623f9272ace31060d16c66d08d428837054420d45ad8b5a16c42314da588ea3692726c66d0b2d38fe77a8a649c4f010471f4e0180860f046cb4df387622b6a6dbc431085a36da6eec03f1c7d373601b8d430d9a0cba6e3c6d50cda391258ccd53163236a26e1c54b146926f6218842f137936de36286c10d9e1ad41ac8003065d350e218842d1a8536d61d583b1159d36a62168da89b4b0e7c1988da51b6710b4217852106ed23fe216842f0a420e6c6d988ff06ed36ce21685bb073610926c1c42d085e0e7c2908d83066536a62dd84249b0736941bb4d53886210b42638356867f10c4217833e9a87020c1ac4cc982b232c447f8426998305642134cb1885a10bc0618378983f0d6458ccdab0de92a1e06980288c2b1b047634611830a0fb20f6c04b068104ee6d3808503da04ec30a43118c220c421aec4c706b9) (ReplayFast.packedGroup 6 0x39d4582402581ca167402687ff044e009427f867f058602ac04c87a4815702ac33f82dd01ca01343ff80250b3a029411384ff0cfe0b0c40387e30fe21f5c3c4875b0c0a25a411c89510862168414a84e109be1a9c25f8d3b017e1a6c75681e7005a012404f81e9027618da072c0250f821e9a055c0250f861e9a026c0250ffe19fc3b1804d05ce1de2026c7c104461da42ce84ff009a1ab4391855f10710136745875e804b1ffc02680250eda1d9c21880ab0ef218142ce84ff01ca1cc40a8876502e61dda0a8c1b1035a3cd43b8875f0eee0fec2b282991ea103960d881ad0d363ab474b82310eca3cd43b885650eed02ae09b859d09fe19fc16185b905c6088c190876910ce18343a483070d32119c35786a70caa36f40af820f006a21a2012c67f004a0b8c3ff87e30b3a089c27f867f05860262012c7ff009a02ac2ce822702a6009400980e50b4603dc108879c81cb167411380e502a2054c230802508a2004c6bf829d01ee1554108877d02e61e5a108c1b101ce058e5eb824d178105460a98461004a114400980f70f0215543ef80e70a8e2f5a072c59d044e054c23081b1004a114400985550f72151c07b8f2a815701340a982e90cfd02662af8968809b013415e8806809b1ffc3028151054a167427f867f05860bcc16c8223064201343b687730ed210c405581390b3e108453b8307081e138435786a70d4a1b6c6de8701081a23c41078491013101360a8804d08421fea026c59d014a18140a882a509fe19fc161867b0eb21fa43f58645086204e42078355009a3c5c0728e790f090396302859d09fe19fc16182f30c9e19546de86ef0e021d1c6eb840d09221d2c04cc5251bcd013609c859d014a19fc16182f30dae1b7436c86510de21c74342864d0bd603940b1840d1bee0844026849304ca026429283db0add19ee2ce80a50c0a13fc33f82c312d208e44a884df012e026435786a70caa18fc36d8dbd01ca1bcc6eb8211009237bc33d862506363c5c3ae47c385ce19fa3e0c2e10cfd1efe02f8f1e8f271e4c0b547bb828a05aa0bec17d025d098e2d08262814302e401780a10b2d15c61f589310ae208fa3d9c4030876061409447b185ce05ba3d7c04301a60f0407e46c98d9217a224fc49f13051a4e14b86931d5d005600a88aa89df005427747ad802a22b23d5c0151e1d1ea600a8a4a8b5b00542d647a3802a24723d0c015133d051600a81448f3f0054714479b802a3f6210fc015043d1e6600a8e6e837f00540df4795802a37c23c9c0151cc91d0e00a87428f1f0054693478d802a25c23c5c0151b2500a600a802888c70054231426b8d561a9c34a869b04d51e1e2dd84e68f07085c101477f888a186a28dc2d50a350c9e1d383268ef70e643e8477585be38f23b7c037065905fe305817e870315c41c0476b88ea3a3a3b0c1a310f51d4e00a82070b3a383a2f2c2cb0bc91d162108f8e851b0a347a9458d850e16320bfc29b02fd1cee1468fbc8e73181c508438188aa0e022b6c2f10ad91b0e1d78892883f067420f42238b3a1b0c11182270fd91b0e3ba859c8d33039c3af468f8c1e2c9a322c5990b3e16843ea41e9855a07a41574263826e3e220f4c1e904c5170605380be8b6f3cd420245a388c211442aa43f983460fe22cec7bb00373a9400d8451035a004c7d180730b23077c3d9455f89ba3f4a294c6510d520c0215ec1b1035e0b7c15e451b88421f4a191c4f9040109ae414826a82a30544191450f835205aa281c3cb078235c222fc4fd048511761d983a11a3d115e247846d0969113e5ff873b0f261e8220dc875164214a45a3432787560e546a04325874e0e941c88d44864706c40d785b505810c860ce819b0ed10c4e497891b109d047e08f812316190a4678d830084871834546406d8342146c3c8402785b60c4a00ec03100d90056121880b002a0a4420e801d0f99005614888050a8a0a4422f844f064a154c0138321002a0c9c07e8e08859f16742cd865e85230c943fb40f98ace0a442c8401d864a1fdc2d182cf06460c9c3228a3908be117415287990b6e201428786030b420bbc2a280f9003a1f9c17a86130a063eac300855f0f7a106c3988701085a1ff207cc5a105fa0b243e480f9034606843b040f98a8a180c07c83051c621aac20e873308ae1a3a167c805064a0b3c3d5845f089e168c2a982a501f2009c00a8323064e03fc3d1878314721012281c5030fb61efa287c5a310150b3e2d1880b064a0b3c21187f6859f0c94167878d059e143c40286030b4204dc177832503323dd42e087c1101a10c436145c1864a3dd40cc8805003a20343d484310d5e1dbc0c042cf859e20142a286030b4217043a386550e8a1ccc09b80f91cf21e1c3bf85908b47299c2d18645864a03e420287b08b470bbc3fe85a30fe604fc216880506460c9c51c878b10061dac3e5860909fa029c3a946118536068443d450f900a0c9419183270aca159c7b9450389fa140c3e1445786460c9c2b285670f3d0c961928804883703e42c885670f950c9620d83250c1e1fe419183270806184421d441b8f16106c3f381a10c160bb408582990aca10bc19280f906420c9c30784570a7a0f4c0708eb10f221a6416182c50c8a19242e986ab0b3216ac18487010a1e1f7222bc7e70c160a640d080f91d223c3439c80e10d620c14161816f1f89)) (q (ReplayFast.packedGroup 6 0xcb6228860080b301640e74017802e0cb2220c44117e51676103859d05f618041108451094a073a089c715022516b61d985a28aeb168c1db8e08899f133c2d78462865b003419645739c8e15d4231455f99ba092c602451591aa140e46081731175135e2d98462800302e4000449f9a6635d206bc0d71bf9125624f834c88a315dc2b98462888b135c3004441849633321f4cf471a910dee48688a51199017e02f83e886f31e2c792435d9a6a34bc1da8bf2865b00643d1431f9c860a7a17fccff04b62f9a15bc38f1da109861e48556841b23b44d5420b9c0607420dcc0d1005106960d280ed01de208a0d2c82f01ce210a0aac46d08e62eca088caa3047a04440aa41898f1e1742002c5ad0825000e0028253000505561418499096d04d610182b704090016002812583b201da05dc25b1e55027e68f815917290016002825b00050016345836300063acc1c78057008202ec2f983bf06d2027c6388d091886001468a8d131726346401c804f092a05641ec80c308e6165c0bd8cf10cc6089c36f82eb088a0dea04fc039013e2e745cb8b91172a2e6423983d9081204940d9409f810600e404f8d211a5e030c0ac840d1f31027e041803908e6131c2cb86630cd636ac31d835d013e05646868c451a3e013c24a831e8177346c698803906d22e7c69a80830b2e0564770400380ae3acc020807703b2075c0c4800301760da41b1813517d611045a94135871e0f1c1e583c11a56344469a8b9f1a46346c69883d90b2e1024092c0090cc502ee001818900ee075c0ec8eb300ae0d8c05d8369026a2d4c0928bf2826b11dc1c783c7078204d46908d29173a34bc687852108120f6401a83770dca06ca09ac12516d22e445ca81a51731049626380350b2e0bac331866b0cce19bc31d8d0b14ba186c1138d0d14e6311205dc38f000a34246218beb06d211dc0278495078e0f045c98d191a2a344c01a859707b214840bd86630cd6199c36f863b1a160552002c3631a2d000e1b481251d6604d41e583c703120e3c02b82550006357c6bb85031af20f6420481b91769000e1e083cb098e000c6ad8d5d065a2e9a001c3c107960f1c1c782510176000c00280351762082c204835d0da2188c1bc83d9175d082e1e083cb175902ee26384730366198c33586671b56082c31d8d0b01060bac52e84e906ba027c28a80bb0e89082e1c78bb1175e2eb41ec8409001106e601a86ee824b0954759813507820f2c1e3807703ae015c0dc81251aca35cc6258d6f06ce2ec42288d7883730d8c6ac41259d6604d41e083cb024a0d8c6b041259d6604d41e583c7024a0d8c6b141259d6604d41e5818900ee075c1ec8369037211cc1b18c49158e013c24a8ba9006a165c0bd86630cd2083410586c10cde29641a385e904c204920dcc3631acd05561bd81550f0d069624a8320826b062403b81d71d66015c020836906c604d20aac2270abd04d636c8c091772305460c8b59009e12542398597006a198c334817b0cde083410581b904c21bcc3608a3f0be60efc6098c1107b229641a38125826a049405d815505fe069236cc38f04aa11045b28b5716be2d8c2f983bf08e62d745ad83d90db111061c786dd08e61bc46178c0d0be60efc6148c2307b2110236ec083006a06cc331866b0cce19bc6d5863b1a161b5c04f86dd098e2fb41ae84e9044e108439846dd8dbe36ac1c78c37185e30342f983bf1852308c1ec84090db91cc66058a7317751bce12a8c1a8de311cc23b8c368ddf11040d986631b561b7c36ecf5903251106204843f0882064c6d083768db3102400486630366000c002835d1b420de2004cdab0dbe0d7400483788daf00d452e46a58dda0ffa330c4c705d5062603b81d91d66015c352818887e309545eb4189808201cc0298eb303ae076423f83f108760da40c48661050617d44c0466186c635fc330469198de30e463d84950d2119861c7847f096e122445c8bc318f60f2c1e0869087e30104039805303b235fc759847f0bde17b4307811507e212dc22a8489071e11fc1b483630aaa1b5c1e084130cc21b646558cbf193a328c63d8cb707b2161c20489ea8db322e4348cc7d0d2231da36bc8b91785194e26386528d4b0f1476e8bd71dba09545e1422384462ed229ac535047d1a6626b83608d2331c41908c728cc332cc6538ca1195e0c8465a44478e9a147453e432188de131c18e84090a42198422386cf0c460c820a7c14f005119ee12b825917ad19465ef825b049633b2327c251048a3162326c02d0d210fa61f48e6083f307e40a78e368c8b0ac43a646179d2a04441c645a38b46185c61283b117f9185e1cc839b180d168e4238c308ae3023c0ca456f87863c1a2a9c90f0aa514a63018f92883f06741688529083d157e00480050135149637c8424892719946d18a3089230b8415144518b2e2bcc317440f87260caa18bc00d062d10366d586df14d50f6e1ec862f15123b0a0fbc205040607dc174437d807e03da1aacab106c10cb62cb8dbf03250c861ae800906f90c1e264861686033a1c18042e78b72155a09dc1a102750af614c874e84cb1e543d6423984b63f82111c25b16c5084601d832c822715c408983ec83d32e7c0f3c24d1709057e12d8bd882a33a74331866f1eae293a09dc10b1d6103961fd8e2a81572db41268b82813331f41268c56809b) (q (ReplayFast.packedGroup 6 0x191e02288d71bb20b8c16c8591054117fe4268929125a238448b89230c0a066c13142199e0226dc10c85fe8b23137414e87671bb20b0c14386eb1e220fd420189bd0f76066c46d850311a625e44e185911321140e323850301ce25d246dc19b11aa25ec4c989c50b23039c3f782f10b211eee416888f10ca1cec44646eb853a01e42ab8f11080a0e0c310cf130dd516460538e708adb15b43ea45718ea6086a2b7c2170f3115b67898570859308c42b6414b89fe236a022c2a309f20b242c881df0ade01140fe814a8adf0b240ef84f90f76164446088950ade155c1e4887b071e210c2b781df1cfe0a7c6c6851f038224340d480f5028600a41b2807b0c4124360fe82e9054a0d947898c4f192a322c646846d091a379a3ddc90d0545052e14f814b038206a43dd490d83be23046c6890c921f0cac3ad490d912a23ee789875a919f20843ce489d9e363f9218fc9ed137208a444e42c989f2137418f828703be07fc0f282c9119d23de3f9893311e706a44cc42c983fe07bc164431f863e13e40ff84d102da22543f98f1318fd23b663f8c890faa0eac641416d8352023e0b68df9011d237e6478c990736324a46cc9a3139608a4442461788aa29f430b48cf923224a442684bf122123067a682a2917708a44bb48ad86563242455c84d123208a449448a584de3c0244cc4d30ab1224e1958c9890f70d446dc8eec90eb3bac74e486986ca1472433c277053d213e1958c928f3b3c4c64c42759b0a09d43ce42b5894e0ad4467821a908f0cac5b9462186562c2462d8c8b191a323c516804b0c41211641984d7914e1cc414f4169830e05a20a7c18d030e05aa0a5c29f04de07040e182e909ee005426b814b029d0ace0c582b3050916460d6859090873c4c64948399f9226a2417ce2d1c7120a633a8715079d208e29d83cc8a131424300481b858a23da40ac81b1e262052277c0c509dd207e48c892d05a6200a284c0c50a111c9e4ae89dd09fe1c9a40accd1049a34da29cc97f0aba14e420c46e98f1a0a121c3c5a9070d01c603884a48b1b3c4c69b42c98592200a193c6e907bd0c9619383250b1a0ec440a458d864a16346a543279efe0c9c6a883931add20760a484149037092412c88199e26337a40bc5fd04963c4c66845fd9e262fda2b9c5f50bf617f42b94815873634fa409c0b9132d20461e48ed08ae32cbc05c8ba08117022c2b84771803202c47bb420d841a0a5c3b847a1830e1e840b5480d8a9e1544231480b865631b2403c92b11520fec492480599860934683412388fe3ada08fcded0246047a401c84d123224841fc892887fb248c45483fd1255049e25381268ffb34e43fe47f987960daa251cd8b0ff20954644411f98ea047c5e7412791ce0d2479284a30505048e093812315e11a9635d85830d4912960d0884480bb36e448983eb07da129402e47e38fc624aa3fecdcf19f51fee7bb82408ff3362c63547f78bf639ea3f9c7f3135a0b5c47e47d79d3e1f5a164c92d12320b2448b47f385a63f32364c3d90d911fc65b0824b17151fb6614824b19d51fae5c3824d174909c613882b303291fa62898c028fcf112470945ad84823d9478e45a386562f1a2bac5750b460ed42d647e3853222a23efc46d1c651f2610187c904091f7624084f91bc91f6e2d4869906d50bde7f1853101b2035417b823c87e30fc43d247d79e520ba20b1c83f02c51f561958c7e8fa313e4101820505be3bda3e7c8cd01ce240a3e6cbc30496315a3e5c4d30ab51e8e16c8ef689a73d944d9444589a611121f8c25307e11c463d18a3888af1c4422b47c983de0ba23e3c77d04811d163be8aa282c7039c3a240bb8176058a3e1c03d0f851c9e4ee88d30e4e26aa196c2f906591f0e01a803916a916361cc8d6a8907120c19d45858b1a161463c858318f91f063ca8220838b07143cc40e58c1603923dcc7b904ae09245f047b999a6092c5fc47ad97a6092c63247a799c6092c60b40e585360392131c2cd04c5116630187a686f311641bc40f98c1603e2108c3b304211eae75287ac8e87112c3d541bf803606fa15ac01b0e8507e629c82b4815b02b40fc40c5836a03123d3c2931edd19f6178891e863b0c7433e47a59786096c63e47a39a3a071c734479f84ae09645fa479d816206523cbcbc70496316a3c5cc9904b62f1a30dc1990c351e1e47d87868f130a047d2878c8f0f3aa44d64785918e039c47e478184061df40fd45ad873a16b46a2477d84060ac4102477b9f4a1e7a3bcc2df0e9a0f3a3bbc29913611dce14b829511b11dc614a88d28edb006438f476985be07ea3b3c76712110e0e11d838304790fbe3c583ee8ecf23dc485817311e5023e04781fa8aeb38242ba8e0d0b451d967898d028ae715cc30040bb81c202ea3b1c1a10cf30b4c33c45ff8bfe08ea15ac2b504791d7e15a8f1c8607182c18140c5818a380a04acf2301ea062c04a878c870b0e1407d475d98da31c463b8c570ef631ca3adcc990eb3093462d42f785ee06523a7c3c50aad1bbe3778e9e8e972f1412d8c888e930424771826c8e8f064427582208e63114414246f38af20a7a36ec6dd03b51bbe38a83e68b2b18242ca45af88fa17244c044d7858216bc26b46dd893a29c22dac49b139d0f9e2da83e68db313cc27684508d1726cc73f461b81ce05822f9c9ad0a8e26aa2d9c29d03c5) (ReplayFast.packedGroup 6 0x3392074c8df19ea02e407488ed86d2337a074c479065633c41c780e902a601e45f248df817200bc23985970cd618ec04d80070c4d1ec679b8be48f2b074c03b477782b2170a258c59705d6199422184b08e971d3479a43838e9a28e41c1467b8cf61d2a26dc5a709b51dce46687730eed05d60ba87b08b1f1e547ef41759da605d217cc60b0b1d05be17c816e8f370a7c3cd82a28d731f0c19845b78d720cc228ec8df0b6e147246dc1dd00ed233e0938a388b8700d47748d98881700d40178ae687cb3b647258a00854f00fc7b541418b860f92097c2a71bad031e0d083fb0aca0a6c4ff4085853618242b283fb09fe02940cf82f3021610bc30884bf0d561abc35386490dce0604380812f07ba021420580c7054e019c034814080e30a6c03848bf877a3af2453c00504ed0b966d783c905c9228623b84791a0d07d6101820503ea0ba2434cc6d18ee31f4430c3b106551ece1cc8a1a8beb0dfc3d9843b0bea3e0a42ac60104e626da30fc02f0c3d211617882ed12dd09de17082048417180413b820a904f242448283fb114508b6289822c87cb1fec14240d787ca035a40dc36b102f1c4c34c85d08fbb3c4c26746e388e61b8a372c6e505a2206a3e8c39516611f066498d4d0a26353a3ddc4f90fa20daa3cfc34b069200344b146dd8dba078a3ccc23919ea092c61b478d88f2372a3afcd0508ba2fba3a1c50307e5036629880d88dcb3fac47e44118dca1c121aacf1319ed036e00282028123036c048841106a91c9e6968bf102b22e6a2a6c4690a991bae58b824d167d15362c1854c84eb00943c68275050918b631f80bc822724c408945c58b0600522dbc3b1073232b22dac16501ed16be78d88a08b230e74680458d9e262fa22b9cb49049a2c6a2b8c32b0c5a02e4267456f8c0614aa28ecca9073e32e2277c54f0b8e172c277401b80361f021c2c5ed0a3905360a683848adb006c3a141b9836206e2088c5310221154e2e685ae86430e6c190453588fa154a295c3fb0b8914762fb875e893f0a1c24f415b8a0e05740ad8b5287472d7c5d883a3175503d607a80f30051141e5f38cfd02b22e3a06cc23f047a03646fd44f18376239a17fc4f10f3e0bfa281c5ef0ae513c6129825104aa2fea13ec27f04fa11862f7894a80c70314031445195ca096c57742f99dfe05aa164c5210a46317a159c855126906f66138d73074635a20d3c3690009028e0de856e808b06f43cc4015849a3192002c04500ee011415981d309f2005417a88a7034e143414e828705f20b0c0fe830d05b21f741fa8e7f0a5e118424087e706ca00142ab84dd0ece134c20189bd0436028c37588db0336140c4c88979133a0b244ea42f99bb20ace0128015008a074c27c82f908a207f42408de3108a1f9c2958f230565114627c8015008a12040e982f902de1fcc777881685f3009424089e300a6211211bc5b7053d00560228015046e0e3414e82f91bb20b6411d80ba85f3011400a8237071a0a7417a84510016376418685350c4108de022838d007e235c07b401588a2225400a804509f20a7c17c823705ba13c405d874d07a6233a278c9e30893059c0b28756846f13e4224401589e20114286802508a2074c27c889501760a7c11b8365002a233c28e83d307aa100c30b44f1808a114427c82e91b823c52228c04503a611440fe821b00a2278c1c684f1053a150c11d862089e301140e9845103fa087410d8187031a01444f1816b09ee141c00d80150bf613e41594451808a13e40e984511b1e08842f88315089323dc224445183fe07bc6ec87870893163441085f3071e1f542248547111a08a44ee4449911e26b411489de871b00447b0431f8656325215ac1f10ae10a46601824b19b5052e0ef82a28287134c6f14095904e2182047c2b5094e11247af4045808a023c0a581a91332235c278802509f211ec151829f03aa114425b8fcf08aa1f9c10e88950f3a20840a18241050a06441b28094829713c40fe816d1b1e23e4543408f808a023c1fa84f908f612ac26e8287063e0b0c0fe88f9097a12dc7e7821d0fce0a4417a861305b20a744c089b70ece16641c68403137a1bac46d819b0a0627744bc89d513222574302814a871b01e43104291912a1e742f982910d5a1c8c44a87270a2e3dc218fcdd9008a023c27c847b050e12dc47b87e70b1a20841c784030ad9023e18f88d709f2011423d84f106ca12f44d784b71f9e386c22a849b0bda387c04781fd043a386414f8895126220f430b83cd07ed023e0d481ff1b1e06fc047431f89f2011418f81fd08f612dc22a8f111cfe11ec4d78fcf043a12dc24d8455112a0ba43ce88210b220f3414f893110d20e3218fc04509f211ec25b84551cfe13e46ec831f112a23dc476431f808a11ec25b84f91f9e26bc6ec8287043a1d1c0f785b50f0e23b42c6831f0adb15b4375462d86561faa267cb35049a2c5221ec43d1e9618b2159c2e905660a7a160c403117d069e17081ff062a069c2f88d8f0442023a159c4cf056608dc160478b9e261e2a18fc54b0a920c7a323c47b0fce12da2ffc5c70b9626022c8cff307a903ae5a4839f168501160228dd905c60b6446b82870b22191c07585fe8dd720b442080e7105a222c447888d1082221c0cc86051f3903ae4268929125a238449588a90c3a066c30285471e1a058449280eb124d))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc33186670cde342c2f484e9098e2c0a180c60f002e00940c48489167a2cec59c8b3f06420d8c59b4217968a185430c8afa81ff03fc1d141bd93462724180898a82f730d4537848b17b905d601881bd0c2a0e6c60e40ff86ba22f43714017866a3a1403c80ff09e612143db847f1df60ce419a889502f6005c03940ff89e6183c24285d1042e16ac7428339066a1134225817503f6007c3e380ff017505d610b87b706720cd423f8313042a02bc039817486473a1403c4313866a3a1403c84f3090a3bec110860f0ba2175c05d83f104de07e210bc4f3040505ee7bd817b06262094076861482f73dec4298549062505c627c8203090a3a0c30785c902e2180410b87b71d6a25040bac1df12320c8c49484f9040607940ba89170b722134454822900f205ec5a78bd50dc62384262883086470b7c0f78322899b367427342f585ea133206bc2f501ad0bae17a82ea88930bd4224408b85ea022a0a0c2f502811efe17a885484e30bd4138420b85ea082a3d9c2f511311b7617a86dc84eb0bd413a414385ea050a284c2f50a111ec617a87fa8f570bd47bb444585ea1112269c2f509a5154e17a85528d170bd4345449585ea12523d4c2f51b091e8e17a87be8f270bd43c9438b85ea0e2a3c8c2f51e391dee17a89808a670bd4299477185ea26ca3b4c2f513091d5e17a8f2c8bb30bd42ec474985ea1d5a396c2f51b59180617a8600832b0bd40ca4417877614d2094c12906fe105a378c7e30de1053600f8e5b0ab205341b04725878a38d2388c2550c2916b617a85ad003e1dc2387cbc917a62bc430f84928de32384495884d12522494454861d03361c922cac5670de236c42ca46f183323df215ac00f0569080616e81ef04011b5e16e815c8d870a6c7f241f18376399c0f8877a856b007c15a4045808a1eaa32cc2f50f9506b624081ad0a6220cc23185c70b9603122fec5fd0409139622184e48bfb0da42fe406b805e01aa327c0431cbd0aee210859f0d521c746fb40c1853203020aec1ef057606340ae461f88e611b465d45af8e5a1e42281c61f107e16ba17ac2f515363b2c53042fb82a601e217ac2fb05ea22521c8cc3f196e32ac6338c9d07220f6a1f7c50307dd14861df8a0a81e33cec07844e397120484574403180621b0c1da839d1ad5132e0ce89ee894731ac251864f04a62bb45e24367960e31b46378c7909c63cca03acbd1157e2f3475d86150cf60fc4092807517a62d3c5db848f08ee148436b8bd506ce2f2c32c84cb03fa2efa36bc3210b1f0d8c5e544cd88c61e3c26685d4835f06bc2c744ef835a13ba2fcc2fd112917d6307871289af100c2fa43858bf20e1216bceef09ad058e16b8162822311f408846838b8e1f6a33bc2930e9103ae43780ea84333c0c10c46618e22239a329c127126118e602183c11c2d189e304860513c1187e0cc819b033a20aa1d1c3a30c3e18541ce8bac8c3f0e6c1da8b5a8c330e6c57b451183c6141e23d815b9272078a0abc15b0a0e2e640ab8bee896718cc0dc411f823e22a2024c2050ed2080a018c6c303790076024803108e23ccc24786b509663d0c00e8f190cde14440cf8849149d185630a8363183630c41b48c3716ca1bc404185970ca6131c2e184210dc518567898c068927012c017861f0366189c2458493033e198c3048f0d0c2917fe12280008bd7012c30c8ec68b7b0a7c0ed45b5879201e42c5ce850aad035e29780d68a0b17dc7948f2089b7141426d45819dfa07ea29cc3c700f10bae24085fe844f051c29c82ba819f033c2da4209965a093458941b7899219dc6e8417b81ce238a0aece250e5d03a6722809d8b063b2203ec043078e3972000cc6905d6337c23c8a07065619ac31d86bd000233d41b28b8d01d2339467785c301721ecc1d283b302a62c846738ced17ca001e01f8d948003000462082eb19be281c3338d0b0cd61af431d86630cde369c195803d00fa33cc2c08b8d19de08243d983a5076631446738ced17ca06bc049858b09ce1b8c221809d02ba33540bd809b000e06dc10382250f461eec440417b8002310405c8227164229cc3878ce0813b281c335863b007a11e404e8e41044e001c0bd458b950216f42118cd5013a02e4590803f0f5211246ca458185d6337c03e8cf30002310450386671a1611e46728bed0cd618ec331866f171a03a40508227164229cc02b8ce085d70da41b18b8d19ea3394677822d8b2e11cc26380830b86198c3718dab1d1901f67898cdf06d20d8c67a8b8d19ca144c330400198d20004679807d045a144c67a8b8d01722c8402a836919be0cac67783b313c62f92116c00119e611b41168cdf140e19ac35e82eb14321ec2175c00119e608b466f8a070cd61af47998b20845b08b41b48cf4845b08b41b18ce5098e0bac5c6422d800233cc2368eb919bd01f60008cf318d21b5c67a8639164206d45418a7f00ee074c6678b8d0a2611b401a8e45186612c4175866b0cce162c2c084c3098a18ec34385eb013608b4341807d04251b5e78988ec8c730194426800119e631a474e86651b46199c685863919ea3bd42218dd48c73069c0f1400198d22e3421e8001164103a60748b8c887b075c03b406b87b2012c313843d00d5124e23684931d3918c6236804b0c3d0006000881881d31b5c672400181d2237c67a80b9000218c431c86d706ce) (ReplayFast.packedGroup 6 0x5ee1c78189008e11bc21885bb07620e6c1da817b00362a7c1b18a35157105ee1d383b10b7611bc2188aa106c628d455d401b808e06242dd846f0862006c0bd820b06c6070a105c43106c63adc2268dff146a2aca0bdc089153202441b5401b8b7611bc0bd8a3b0b7600d476689fb0b2e2bcc218842f00960d1c221801a82f70d8c218817b038728d4520417b824610c401a8a35158205ec5298a1910ea27f2023c089031210c421680471556070c1c78adb076a29341b18123158a2b840418dc706b107ee0418431085a307c0e241c38112011c5558363158a07ec23f8ae11c8a070c33141fb810602240238aab031210c421683590da2188c37c8db3159a380452681c515b5070e6d58d42808f02240c48037008e2b441d581c315c2082c55b81fb1b4a2b32105c0890312070c57083ab085e3cc435a86bb0d821bb40c983ff1412161c0928a8e83f710c4216849b069226fc1bf89ba808f062423a8089008e2adc0fd8acd01222b146f981c081230f841a58091086a1e8a0fdc08903120e7c6d986230d761dac56d404781120624218842d085e2b6c3b583b10d6a1aec36086f903260d042138a09008e05644f18a4c83870eac0e141ed8d8a1b3c1b28d43153907267978a02838710bc0e141c5885a3302044c369011107066a186cd1c7102260e0818901120d9454e8d4303921b52044c1c10112062401b84750662072435f41c181120cac50e4089831207040448a1d071e2a941da839b1476071454f41c98cda11dc6cc41c581a60d9454e80831a861b5431e864d1e5e27ea044c3ab07620e7c0de8acf144e2b2c01b8365157a022452d81fd04b22a52044c4310102022436a863d1dca19340a980071405008e011833e83871a9479841c18312069c12a8a62837f10b421241bd87620edc523418983122b8c1b48aaf06ca28cc56484791b99064e218842f03d906260c48f13155d0626519836315ba08b4564417b891a10c4217804f03662bcc1a341759e262c8a0b8c7611f6e3c5a0aac1a3128d045e002820481ff1e8c38f40319042185200bc03109f2005c2a98204803711cc2ef81b2802f394c27c8031002e00943db860f0a420d8c76981710876060c0c2818701fe1dc42ac833700360a7c1518db9037e05d408b834b069200645518e94822f009414f82a302ea1dc42dc81170b920cb43df84c102aa1fb444a839082ab1b8c44a815482eb070c0e0878f0415006e290817b07da08142e48ef90ee21564012817509b6006c40681c90b3905ee3b88ed30a4200947138127094e3b6c45c81e101be1f341328872822f393c25482f481ff05c40188363002e394c27c87b701fe0cdc012821f0a9e0e3c290860f1da63a142dc81170546080c0d784a10d1905560aa817b09d2131c5bb417b8e3619b47b48b4e822f045c2fd83eb0bee05d40bd80731b820e3402a81151fbe2a8c45c8441117a1b8c5cb8b85172a2e441ed8b6882f70fac0ba8d7d03c21424260820d02f6209c5cb86e31a5105ee393846d0dfa198c3338dab1a1613a46978d21173a064c68c417590e6230c4038c7481ff00c400b860f01fd05c601880170c1e0f1407fc1710f6500c60de838f002e183c6cb8011006213e438981c480633a140de838f00f205ec30780171b2e004400780250f6e16e427c8e530ba2381c77d81890f22169c2d2849b09e6205c01883f3097a0a7c45c8191037e07ec07f4031842e05d401888910c29085e1c7840482f7183c0bd85ab06d217420e2c60f071613e477d417b837a0e3c00b8d970056004419d8e8500f21edc28180250c1e0da43898efb03120e2c3c88489042e30d423686fd0cc619943608da302f6129c3cf8f35038905ee61a8bdd02f628c47628fb90c6107e67b681dc837b0da40de41c5853e22e40af41bd838a06f43db88b90c1e17442eb81f9053e057e0af8615038f092c000415f849a057a0e2c60f0ba2175c0de81f90f6e3a1400b80250b4e010c03c8633062e1ebc1e3807307de071414f88b900de078c40341c59d0a0c5c3078079002e010c3198025078e17442d387af07de0d2c21d818706c61edc0de88b90b4a062424e84bd037e0a7c44a8690837b183c2e885a50b56005c01281891c0e3a140e2849d037a010c1ae41bd838a000c0e284bd038a183c00b80250312126c24e87b70bae3a142e885ab0b4a169c16187130a0608340e3843b126206140c386170e6206fc1e8822f112a06f20e3c1c51afa0d8c3078017004a062424d849d04be17442d584890b72071c3a682230602114411c8b41169a08b45a5423984b60c4c57f41c7838a183c00b80250312127412f84890ba2169c2798a6f0772088a0e2c60f0ba21edc2eb8e850b56005c0128189091216641618efb1c0e1c4c2dc8239066e08340e2864f0e9a1e441e880190806071c1a584a8838f071c45288950f49071601281c5003e1e2437481c30545071607b81c5112a02ea11cc50300f2365c4d189031316233444289cb0fea004414a80e704521e4430a81bd106230d411c852308da0c1a279c49d0e623cd40c283a3880a10ea111c60f0e2616e41018d7d154e088a1aecadf0c661ba2111c35d1cfa19cc33786d30cc606cc21f847708e6088c6bc8d710326359a1aec35d189a096c5de435d88e606cc33586670c76342c27484c716d62ee461e8c47066b02e439a431388e6)) (q (ReplayFast.packedGroup 6 0x20bc00e4023940e007200dc01d0112011c1d983a1159e2b2c01b8ab50036008c56b401b803a011c1d983a11596034c00d4047811205ec00e8a47148a0e645218037147a008c0c98a48806f02440234023803a11ac003803700460cba0c9c01b02f6007452383991486034e29782b6811305ec069801c808f05ec00e80470112034e1d683a5148d022600380891a8636ac35a876f0039022602383f502f60074003842d157a29040c98159084e1be4359404782f6001c00e801b085a011c55e8a41157605641d980d3084e1be435d8e1506322b0456282eb082d011e0bd8007003a00dc00d8d430da21be40de8047011206fc0e0c2eb0c8d06fe00e8007038211ac0bd8ad7038a29220dec0071a8636ac35a817b003a0e3c0de81bf149211ac6e641bf803a0ca40df801a837b0e3c00e832900360ecc0de8ad7037f14d4175836a837b00742358f36832705ec00e8a41075a2aea0bdc17b00f2006c2c5817b80360f244de8431085a26fc02bc4d70bde015a094c3eb08c20fb2044c0891499034e2168abd1482332455c408995b607ec56240578bda04a201dc1490a1d007600e803b1476001c04480571549022600e80888077007401d8089835205ac0a48431085a26fa01dc00708620da41b18089005a034c01d815915b62af44098a6c81a70d8c1b48431148e29345208d430da2188c37c803b01a6070c21184731469034e00d8485085a10bc1c783bf084a290c2dc83770a3e1552044c36300361214216842f011227d45238a411d6a29d46a1838f14861b4431186f906ee109428f8aac81130d8c00d80891d6a015c501408980360e3c1df803b02b22b2c55e85b11961015e0ac803b8862240200ec00700360074769803b00ae006c7698a6480af001c55584311382220c28980b91552015c4fd403b806a006c00e8ed3154a02240028d430daa18f456c8a9303fa023c5328d7f1129007600d801d1da62a6200ec01d0076034c365866d0b2e07b455540d3837a064c528843d13f502261b28a9c80770074554833f0d8a1b3c6a18a9d0d821c3424683651c7e2aaa00eced30035001e00d803b141a001c7698a1c800f034c0448a23003a001c1fa83290076283400d8431085a10bc50d86b50dbe1c1450b8aed10523a7c6dc89e681a700740e14089803600ec50683c3003a10b475f80790056054c23c83310d761be451382e70851007600383a5144d001e5128089145e11c400d803b141a0f2400385351456284c289801d136a0cfa00ec01d13e200ec5068ddd143d0076512801b007628341e480070a6a28ac0448a2f0a7a3ccc00e86b5141e1b040c984a7143d001e2dc8007085a286c35d8525144d001e003801b0a5e034a003c03b141a006c00388111455001e00380d394460e6451340078b7202245178471007628342168dff143e289c19f86c70d821be435a842b0e52054c00389f0811300ec506801b0902022406985c70b9e172c513867f0732288c782852f1bfe0f8c50f82f50eae03145158a0f08d606f46db83651441034e044801b090200ec50683c9144e0e6476f8a228113006c240808901a600ec506801b07923b7a069c0890076283400d8f0507c2287c21685b91d0a289c003842513e2034c37a40898036120401d8a0d079210b45118a1b0d6a1b7c3828629142d00ee00d8431085a02241c7817b143a00ec0e48a2f06ca28840df8a250776288c65886e10c461b3c35d8357087e0cc20dfc1c9145e05ec50e8089071e289c070801b07ea0f3c29782110d761be40df85b91cfd07260bd8a1d007602241c7801b085e0ccc35a86bb0dbe1bb46588a23077628942008089071e05ec50e803b066610b451386bb0df2039c213418988d60cc20bdc089071e006c1df8a2319621b8436783631442354c1b48a2e8113006c044894114550226513817b143e062450e83b30111062600d84311d6a27c41b48363068628bc51086c50d9e354a0bdc17b144e006c0e1839d0766288c50e852f07c22454392417b944a289c1d481c28113008c70a401b8036289c00d81c9141a0224517817b03120ed458c83631441072600d81c914460224517818911fe289a0e4c01b02f60f040218089145e062421683631442289c6a985bb0da21be4126842b142e054c773417b803628740c4801b144e0ec401e818908ea006c0448a2f144e16dc6d440d38d82064a023cad31aa5006e0c4804708de034c00d80371b060cc435d86f91b522b2c069801b031205ec02341c3886226ea0bdc03708de0cc435d86f91b521ad46d38259049a2a5453c874d0c8a0a9476b8a5a8037062412d8189008e034c0bd81c306c62af46d486fb0e561be438b85bb039229041e0812300362b0455d877f0a9907260bd80d3008e06240e48ab91b661b8437b8da9157907261b181c38312011c0e1817b153a034c0238089031210c42178aa50b7636a437c8717090e295c55385f513d20dfc4f241c3953e23fc552417b81a60624023843106b61b4437c8da9154a10c41ad86d10df236a43118db3159610c41ad86d50c7a00d412d8ee5148e054c31c40d3808e0624218817b01a636d45528363157a11bc6e141bd886210bc46e40d3838605ec1c78189008e11bc55281bd006e360c56580d3039200dc6e6832f157a1ad404886c103262ad20e1c1890a96011c0c4846f02f610c41b18a351579) (q (ReplayFast.packedGroup 6 0x443a2802b0122017a0d7c557078617b418687d7154e1fe202fc7e71ce6155c1c787710aaa180415c8ddf080e017a048c0f50b6a045c3f38e731e2200fc04882a2822f081410180f5007e003c742870705be17242e680790546153c2a881af0ef6024405840f583a200fc08b81db01320044007877d04761f1c0dd80f483a300fc08b81e303b612740068e730025045e00680430fc6203a04cc099007e07a204cc4dd09f200fc0f18d7f103d017e18f8f1318b6323c20886fc80270c4c04c400d801a017c021800f000a045c00981d10f9207cc2a9838a83e7017c01f88c083a3003444a40f588b61e02006c05f0086045c185830d0876017c0218013001a01e40028707053a100c4e686f080bf35fc455803f03c6076c24e862b007e078c00681db0376003c1a087e11129003601f800d00be03d40ed8d7f03c612740e883910c56004c3e440f58086001414f88d700f20b941c780111bb20b6411d82fd007e010c01582030f1a0dac77b82070366199c34385710455036e021800480bf22ac1508d7e8027010c06d805f0086036c00988aa81b7229c18740138026003c00680f5007e010c0088393053a045c06d800505ba05940b3821f06d6011c0dd81f306c237ac6dd8285046e1d1c2f8843a872700fc0ed81bb061e225202fc8ab007e010c1cd805f040a045c283405f807e16f41cd80430726087c101816702ca085402f8194873700fc7bc4393807e010c002851080bf075474282dd03220ba40b38165032a00fc45581e31172017a1c8c03f03c6076c24e8043001e39cc315838b8c1e206a1c4c3e91e8e30141d78d5686ff0b641718766859b181c72a87d2855b168411882cd05590dde11881c286bb04dc4ca40c5818a15ea1adcef31c3107e60fc807686b311cc25843578bfa094c4a7434f8a6200842ad41d783ae12e21a4c47f06910d2e2428520831306242c186b68693126c25b432f80f20c04175c2eb0f9d0bd644689dd045226aa104c24d18cd07ee2ab82f483d30cbc31541e783ce07a469441e789ba079c3b241e983d21d920f8c5610b3614fc30180d31e7107a626e836303f5079e1b48d2883171d7c22e8590819b1274037c47f096d017e02f818504f212740c887ab1de208fa02fc34700bd01ae63a8c6d081e31ca02fc4eb097a075c04c81e70412057c066849d00be01ac54b834f1142271c688406b82be01bc2538d11138e1194450806b1c02348a02fc4eb097a075c10481e9005a02640f3815f093a11dc12681b30cd61af44e38cc5069e01bc475880508fe3804021818b00be07c443d418b89d612f40eb818503161b741a48fcf0f050d260af80cd008a010c789880483cf082435180b903cd06960d288c904520dea1a3c47d126d0d0e0b2816703290d06229844b096d0cfe03c85fc866337843ab432f929a12f2190c60b0c0e27b218cc07706323aec5c180ab00fa096c5a7431996ea2dec190836917020d8c18c432183a62d9c5b68321169e096c5c18eb514ea0e3c1ed8b7886433b4c055431980062dfc5ba848d16ee2df418c8b4f1da62e0c3d7832116f10c665bd8b7516ee2df412b825b16e22e0c53a853102263bfc5bc841513a109c613887b0862709542ff40f18c76190c0ac80f083c30f446cb4157831a1e8204fc4730b8500261808369065e0c4c53a8eb5071e0d8c01c809f1c4e002204fcb9d1a32348469780c306310026197831314ea3ad41c7836300821c941808473013e2e645c98b95172e2e4420483d90012198c7b4409f865e0c4c53a836308e60c040ab809f0b86344a0abc32f06263ad41c783630602095c125803308e6030c0ab833103c2331c67c833f1db2314c1c68a54867f18ec33585968663170c68b41578602092c242815702b2082c665432f8a7a0c4c12d8300865b00cc18cc15903c10c4e1b48d35060234c423983631a361ddc5cf43078d0a05ea180cb5317de0c045f984731b3208b43358beb0d7a0d8c26a8be886030da42c642f58a961852172c61303560b9421d42eb81da03bc45142e783ba28640f142b785b61062139c0d114d1002e3c1800a84cb02c46f2423996aa092c5c3422386d63814101421f840a085e10182dd1eb508463be82e88417008477741fd805e21aa0f0c40d0c6e3b9207bc03f13c6112407b41c984a61c420d8c31703a105361fb883c829736340a540fb84e609ec0ed4021841614c40d881c90aa211f407d80b104f609cc0a682df05c609041fb838d0042078446140fb8b9e005c0d885311dfe07242a8838901f60b7c120801f1f8d072600b85310ab2053416f8aed0ef106c60a68db905be1d320a6c5cf0362154400b836b05be14c41208537029906c6298801706d63bfc2ac83bb01f606c4790801f05be2a8a0d8c5310ab2005c1b581b10b92173410581c9065a0b7c21a81fc84170b7c76d41fd8ada16b20fdcd251a522e5c1168d1483db0cac58441c98b9a17240d880c504f61114406414d803e0d84225814c838b319c1258bd4800f001c6fa41c3800e19f20dfc0071d5902de00380b6837b001c3814193800e19020c0c007030105ee003870881a7001c38040b18b9a1724300409183c6219c0ef408d871a0902044c2150b01011e02387a903bd011e7bd88b1032a0234058403780a6278a011c3bb13ed00761c98c8080370eec2ab4007803a11e4011801b000e) (ReplayFast.packedGroup 6 0xbb47d986a701a613f444140d99fa20bf417a800d01c217e445c810d0452219406c822f01a225fc3a981ef057e086c18d81b51f663a9c41d40d990ca17e406c810f90823a1436b834281b30bf417a85f9033a0364438830f058222240b0888e81b3067406c410d85fa0bd4070888b12ee068c056811102e6277c742831b01b308c409b82d105120bf42fc820705ea3f442b38fe51cb21aac353826b0d2a1a6c086826903d63a2206ac229051e25dc7e882fd004a1c547d980ad0d56044411e823b0d2a3f0422a845b089a006406a89d3069a1d0a057c22f058e04dc74d869b0d4e0bf47458340815b0bf405680d9063502b62fc82dd1b8a1b5c05680af03723aaa06ccfd105fa0bd42fc81ef011e22ac11481a3052e3ecc35586a90d2a1c740bc8e6712ee043c4ef87750b560b7c2f882c101b2174a087c567052e151c349851b07ea2764187822f0226043c4e9417985fa054c2fc81a7106a1f2209dc1a7050e222c1128895115621e40dd860d02f20bd41a08871106a08044478863063622742a3813b01ce0972112c199109905e6445828705fa17e43068225058a22ac0dd888305ea0d0427e81d50d5e1a9c35486db0d361c7409d823902f204dc4208e85111e151c2d082ab037e16fc2b1856108e60c7470e413b834208bc79a888707f6159409d824f142908e61548e9b03ca0dec44742179d0a06640d38895106a0a1c0ecc31b068202d605a81110596042445d896e8223261c114898e816b219443c821710e102367428199112a0bd40468287034e20d40e981d90dca0ad41bd81e5016a08e2046ce85033222541bf81dd1de613e441a86e5011a154c0888356811b13e441a808d01b50dfe0cc8e85063622540dd88b906fe0c0205ac89509f220d4742831b0b720e2444589a9131e02d40cd80971fca04dc1a986a70d360abc1548e230b3208bc4ec84cd08261e6453a836a871313e4742831b1e26005c3e081590fd2301205ac88b135227044c7819b016a3f9409b86af0d4e1b6c34d85e306dd08e6307801706d62a9c40b85371e2608e21bfc0e706810dee27c820286bb04dc0c041998e7e13ec1ae8dd905c20dfc0cc83891322263c4b688710fb226243db86090ace0dec27e82f102123e6c043898b1ec626321c4cdd905c20dfc0cc8d7f050e1edc1a182cb0fde04244bc897712f618241318f6312e50dfe1bf8dd886bb3fd4080854306b90b2e07382cb016d0dee4bd85e513250d7646987b70a290d0e432888d10e205cc4474341918e2344114882c83d3069c0f4432d85d21e1c2fe432787ee079a190c2db044d06563a98145032903e618186ab0e6603e20dcc00f0371099e13383fc8637241c420822911f90c4e0f38301072e0ebc691430f83de0f9a17cc2f913f227ba182c19f1cad07060d382048317062c18040b1838202c4102417b95ea092c58a417582ea0da41b18b2b16522bac1168b248187030c19640f785be3922025c6490dce1ccc07b8e21009605ea167c07906f60c0210bc137052a06741688109046209ac18285db0bba1a7c10b417b8c0e0bb44cd83df018e15942348a31091a14fc3868da30d82197416786ff0a0205ea172c38d1ef507ee2dc81fa85830b7c397408582fe0212150c1ab18a908ae31a862e8393113c3b940f783420c9c4f7404f801a397200ecc83003a31fa01cc38d01ed00d601a8f27054100d601a8039039234d201cc0350c2a2ed40278d571af2056401c81251af63914335863b06c63b946b3404f806a18546bc83b3065500d601a80191e262a5c6ab4035997e00d400182a0806b35ec01a848f091a31342538d5e806b2ed46bd80350fbe08ac5da80350fbe391433586bd0cc619bc3608d770f2a31340278d5f1bba389c1c48a1b1aad013e0278a73068a081c1fd8ff485433c4c6ab428588e621f213bc21b0fee087213ac343062d057e24c862a81b7057c12a80da84cf201c02b8926816339cc3f38499092e02c2123c4031d4103ae2498c8a805703ac015422b9a66127c0f3421f84e208fa10bc2cb06b907f6306832083e700f40fe41d583421b0a06bc3bb01ad015e201805683a3134c23141af84ea1e220b6c2c107a9058e0a98162829b0c6c2f5411786521ae207ac3131009035e0c880d6800b01dc00289e300aa077428689e3089201440ff84d100ee382c0b64005800a0f1c24140db8c2a0004123815e812302446168c0307323082048c945076635b2018cdd91afe00c4788405f862e003c2594031915221340cf89291256182414382e305c200c4496861d0806151c786892480630b8417180790aae248c47080ef006100ae59987d11669003e006803f008603d4007802b040a080c02f809104ce224c427832b192e1d642dd82730296077c383892c80bf010c006802b01ea017c0078011097a075477987c701b608dc1c7890e81b700ac0088ef30f8e003c021800d04ee099c487405f81b603d4015800d0086004408b8ef300f21f1c13b805f053e398c0a6411781b600ac00780111de61f1c1c7800d0086243a06dc0f500560814101800d0086003c01f80910f3a01e41c788ad063e160c49581df04e6243a048c0f5005600fc13b88c100bf081402182168057036c07a400f81ea010c00285b51e2200ac2fb8205022e155c1e1800f0fae3c843fc402b81ea08141018043001a045c0d785570786)))) (q (q (ReplayFast.packedGroup 6 0x6c2d485d500421edc11b4023871a0eec7a2843501ae008c1f180c108661e5450c8d7f0076155c03b85a90baa00847f388b9065d030605881a71afe236c2198ebb00ee367c27780c103fe128434540c1871e069c0a1864b1172011440540b7888a0d8203fc5851255007600e87d48097030405b807f0096083416740c180fe35fa05bc9dd11a20a644ee804b00fe23447c08e8513be079c20280c11bb626a416980b68183012c4688f8100fe079c2028e8513be277416180b71afe26a205bc1a907ae012c4e5854511a201fc3ff80450606068434e89ff01f21a9c35484ab0bc225dc6de871d0a52347408c88e7083a06d44ec835f02921ea44e08127119e13d406e895b0cc206540dd833900ee0d9a03fc9dd016e277c301804b1396152403f82c3050e200402280c105c20b7446889a9131e03b47c081a103aa168439c85af0d3a1d8c35385630ac205dc233869b036e0aba060c04b016e155c4ef89dd139615240228907084632e205bc9dd0096272c2a4807f0586069c14380451d0a241c07782e313523f44181841f033a1abc4ec86db0bea154c00b888b10ee0dac4e08353014e17041b6836f0926179c17c407f80fe241c46880b701aa26a408180c113bd040e0d385d68183068402589cb0a960b4c06040d58096272c46880ed00fe241c74289df1116067c02589cb13ba11644bb829d1251030602589cb008a37a474289d913be107416640b7809601fc2c5890680ff01fc1688dd9135101fe02589cb01de054c19f404b93ba01140258907018226a403f89df041a132c35788d10c1e067405b89d902720bb400b888b020603544e080a70302042c08484f906d6274c4bb8633062e24c434c8494820727740258907018226a4468840302fe274a06ac9dd008a012c48380c1135201fc4ef820d09961abc31f88d1033a02dc4ec81391fa20bb440089c1014e1d440aa818100d2025c08d811d0216013c27c89d30e32100c2738c2880ff03044d4804b120e06744ee80b713b2011421082d50a8e0b32025c88b13ba03044d488d10342011410689ef0d5e18fc02587511381012e022880113ba03044d488d1041a06844f786af016e27640a98fd105da01a4033804b023a27040538155030201fc09e8a8a80972344022880113ba03044d48e8513be083402589d31ece17bc0d089ef0d5e1b6c0d48fd105da1ffc4e08381014e055405a85af020604241238977067a129c478814102ae256a025c1a1009627ba060c0d5016f030408889df016e20e40874111822213e4347411180ae274c161811113be1edc00b88d1021626a402289dd041a3f441fd80c703aa16bc29e86ab01c23ebc1e941118586043e44580c1016e015c08789d28183222c4e080a700ae274c0228e850352277c46889dd033e180c1fd8de90586043c16d898f0a8e030414c82ef1e1a14ac39b80b50c59043e4ee860311a2067c4008045135208344a8804b8d561ac402540b7816e241a05ac0e1023602d2086c7af1955041e0228c8481cb121410540d581aa1edc4ef40d593b2184c06a8315120d03564ee861b11a102de3db89df13ba06ac309843b07ea24a44688d7f0e760a744bb40b5816605ac0998180815f01141f84013834e011400940ad84a2095c180408f88ee0a12043c0450175013e08281070c49011602280af009e25bc17a8567015a18244228879112a0d040cf81091f36236404380af009e0d0445c88951d0a043405a831a810f18243f28879135a17cc0b9898703de023c4d084fd010e269458e8403134e044c0b186d711f902360f782dd028e37141138168809f02bc0228895115606ec04680d5130e0bbc1a08e85135a0bd405689a109fa1f9443c8087134a3cd43a68db90806236402780ed03f502360578895115606ec0228879063603944c38341021e1b943c2820d016e042c4d28f3500be0cb40468f7a821f3bcc25580af063601140728879033602b417a8609115622540dd8341021e13c44d281db00ca08343a0410f815e01144c388ab112a06ec43c82870596042c4d28f3507061db412040e5815e225445581bb03de087413b8e671f4e08d406cc1a70f8d03560f78f55057d02be0cc8030815b01144d481991251011602280ad0bf20bf445580d50376011411482f501b2277c0578f3513a6227c1fd8340815f0bf417a8297008a068c11480d913be04441628fe50d4e1a6c2fc88ab01aa06ec15a822f0e9a02bc39e82ab120e27640f2881d0a0a087206cc2fd008a04442fc88ab01aa06ec11482f5052e3f44742831b068204dc073817f1cb2274c05c8f35025a1d341fa8db881ab011411481a305fa0bd414b88ab0bf2081c4bb80d902220b1411881731fca277c35586a71d0a085c34a869b06363a8c7e08e8901aa3d740f2808f19890366056804585fa0bd414b8fd10bf20364072810d111e0b4c02286d7061e0c6c44482bb1f6501160728045034e1df2022c2fd05ea036438a85f911560a5c072810d111e21942b380450602043c7a082dd06360674077869311b20fd41e8410f86b60b947f1410d9d320b7c2d58183031a057471d82f70ba5039617e82f501b20a5c1a18e8503b1036617e88ab0bf206ec09d8e6709e2076c0f7888700ca21c416280e50681011600682fd115617e445c810d01b208a42cc85f710ca0114068810f05fa0bd42b382291fa2) (q (ReplayFast.packedGroup 6 0x198c337832b03be0c7c584806b187500a6012850d0162069c1e58877071e038429e8287145a0114016802906661afc336804716163a7464d4047879602c40d38877071e038429e8287008e124c18f404787960e3c0f64029992a03ac5844025834e08140b381650406235c2c580f3079602c414f849106d6024c02480468037006c001806116fd006e01480250162006c5bf40618052009400d825316de389c18c4025890a0da40124029890a0da41e28025840a0d3c1258b6c803712ac769801b03c6047a00dc369040a0cdc1df8ed3090a3c4400b801b029e3c8c287802900e601843cd401b8406084417481f503ee1f2409a82b9012202640c281870872037c012876900c6006a04cc43b053e17bc0d7409584b602543ce403786c600dc5c1409587e2069c0168615170632e40ac809f06c6329203ec32b071e0a9a017c2490001003e017853d001e02ac03e8b7310c22df2007c02f049a00b4239800f00fa14e40a985c300bb0d8c62e400f805e0954007880f005a165c3338d0b04b214f4789875b18fe210c2438c4f04e6077c248805e801f00bc12a853d001e3b74407400f9dba3bcc00788bf0a3a0cac3ad803d81a20362017c02d005e16d43ce8363006f32941168cb8805f102c016847315ce2e0c0d9866b0d7a2b0c3948b72805b00bc02e8037079232fc0168b0f04b200e46434037806e025465f4037805a2c3c02e803f1cba0822017c02d161e32cc0178c97006e389c64e4037996600bc64b805d021a0cf40168b0f00ba0dcc01e803707d900f665983d9005a2c3c0178c97000632ec01e8cbf0b06275201eccb3005e026464b402f805e32fc0168b0f00ba3b042078caa805f00f40168b0f075600bc61f825518f6049465d848f031100be02e802d161e372412a8c7a805b00b40178cbb015a32cc04a8cbf0b06122c22b8c9d094e30fa04ac099012902b604a80ad06c6328a056c02d00ba02541e38b810c3e0bec2e140999da60172016c0950956012c02e8edd196611fc28b87210d2a2e040168e011956048c1c780cd069230fc64e812904560f6c1ec86c911ea275202ec05d012901ae5428a4e80bb2f5412d8257038a32fc0728c8680b31d2c6dc405580aa0114636405582ea014e00181f8801723140054035806a2d32019c03301e1004e1498594800b014c009865b06d203e427b8005034e02ba029c013034e014c27c883305fd014e00981a700a6026472e405389ee03e4009801900fa0f24002c019034e00140ad88c3018221a2009c013003210cc21a81a709ba02c402980ad18aa002402a4053803210cc0d383c900a6376c02c8e851b5d01660228481034e281432c852d0e5e24cc251405380a6006202ac1e31005014e2e78260803303e4029847b0032069c0f4815f03ae000c13f80451172203a029c0530032069c02a8d890072036a02ac053034e078c49580450b09014e07c84f90032069c73f852f06d20d94022820d0eb900660298019047e11547f181a71afe18ac02a81dd125622ac2c2405580a6006411f8455034e3f8c3158d7f089a08ec02a815b00b207346e280ec80ab069c02a89e3015d00660d38019071a144200cc06b0032014c0e7845303961c5406280d10a86232c02e81a7035a0c4c1e880d680d70da41c6805300d603f40d381da80d7069c0298715008a01aa07ecf11119503b60d381e300be03b207cc1a71afd03b645583f080a7069c07c8f0909da014c0768185035a0a0a07cc83301db3c440d3836906ca194c22383cd064a035a06ec3f700f207240f340d78ee60c9a06ac00f01f9031611d823d0032297a060c82507ea24a4439892b0546230c3048919045203041598e85106e039c7d0817f06020424428805f1cc6212a060c1a1057a144c33c40b79e261e5a04acf13192d009601281d0812300941f74077804a1ba2039c02505ad014e01286d8809300943c94029804a051200dc0250051002e177835c80130124039805300ee00240e9800b1e22009400d8485002e0b5a024c0090082006a004c00b1e22083400581e70012011463b8c6d074a202a004ced30011006e0d3801b004700e4102401b80ee069c0058f1100360124048843b0bde008c0c8814f040a069c14f82111fcd008e03b81d3050e14f411081c10aae099414f838f089a09c47f38f351e46140c0114091834e01dc00d81d3050e3c4429e8197030e06a411081c10aae0a7c108838f1e6a008e01188ad0b46213c4238159104d012603b800b0036183c21d818700ee074c11081a71b820dac10184d90091006e0d38f110bf617c4102843b1c36061414f8fe700420842005cebb01820dac2da8ebb0f863aec05880c110ee006c102838d0406295455384070122002c37e866b0d7a025479e8116812b3cf433586fb0cc61b7c04a870517b62e1c6608cd8812b35045fe8cc117450246048832b0521008e032809510fe3f5c2b7885c8017002c03b81d30036030475d838d1b82008c1b5840508661edc06286f3016d031674f8aa3046d008e3db85510a9e002c06084331d76370414f82050b92088c22985771d260122005c0c1086602c475d80771b82236c6bf8023071e100c2a780d51172202c0058683018a180206ac0770c961eea011c0b100ee0b9c6bf8e8500363aec106830103160694405401b871a0eec7a280c1086602c403b802303ba) (ReplayFast.packedGroup 6 0x5c0028744802f00e4009c0450f150046032805504a2091466840078062213400381a9125622a448c89290c221ab439186af0db618fc35586490d4e08a414d81a10c1a0bb4004892d11e6245c00f892109fa374c78b8751002206fc0418069016a15fc2b2814d020a04aa003c8e10012001c49588a9123224a414d801315222482009c92911522464114892b0c221abc00984e109be1ed436d863f05361834176850b002e099c02481f1003e248405980971cd5005e354871d0d4e0bb42cf80170a35004e48c82d51005002e009873f0015004e4a4804b002608a442c401390b2009c004801311660a5402584a50d5e1b6c4af895307f227cc6e984e10b85009e0048fcb058a23cc4a1401391660a5402584a50012009c42f87c512d6004c4b040278012257c459817f0c36195c4aa895900ae255a005c9430016002448888b7116a35fc14e8173115d002e0058009000d002e4a1800b12ce180c013400b9222250c01b885f033e235c4778d7f026e0a7449f8109055a002c35040378c0a250c013c91111ae35fc143829d0a8e05cc42b88e5033e039c30d82631e1a24f44aa80571275008e3fe800f05fd004627e8d9a800702c423f800312fa3bcc011802708fe00dc04382410e9a00440f04037834e009c3be80868047008c058802708fe069c25e8203040a01bc7798009006e1dec15c833100760ba414e823d010d00de18681a7086e021c0b78210804f03340118ef3007a3b74037849900863b4c01380770c66011c02281a7005a0a2c2dd8036804f3c4414f402388fe000c4be400f808a0014011800e8027004c548402184962c6a00fc8a912420c1442640178afa034a009c0a709fa183411481a305da1abc35386ad0c7e1b6c391875106e21464033848d09c2137c73684b50b361c3406986c10ad20d12004ce8309f2005c3db8e850026002403c8021008a007a010c0130012183c3db82a3053e009c21a8405046e00842e88efb0b560e140c783830b5a0e3407f8f96804f004c3db829f004e03dc02c40279d0a0024191804507ee0bac5e7401380123a1403c87b7009e22e403080170026002430788e7080a009c010827c80c31edc02780090ee5004e009804f80123a1419740138026183c15088b8802700243078013030a04641d1401380260a0401080090bea21b474280170f6e233c20280dc802715e40098009080a3c4446183268027004c188820c8027183c15081bb00123a1402783010026216c07788e8809f0024191401384f61f32004c0170f6e00241068045101d002600980250f6e005c00482a3008a02c40ef801f853e09bc05b40138c1e005c009801f09f2206a009c017009e0014009404f802e183c74284f90c66206a013c5d1070e15d2009c60f0bea3bec1e9853302d9001e46a800700260a544d640138f7a001e013801313c20a7c00383fb13ae223c0258027135a0fd4498833d00c1009e7a78006802735fc447804b135a001c0098175023a011c4858e4d1389004e0098933004e039c035402780ca0154194830100720d52009c38d00260c041be89e30352051c3a4401381c2039c48581a91c21001e00389930e7e004a003c0270026001c447819f00c625ec34b804e80c70a74496404f92f608c447a89e08027001c447804b008a004a013c007111e012c0228d7f002726b43068048800f223c4968013014a013c4d6806313b6001c4c9813f1afe223c0cf829d12f60ddc4f0400780c6276c4968013009e26b444780a5009613fc179819f000e0a744bd89e10c4e159c084828d0d0206f40c98dd70b3204e40f282b71215001e03189db0026013c4d68613111e0294179819f03ce009c485832f01ce04e420180070216275a031c92d0026013c4d6861300c6264c03681e7004e242c19780e706020ef474f406d911e067c025829d12f62784313828d0d02375c0f286ee80c724b4009804f135a223c052804b09fe0bcc0cf8d7f053a25ec4f086270ace08c414681c30d0204bc0de404f8096223c00984bf033e011427f889709921d843538dbd0a4e090c2478467014a1abc31f80bd010206d435486ab0c1a019c034880913c2018c146808512f6293c4eb86730ce2015c79a8625009e197c4ed822f01c604f41ba80ca80c7223c0cf804b0c1a1d8435589e1051a25ec022801309fe1a9c6de8527036a202404289d711ce1ccc17e882102a2164a009c9e10096004c4d6804500e2018c035c0471215018e0a9888f0096004c4d687610d5e195435586490c1a01a43f98fa1113605fc0828097029a01860b889c48027257c4478067125a067c404804b008a184c0d5810112f6315402389e10c4e0bc42b38109034e242c01680e700260a347858677095a12bc28581bd0a823d2460740479d0a278446b8e85008e26b2024c1a106121aac324817d017d011e74281fd009201140d4804b111e068414d83090d5a1c8c3538dbd0d5e1b6c31f86ab0d2a1b9c176815310122714053875102e2117c6e9851902aa01a4033833d095e12b426383e5016a020c10780471eba275c0a6826d020a25ec7c3806c80933a1446a404785360fec08580c707ba1d540364029802e1d3a012c02500f20f2c0238dc9145a00a456a80b1034e21dc1e1838f008a0cac0d986630dbe323c62d8ec307ae0d42023c0b107960e3c012850d145a01140d388770366))) (q (ReplayFast.packedGroup 5 0x11b40d38011000209340098b111cee106c01a8b471c8a144c06486630cce199410180090d12342c6d18bed16823bdc152823304be3bb451886ea8027002c070846d050e000412684930f5e010c0128017000a12ac0ef8009112a21ec64f4001834e005c0058025002600440008005009a39dc2b980e9163d00260d38203042a028c2ec80090f91004e0d38017001600943d780451d3a19a43858011000212ac01682c918c2317c2e283951d02318a005c0050956069c1018f4d03ca005c0d3800b0496001400b8027069614f425581df008a12ac0d38287000a21ec387400b80160bcc0028d7d0dfa199c685866b0c7612ac0ef81b5002200bc00f801b160a2ba46ea80131d92130c26282130b1215fc183402f800a35f437e86651b4619ac31d8011005e00cc7eb812109c60cd4674403380222f8c018c51309ca3bd2017cc6116da2f046318121075200ca013c46d034e004400280270f32194453780bb0c2a027451b40178052001400781f30dfa19ac35e801700433c4c010401788da1ca40078011002d00a600781a7005200146be86fd0cce342c00880270f3202ec30a8513049a2d441ac854709cd008e0088f1301e90086008800502f5007e00880051601007600880050261006e008800500422be200cc01104b200ba008c0070022000c00281e3038200640088003000a078c2d981df061a0c2c16c82188033001c0088003000a15aa009c0a50152026a008c013034e00441024013800e004400281e300260064102401387ea02c40114011803a004400d897f011a004a00ec011003625fc158801d00260c8414f401d8022006c7e1855d0cea003c002801f0dba059c00e401f808a12ec03f401d8022006c2ae8455000a06c40ed401b800e004400d8025001e034401e882301a9006e008801302ce001407d800f0032076c08a82790372022c101401380be004600980b10022006c0038531000a077c16c8ece803702c4002814a8023004c058800503c6001a002c005003e006c012801d1da601f4008401d808a006c00f803f1cba0f2c1c7800f1d820094002880b04a2007200fc0051fde01147898005178e095c63f401b8036003c00c80050409006e00280450cf5005600a8cbc800b00e4002801f01ca01141b4802d00362d3c5e8822d0b1d006e0208e35071e29d4125801b18be318c061805c803f00141b48003011e007c61a80bb0f32144c0138615049a2d446cc83590cce151c79f402784b6071a00fc005003e0da41c687c7089a14ec1e8833a803f011400f80051e4e01441c6809500ea113421a821e803f014c0024017808a1e5a002c0050072011405b4005871a) (q (ReplayFast.packedGroup 3 0xde200ac0110fd5004e789801119b609346aa400b80120044005800100223c4c148400b81621882004c0030016010c00281df034e00242d9830b019e1ea446b82d9040618cc044872c8013000c0058025008600140ef80090002000c44a80110029002e0d380010006006c00887ad0026002a00dc01115f9004e001801d002202841b187a6801700443f840018002002c0128045002d002e005800180523c440e080050022000400980250fba00940088e9d0cd61af479980450eb5005e00888fa80270004005c1a7004200140f986fd0cca368c33586bd00223ccc3cb80310abd000600587af0086009400284ab03be) (ReplayFast.packedGroup 2 0x1c002800103c6000c0ed83470045000600880010012002c00180b11029002e00887b9020e009400c4009801600240078025002e003400880050026133c195838f1d7a00aa009c009034e002c01280170002004c006878d000a28b40d9866b0c7600447898015017219344e38cd709361c7c02d827500f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20570 : (runProg 6 (evenMask 217) (s20570,get4 s20570 0) p20570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h22 h26 h36 h70 h76 h82 h86 h88 h90 h100 h102 h104 h110 h112 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s20570 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4579 u36 36) u100 100) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z6014 u110 110),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R (R Z2264 u36 36) u48 48),(R Z7133 u110 110),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u1 Z200 1),(R Z4858 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1390,Z6446,Z1390,Z1390⟩,⟨(R u113 Z2572 113),(R Z7516 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3539⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z5149 u36 36) u100 100) u103 103),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1627,Z6747,Z1627,Z1627⟩,⟨(R u63 Z2820 63),Z7646,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3765⟩,⟨⟨(R u15 Z741 15),(R Z5640 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2112,(R (R Z6957 u70 70) u88 88),Z2112,Z2112⟩,Z3080,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4732 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1180 u88 88),(R Z6071 u70 70),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2358,Z7160,Z2358,Z2358⟩,Z3323⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4910 u76 76),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z6551,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2633 113),(R Z7541 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3595⟩,⟨⟨Z580,(R (R (R (R Z5269 u20 20) u36 36) u100 100) u103 103),Z580,Z580⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6817,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2920 49),Z7676,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3828⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5709 u36 36) u100 100) u103 103),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2145,(R Z6982 u70 70),Z2145,Z2145⟩,(R u63 Z3128 63),Z4140⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4758 u36 36) u72 72) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1286 u90 90),Z6139,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2511 49),Z7331,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3403⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1499,Z6619,Z1499,Z1499⟩,⟨Z2700,Z7567,Z2700,Z2700⟩,Z3642⟩,⟨⟨Z643,Z5442,Z643,Z643⟩,⟨(R Z1787 u36 36),Z6862,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u26 Z2969 26),(R Z7755 u110 110),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3874⟩,⟨⟨Z951,(R (R (R (R Z5765 u36 36) u100 100) u103 103) u120 120),Z951,Z951⟩,⟨Z2171,(R Z7082 u88 88),Z2171,Z2171⟩,Z3200,Z4344⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4812 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1349,(R Z6354 u88 88),Z1349,Z1349⟩,⟨(R u113 Z2538 113),(R Z7496 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3472⟩,⟨⟨Z459,(R (R (R Z5063 u20 20) u36 36) u100 100),Z459,Z459⟩,⟨(R u86 Z1540 86),Z6703,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2764,Z7604,Z2764,Z2764⟩,Z3701⟩,⟨⟨Z694,(R (R Z5486 u103 103) u124 124),Z694,Z694⟩,⟨(R Z1923 u103 103),(R Z6898 u70 70),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u63 Z3019 63),Z7807,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R Z1020 u82 82),(R (R (R Z5788 u36 36) u100 100) u124 124),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2217,Z7104,Z2217,Z2217⟩,(R u63 Z3237 63),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4587 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1130,Z6023,Z1130,Z1130⟩,⟨Z2300,Z7137,Z2300,Z2300⟩,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4863 u36 36) u72 72) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1395 26),Z6470,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2594,(R Z7521 u88 88),Z2594,Z2594⟩,Z3553⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1631,(R Z6796 u88 88),Z1631,Z1631⟩,⟨(R (R Z2855 u103 103) u120 120),Z7652,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3773⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5664 u36 36) u100 100) u103 103),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2133,(R Z6966 u70 70),Z2133,Z2133⟩,Z3088,(R (R (R Z4082 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4739 u72 72) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1202,(R Z6090 u70 70),Z1202,Z1202⟩,⟨(R Z2371 u48 48),Z7165,(R Z2371 u48 48),(R Z2371 u48 48)⟩,Z3327⟩,⟨⟨(R u15 Z314 15),(R (R (R (R Z4927 u20 20) u36 36) u76 76) u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1468,Z6559,Z1468,Z1468⟩,⟨Z2645,(R (R Z7553 u88 88) u110 110),Z2645,Z2645⟩,Z3615⟩,⟨⟨Z586,(R (R (R (R Z5274 u20 20) u36 36) u100 100) u120 120),Z586,Z586⟩,⟨Z1712,(R Z6825 u110 110),Z1712,Z1712⟩,⟨(R u49 Z2932 49),Z7680,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3847⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R (R Z5714 u36 36) u100 100) u120 120),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2149,(R Z7015 u70 70),Z2149,Z2149⟩,(R u127 Z3153 127),(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4767 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z6159,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R u113 Z2525 113),Z7376,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3434⟩,⟨⟨(R u1 Z426 1),(R Z5005 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1504,Z6627,Z1504,Z1504⟩,⟨(R u49 Z2707 49),Z7573,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3649⟩,⟨⟨(R u79 Z648 79),(R (R Z5454 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6877,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u26 Z2981 26),Z7761,(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3879⟩,⟨⟨Z962,(R (R Z5769 u36 36) u100 100),Z962,Z962⟩,⟨Z2178,(R Z7086 u88 88),Z2178,Z2178⟩,Z3210,Z4428⟩⟩,⟨⟨⟨Z152,(R Z4832 u72 72),Z152,Z152⟩,⟨Z1363,(R Z6370 u88 88),Z1363,Z1363⟩,⟨(R u49 Z2543 49),(R Z7500 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3493⟩,⟨⟨Z472,(R (R Z5092 u36 36) u100 100),Z472,Z472⟩,⟨(R Z1549 u90 90),(R Z6718 u70 70),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7623 u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3722⟩,⟨⟨(R Z718 u70 70),(R Z5507 u120 120),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6920 u70 70),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u63 Z3030 63),(R Z7833 u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4006 u72 72)⟩,⟨⟨Z1038,(R Z5827 u103 103),Z1038,Z1038⟩,⟨Z2235,Z7108,Z2235,Z2235⟩,(R u63 Z3242 63),(R Z4522 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4648 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1154,(R (R Z6046 u70 70) u88 88),Z1154,Z1154⟩,⟨Z2339,Z7146,Z2339,Z2339⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z4886 u72 72) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1401,Z6490,Z1401,Z1401⟩,⟨(R u49 Z2608 49),(R Z7526 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3572⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5212 u20 20) u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1654 u88 88),(R Z6805 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2870,Z7659,Z2870,Z2870⟩,Z3800⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2137,(R Z6973 u70 70),Z2137,Z2137⟩,Z3094,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1236 26),(R Z6098 u70 70),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7169 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3353⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4954 u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1478,Z6570,Z1478,Z1478⟩,⟨(R Z2669 u20 20),(R Z7558 u88 88),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3619⟩,⟨⟨Z591,(R (R Z5296 u20 20) u124 124),Z591,Z591⟩,⟨(R Z1736 u36 36),Z6842,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2947 113),(R Z7684 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5736 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2153,(R (R Z7033 u70 70) u110 110),Z2153,Z2153⟩,(R u127 Z3164 127),Z4188⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4778 u20 20) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z6255,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u113 Z2529 113),Z7422,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3452⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5018 u36 36) u76 76) u100 100) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1512 26),Z6683,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2733 113),Z7578,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3666⟩,⟨⟨(R u79 Z660 79),Z5463,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1817 u103 103),(R Z6888 u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z3008,(R Z7765 u110 110),Z3008,Z3008⟩,Z3883⟩,⟨⟨Z969,(R (R Z5774 u36 36) u100 100),Z969,Z969⟩,⟨(R Z2185 u110 110),(R (R Z7091 u88 88) u110 110),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R Z3224 u110 110),(R Z4460 u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R (R Z4839 u36 36) u72 72) u100 100),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1370,(R Z6398 u88 88),Z1370,Z1370⟩,⟨(R u49 Z2547 49),(R Z7504 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3500⟩,⟨⟨Z481,Z5101,Z481,Z481⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6734 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7630,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3735⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z5606 u124 124),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R Z2002 u40 40),(R (R Z6948 u70 70) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3056 127),Z7842,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4026 u72 72)⟩,⟨⟨(R u86 Z1052 86),(R Z5955 u70 70),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2240 u111 111),Z7115,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u127 Z3250 127),(R (R (R Z4558 u36 36) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4676,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1174,(R Z6054 u70 70),Z1174,Z1174⟩,⟨(R (R Z2345 u110 110) u111 111),Z7150,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3319⟩,⟨⟨Z258,(R (R (R Z4901 u72 72) u120 120) u124 124),Z258,Z258⟩,⟨(R u26 Z1410 26),Z6535,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2622 113),(R Z7530 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3579⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5258 u20 20) u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6812,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2883 u40 40),Z7665,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3816⟩,⟨⟨(R u15 Z759 15),(R Z5691 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2141,(R (R Z6978 u70 70) u110 110),Z2141,Z2141⟩,Z3124,(R (R Z4115 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4753 u72 72),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1280,Z6130,Z1280,Z1280⟩,⟨(R u112 (R u104 Z2500 104) 112),(R Z7308 u88 88),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,Z3375⟩,⟨⟨Z365,(R Z4980 u76 76),Z365,Z365⟩,⟨Z1482,Z6607,Z1482,Z1482⟩,⟨(R (R Z2695 u120 120) u124 124),(R (R Z7563 u88 88) u110 110),(R (R Z2695 u120 120) u124 124),(R (R Z2695 u120 120) u124 124)⟩,Z3635⟩,⟨⟨(R u15 Z622 15),Z5436,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1757 102),Z6850,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2956 113),Z7726,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3864⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z5752 u124 124),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2164,Z7060,Z2164,Z2164⟩,Z3177,(R (R Z4246 u20 20) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4803 u36 36) u72 72) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 (R u18 Z1306 18) 26),Z6314,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u113 Z2533 113),(R Z7490 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3460⟩,⟨⟨(R u65 Z449 65),(R (R Z5040 u76 76) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1528 86),(R Z6694 u110 110),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2745 113),(R Z7593 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3684⟩,⟨⟨Z689,(R (R Z5468 u36 36) u100 100),Z689,Z689⟩,⟨(R Z1893 u38 38),(R Z6893 u70 70),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z3015 u90 90) u124 124),Z7775,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,Z3931⟩,⟨⟨Z1016,(R (R (R Z5780 u36 36) u100 100) u120 120),Z1016,Z1016⟩,⟨Z2191,Z7095,Z2191,Z2191⟩,(R Z3229 u110 110),(R (R Z4475 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z4849 u36 36) u72 72) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1381,(R Z6435 u110 110),Z1381,Z1381⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7509 u88 88),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3519⟩,⟨⟨(R Z507 u76 76),(R Z5135 u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6743,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z7635,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3746⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2105,(R (R Z6953 u70 70) u88 88),Z2105,Z2105⟩,⟨(R u127 Z3063 127),(R Z7851 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4046 u72 72)⟩,⟨⟨Z1063,Z5990,Z1063,Z1063⟩,⟨Z2246,Z7125,Z2246,Z2246⟩,(R u127 Z3256 127),(R (R Z4568 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4580 u36 36) u100 100) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88),(R Z6015 u110 110),(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88)⟩,⟨(R u112 Z2269 112),Z7134,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z201 1),(R (R (R (R Z4860 u36 36) u72 72) u100 100) u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1392,Z6447,Z1392,Z1392⟩,⟨(R u113 Z2573 113),(R Z7517 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3540⟩,⟨⟨Z512,(R (R Z5150 u36 36) u100 100),Z512,Z512⟩,⟨Z1628,Z6771,Z1628,Z1628⟩,⟨(R u63 Z2826 63),Z7647,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3767⟩,⟨⟨(R u79 Z742 79),(R (R Z5650 u120 120) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2125,(R (R Z6958 u70 70) u88 88),Z2125,Z2125⟩,Z3085,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4733 u72 72) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1190,(R Z6079 u70 70),Z1190,Z1190⟩,⟨Z2367,Z7161,Z2367,Z2367⟩,Z3324⟩,⟨⟨Z300,(R (R (R Z4911 u36 36) u76 76) u100 100),Z300,Z300⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z6554 u110 110),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2634 113),(R Z7544 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3596⟩,⟨⟨Z581,(R (R (R Z5270 u20 20) u36 36) u100 100),Z581,Z581⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6819,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2921 49),Z7677,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3829⟩,⟨⟨(R u15 Z766 15),(R (R Z5710 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2146,(R Z6995 u70 70),Z2146,Z2146⟩,(R u63 Z3140 63),Z4144⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4761 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1287,Z6147,Z1287,Z1287⟩,⟨(R u49 Z2514 49),Z7335,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3418⟩,⟨⟨(R u1 Z415 1),(R (R Z4999 u76 76) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,Z6622,Z1500,Z1500⟩,⟨(R u49 Z2701 49),Z7568,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3644⟩,⟨⟨(R u79 Z645 79),(R (R Z5444 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1788 u36 36),Z6869,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u26 Z2972 26),Z7756,(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3875⟩,⟨⟨Z952,(R (R (R (R Z5766 u36 36) u100 100) u103 103) u124 124),Z952,Z952⟩,⟨Z2172,(R Z7083 u88 88),Z2172,Z2172⟩,Z3201,(R Z4360 u120 120)⟩⟩,⟨⟨⟨Z139,(R Z4826 u72 72),Z139,Z139⟩,⟨Z1356,(R Z6355 u88 88),Z1356,Z1356⟩,⟨(R u113 Z2540 113),(R (R Z7497 u88 88) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3488⟩,⟨⟨(R u26 Z462 26),(R Z5066 u20 20),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u86 Z1541 86),Z6711,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2775 u22 22),Z7609,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3703⟩,⟨⟨Z695,(R Z5491 u120 120),Z695,Z695⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6899 u70 70),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z3023 63),Z7811,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z3978 u72 72)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R Z5821 u103 103) u124 124),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2218,Z7105,Z2218,Z2218⟩,(R u63 Z3238 63),(R (R Z4514 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4588 u36 36) u100 100),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1135,Z6026,Z1135,Z1135⟩,⟨Z2314,(R Z7141 u110 110),Z2314,Z2314⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z4865 u36 36) u72 72) u100 100) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1397 26),Z6474,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2595 49),(R Z7522 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3563⟩,⟨⟨(R u15 Z519 15),(R (R Z5156 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1644,(R Z6797 u88 88),Z1644,Z1644⟩,⟨Z2860,Z7655,Z2860,Z2860⟩,Z3774⟩,⟨⟨(R u79 Z747 79),(R (R Z5665 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2134,(R Z6968 u70 70),Z2134,Z2134⟩,Z3089,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z4740 u72 72) u76 76),Z35,Z35⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z6091 u70 70),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R (R Z2372 u38 38) u48 48),Z7166,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3328⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4934 u20 20) u76 76) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1469,Z6563,Z1469,Z1469⟩,⟨Z2647,(R Z7555 u88 88),Z2647,Z2647⟩,Z3616⟩,⟨⟨Z588,(R (R (R (R Z5275 u20 20) u36 36) u100 100) u124 124),Z588,Z588⟩,⟨(R (R Z1733 u36 36) u38 38),Z6827,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),Z7681,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3848⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z2150,(R (R Z7023 u70 70) u110 110),Z2150,Z2150⟩,(R u127 Z3154 127),Z4164⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4771 u20 20) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z6162,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R u113 Z2526 113),(R Z7394 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3437⟩,⟨⟨Z429,(R (R Z5010 u76 76) u124 124),Z429,Z429⟩,⟨(R u26 Z1506 26),(R Z6659 u110 110),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2719 49),(R Z7574 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3651⟩,⟨⟨(R u79 Z656 79),Z5457,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6880 u110 110),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u26 Z2984 26),Z7762,(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3880⟩,⟨⟨Z964,(R (R (R Z5771 u36 36) u100 100) u120 120),Z964,Z964⟩,⟨Z2182,(R Z7087 u88 88),Z2182,Z2182⟩,Z3214,(R (R Z4432 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4835 u72 72) u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1364,(R (R Z6386 u88 88) u110 110),Z1364,Z1364⟩,⟨(R u49 Z2544 49),(R Z7501 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3495⟩,⟨⟨(R u26 Z473 26),Z5095,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1553,(R Z6719 u70 70),Z1553,Z1553⟩,⟨(R (R Z2779 u22 22) u38 38),Z7625,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3724⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z5508 u124 124),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z6924 u70 70),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u63 Z3036 63),Z7836,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R (R Z4012 u36 36) u72 72) u100 100)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R Z5855 u124 124),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2236 u111 111),Z7110,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u63 Z3247 63),Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4652,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1155,(R (R Z6047 u70 70) u88 88),Z1155,Z1155⟩,⟨(R (R Z2342 u110 110) u111 111),Z7147,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z4887 u72 72) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1404,Z6495,Z1404,Z1404⟩,⟨(R u49 Z2609 49),(R (R Z7527 u88 88) u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3574⟩,⟨⟨(R u79 Z551 79),(R Z5236 u20 20),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1655,Z6806,Z1655,Z1655⟩,⟨Z2872,Z7661,Z2872,Z2872⟩,Z3810⟩,⟨⟨(R u79 Z752 79),(R (R Z5671 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2138,(R Z6974 u70 70),Z2138,Z2138⟩,Z3095,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4749 u72 72) u76 76) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1261 u17 17),(R Z6099 u70 70),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u112 (R u104 Z2497 104) 112),Z7170,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3357⟩,⟨⟨Z354,(R (R (R Z4956 u36 36) u76 76) u100 100),Z354,Z354⟩,⟨Z1479,Z6571,Z1479,Z1479⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7559 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3620⟩,⟨⟨Z618,(R (R (R Z5310 u20 20) u120 120) u124 124),Z618,Z618⟩,⟨(R Z1737 u38 38),Z6843,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2952 113),Z7685,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3860⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z5740 u120 120),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2154,(R Z7034 u70 70),Z2154,Z2154⟩,(R u127 Z3165 127),(R (R (R Z4214 u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4782 u20 20) u72 72) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z6263,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R u113 Z2530 113),Z7426,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3454⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1513 26),Z6686,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2738 113),Z7585,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3668⟩,⟨⟨Z671,(R (R (R Z5465 u36 36) u100 100) u103 103),Z671,Z671⟩,⟨Z1871,(R Z6889 u70 70),Z1871,Z1871⟩,⟨(R Z3012 u124 124),Z7766,(R Z3012 u124 124),(R Z3012 u124 124)⟩,Z3884⟩,⟨⟨Z1004,(R (R (R Z5776 u36 36) u100 100) u120 120),Z1004,Z1004⟩,⟨(R Z2187 u110 110),(R Z7092 u88 88),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R Z3226 u110 110),Z4468⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4842 u72 72),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1371,Z6402,Z1371,Z1371⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z7506 u88 88),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3505⟩,⟨⟨Z492,(R (R Z5117 u36 36) u100 100),Z492,Z492⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6735,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u102 Z2796 102),Z7631,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3739⟩,⟨⟨(R u15 Z726 15),(R (R Z5610 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2083,(R (R Z6949 u70 70) u88 88),Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R Z7845 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4030 u72 72)⟩,⟨⟨(R u86 Z1053 86),Z5958,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2241 u111 111),Z7116,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3252 127),(R (R (R Z4560 u36 36) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4688 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1176 u88 88),(R Z6062 u70 70),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2347 u111 111),Z7151,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3320⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4902 u72 72) u120 120),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1413,Z6538,Z1413,Z1413⟩,⟨(R u113 Z2623 113),(R Z7536 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3589⟩,⟨⟨Z567,(R Z5261 u20 20),Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6813,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2884 u40 40),Z7666,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3817⟩,⟨⟨(R u15 Z760 15),(R Z5695 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2142,(R Z6979 u70 70),Z2142,Z2142⟩,(R u63 Z3125 63),(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4755 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1282 u90 90),Z6131,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R Z7310 u88 88),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,Z3378⟩,⟨⟨Z367,(R (R (R Z4981 u36 36) u76 76) u100 100),Z367,Z367⟩,⟨Z1494,Z6611,Z1494,Z1494⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7564 u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3637⟩,⟨⟨(R u15 Z630 15),Z5437,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1762 u100 100),(R Z6852 u110 110),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2958 113),Z7740,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3866⟩,⟨⟨Z948,(R (R (R Z5761 u36 36) u100 100) u103 103),Z948,Z948⟩,⟨Z2165,(R Z7064 u110 110),Z2165,Z2165⟩,Z3194,(R (R Z4330 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4806 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z6335 u110 110),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u113 Z2534 113),(R Z7491 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3463⟩,⟨⟨(R u65 Z450 65),(R (R Z5045 u76 76) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1529,(R Z6695 u110 110),Z1529,Z1529⟩,⟨Z2750,Z7594,Z2750,Z2750⟩,Z3686⟩,⟨⟨Z690,(R (R (R Z5470 u36 36) u100 100) u120 120),Z690,Z690⟩,⟨(R Z1894 u38 38),(R Z6895 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z3016 u90 90),Z7786,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R Z3935 u36 36) u100 100)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z5782 u36 36) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2205,Z7097,Z2205,Z2205⟩,(R u63 Z3232 63),(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,(R Z4852 u72 72),Z194,Z194⟩,⟨Z1382,Z6438,Z1382,Z1382⟩,⟨(R u113 Z2568 113),(R Z7510 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3524⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5137,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6744 u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2806,Z7638,Z2806,Z2806⟩,Z3747⟩,⟨⟨(R u15 Z734 15),(R (R Z5616 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2107,(R (R Z6954 u70 70) u88 88),Z2107,Z2107⟩,⟨(R Z3068 u124 124),Z7852,(R Z3068 u124 124),(R Z3068 u124 124)⟩,(R Z4064 u76 76)⟩,⟨⟨Z1075,Z5991,Z1075,Z1075⟩,⟨Z2252,Z7127,Z2252,Z2252⟩,(R u127 Z3257 127),(R (R Z4570 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88),Z6018,(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z7135,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4861 u36 36) u72 72) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1393,Z6454,Z1393,Z1393⟩,⟨(R u113 Z2575 113),(R Z7519 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3543⟩,⟨⟨(R u15 Z513 15),(R (R Z5151 u36 36) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1629,(R Z6793 u88 88),Z1629,Z1629⟩,⟨(R u127 Z2847 127),(R Z7648 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3769⟩,⟨⟨(R u79 Z743 79),(R Z5651 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2128,(R Z6959 u70 70),Z2128,Z2128⟩,Z3086,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4734 u20 20) u72 72) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1191,(R Z6083 u70 70),Z1191,Z1191⟩,⟨(R (R Z2369 u38 38) u48 48),Z7162,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3325⟩,⟨⟨(R u15 Z308 15),(R (R Z4918 u76 76) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1447,(R Z6555 u110 110),Z1447,Z1447⟩,⟨(R u113 Z2635 113),(R Z7545 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3613⟩,⟨⟨Z584,(R (R (R Z5271 u20 20) u36 36) u100 100),Z584,Z584⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6821,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2926 49),(R Z7678 u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3830⟩,⟨⟨(R Z784 u48 48),(R (R Z5711 u36 36) u100 100),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z2147,(R Z7000 u70 70),Z2147,Z2147⟩,(R u127 Z3151 127),Z4146⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4765 u72 72) u120 120),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z6151,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R u49 Z2518 49),(R Z7339 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3432⟩,⟨⟨(R u1 Z423 1),(R (R Z5000 u76 76) u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1501 26),Z6623,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2705 49),Z7569,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3645⟩,⟨⟨(R u79 Z646 79),(R Z5452 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1789 u36 36),(R Z6870 u110 110),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2977,Z7758,Z2977,Z2977⟩,Z3876⟩,⟨⟨Z960,(R (R (R Z5767 u36 36) u100 100) u103 103),Z960,Z960⟩,⟨Z2176,(R Z7084 u88 88),Z2176,Z2176⟩,Z3203,(R Z4363 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4828 u36 36) u72 72) u100 100),Z141,Z141⟩,⟨Z1361,(R Z6363 u88 88),Z1361,Z1361⟩,⟨Z2541,(R Z7498 u88 88),Z2541,Z2541⟩,Z3489⟩,⟨⟨(R u26 Z465 26),Z5089,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1542,(R Z6713 u70 70),Z1542,Z1542⟩,⟨(R (R Z2776 u22 22) u38 38),Z7611,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3704⟩,⟨⟨Z703,(R Z5496 u120 120),Z703,Z703⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6900 u70 70),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z3024 63),(R Z7814 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3998 u72 72)⟩,⟨⟨Z1023,(R Z5822 u103 103),Z1023,Z1023⟩,⟨Z2219,Z7106,Z2219,Z2219⟩,(R u63 Z3239 63),(R (R Z4515 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4624 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1136,(R Z6031 u70 70),Z1136,Z1136⟩,⟨Z2318,Z7143,Z2318,Z2318⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z4866 u36 36) u72 72) u100 100) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1398 26),Z6482,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2597 49),(R Z7523 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3564⟩,⟨⟨(R u15 Z529 15),(R Z5175 u120 120),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1645,(R Z6801 u88 88),Z1645,Z1645⟩,⟨Z2863,(R Z7656 u110 110),Z2863,Z2863⟩,Z3793⟩,⟨⟨(R u79 Z748 79),(R (R Z5666 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2135,(R Z6970 u70 70),Z2135,Z2135⟩,Z3091,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4741 u36 36) u72 72) u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z6094 u70 70),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7167 u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3351⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4935 u20 20) u76 76) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1470,Z6566,Z1470,Z1470⟩,⟨Z2652,(R Z7556 u88 88),Z2652,Z2652⟩,Z3617⟩,⟨⟨Z589,(R (R (R Z5276 u20 20) u36 36) u100 100),Z589,Z589⟩,⟨(R (R Z1734 u36 36) u38 38),Z6828,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),(R Z7682 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5716 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2151,(R Z7026 u70 70),Z2151,Z2151⟩,(R u127 Z3162 127),Z4168⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z4774 u20 20) u36 36) u72 72) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z6163,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R u113 Z2527 113),Z7397,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3445⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1507 26),Z6667,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2727 113),Z7576,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3661⟩,⟨⟨(R u79 Z657 79),Z5458,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6883,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2986,(R Z7763 u110 110),Z2986,Z2986⟩,Z3881⟩,⟨⟨Z965,(R (R (R Z5772 u36 36) u100 100) u124 124),Z965,Z965⟩,⟨(R Z2183 u110 110),(R Z7089 u88 88),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3216,Z4444⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4836 u72 72) u124 124),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1366,(R (R Z6387 u88 88) u110 110),Z1366,Z1366⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7502 u88 88),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3496⟩,⟨⟨(R u26 Z475 26),Z5096,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6721 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2787 102),Z7626,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3729⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z5588 u36 36) u100 100),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R Z1999 u40 40),(R (R Z6946 u70 70) u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z3037 63),(R Z7837 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4018 u72 72) u103 103)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R Z5872 u120 120) u124 124),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2237 u111 111),Z7113,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u127 Z3248 127),(R Z4542 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4668 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,(R Z6050 u70 70),Z1167,Z1167⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z7148 u110 110),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3317⟩,⟨⟨(R Z244 u70 70),(R (R Z4891 u72 72) u120 120),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1406 26),(R Z6519 u110 110),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2610 49),(R Z7528 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3575⟩,⟨⟨(R u79 Z555 79),(R (R Z5245 u20 20) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1656 u88 88),Z6808,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2874,Z7662,Z2874,Z2874⟩,Z3813⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5685 u103 103) u124 124),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z2139,(R Z6976 u70 70),Z2139,Z2139⟩,Z3096,(R (R Z4112 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4750 u72 72) u76 76),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1273,Z6118,Z1273,Z1273⟩,⟨(R u112 (R u104 Z2498 104) 112),Z7171,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3359⟩,⟨⟨Z356,(R (R Z4964 u76 76) u124 124),Z356,Z356⟩,⟨Z1480,(R Z6587 u110 110),Z1480,Z1480⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7560 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3632⟩,⟨⟨(R u15 Z619 15),(R (R Z5311 u20 20) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u102 Z1755 102),Z6847,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2953 113),Z7687,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3861⟩,⟨⟨Z917,(R (R Z5750 u120 120) u124 124),Z917,Z917⟩,⟨Z2155,(R Z7036 u70 70),Z2155,Z2155⟩,(R u127 Z3166 127),(R (R (R Z4215 u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4783 u20 20) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z6310,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u113 Z2531 113),Z7429,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1516,(R Z6690 u110 110),Z1516,Z1516⟩,⟨(R u113 Z2739 113),Z7587,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3670⟩,⟨⟨Z686,(R (R Z5466 u36 36) u100 100),Z686,Z686⟩,⟨Z1886,(R Z6891 u70 70),Z1886,Z1886⟩,⟨(R (R Z3013 u90 90) u124 124),Z7767,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z3885⟩,⟨⟨Z1005,(R (R (R Z5777 u36 36) u100 100) u124 124),Z1005,Z1005⟩,⟨(R Z2188 u110 110),(R Z7093 u88 88),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R Z3227 u110 110),Z4470⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4847 u72 72) u124 124),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1375,Z6410,Z1375,Z1375⟩,⟨(R u49 Z2549 49),(R Z7507 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3506⟩,⟨⟨Z503,(R Z5124 u120 120),Z503,Z503⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6738,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u86 Z2797 86),Z7632,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3742⟩,⟨⟨(R u15 Z727 15),(R (R Z5611 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2102,(R (R Z6950 u70 70) u88 88),Z2102,Z2102⟩,⟨(R u127 Z3061 127),Z7846,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u86 Z1057 86),Z5959,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2242,Z7117,Z2242,Z2242⟩,(R u127 Z3253 127),(R (R Z4563 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4724 u120 120) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1177 u88 88),(R Z6063 u70 70),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2354,Z7158,Z2354,Z2354⟩,Z3321⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4903 u72 72) u124 124),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1425,Z6539,Z1425,Z1425⟩,⟨(R u113 Z2624 113),(R Z7537 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3591⟩,⟨⟨Z574,(R (R Z5266 u20 20) u124 124),Z574,Z574⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6815,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2885 u40 40),Z7673,(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3823⟩,⟨⟨(R u15 Z761 15),(R Z5700 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2143,(R Z6980 u70 70),Z2143,Z2143⟩,(R u63 Z3126 63),(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4756 u72 72),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1283 u90 90),Z6135,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2509 49),(R Z7312 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3380⟩,⟨⟨(R Z377 u40 40),(R (R Z4988 u76 76) u120 120),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1495,(R Z6615 u110 110),Z1495,Z1495⟩,⟨(R (R (R Z2698 u100 100) u120 120) u124 124),(R Z7565 u88 88),(R (R (R Z2698 u100 100) u120 120) u124 124),(R (R (R Z2698 u100 100) u120 120) u124 124)⟩,Z3639⟩,⟨⟨(R u15 Z631 15),Z5438,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1765,Z6854,Z1765,Z1765⟩,⟨Z2965,Z7743,Z2965,Z2965⟩,Z3868⟩,⟨⟨Z949,(R (R (R Z5762 u36 36) u100 100) u103 103),Z949,Z949⟩,⟨Z2166,Z7066,Z2166,Z2166⟩,Z3197,(R (R Z4332 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4807 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1311 26),Z6338,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u113 Z2535 113),(R Z7493 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3465⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5054 u76 76) u120 120) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1534 86),(R Z6699 u110 110),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2753,Z7595,Z2753,Z2753⟩,Z3688⟩,⟨⟨Z691,(R (R (R Z5471 u36 36) u100 100) u124 124),Z691,Z691⟩,⟨(R Z1896 u38 38),(R Z6896 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7793 u110 110),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,(R Z3943 u103 103)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R (R (R Z5786 u36 36) u100 100) u120 120) u124 124),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2212,Z7098,Z2212,Z2212⟩,(R u63 Z3233 63),(R Z4504 u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4853 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1388,Z6442,Z1388,Z1388⟩,⟨(R u113 Z2569 113),(R Z7511 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3525⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5138 u36 36) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1606,Z6745,Z1606,Z1606⟩,⟨(R u63 Z2814 63),(R Z7639 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3756⟩,⟨⟨(R u15 Z735 15),(R Z5635 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2108,(R (R (R Z6955 u70 70) u88 88) u110 110),Z2108,Z2108⟩,Z3073,(R Z4070 u76 76)⟩,⟨⟨(R u86 Z1111 86),Z5999,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2258,Z7131,Z2258,Z2258⟩,(R u127 Z3259 127),(R (R Z4572 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4586 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1129,Z6022,Z1129,Z1129⟩,⟨Z2295,Z7136,Z2295,Z2295⟩,(R u63 Z3268 63)⟩,⟨⟨(R u1 Z212 1),(R (R (R Z4862 u36 36) u72 72) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1394,Z6458,Z1394,Z1394⟩,⟨(R Z2593 u82 82),(R Z7520 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3547⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5154 u36 36) u100 100) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1630,(R Z6794 u88 88),Z1630,Z1630⟩,⟨(R u127 Z2850 127),Z7651,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3771⟩,⟨⟨(R u79 Z744 79),(R (R Z5653 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2130,(R Z6961 u70 70),Z2130,Z2130⟩,Z3087,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4738 u72 72) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1192,(R (R Z6087 u70 70) u110 110),Z1192,Z1192⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z7163 u110 110),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3326⟩,⟨⟨(R u15 Z309 15),(R (R Z4926 u20 20) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1467,Z6558,Z1467,Z1467⟩,⟨(R u113 Z2636 113),(R Z7552 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3614⟩,⟨⟨Z585,(R (R (R Z5272 u20 20) u36 36) u100 100),Z585,Z585⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6824,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2927 49),Z7679,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3832⟩,⟨⟨(R u79 Z787 79),(R (R Z5712 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2148,(R Z7008 u70 70),Z2148,Z2148⟩,(R u127 Z3152 127),(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z4766 u72 72) u124 124),Z88,Z88⟩,⟨(R u26 Z1291 26),(R Z6155 u110 110),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7373 u110 110),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3433⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1503,Z6625,Z1503,Z1503⟩,⟨(R u49 Z2706 49),Z7570,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3647⟩,⟨⟨(R u79 Z647 79),Z5453,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1791,Z6873,Z1791,Z1791⟩,⟨(R u26 Z2978 26),(R Z7759 u110 110),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3878⟩,⟨⟨Z961,(R (R Z5768 u36 36) u100 100),Z961,Z961⟩,⟨Z2177,(R Z7085 u88 88),Z2177,Z2177⟩,Z3208,(R Z4364 u124 124)⟩⟩,⟨⟨⟨Z146,(R Z4831 u72 72),Z146,Z146⟩,⟨Z1362,(R Z6366 u88 88),Z1362,Z1362⟩,⟨(R u49 Z2542 49),(R Z7499 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3491⟩,⟨⟨(R u26 Z471 26),Z5090,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u86 Z1546 86),(R (R Z6717 u70 70) u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7622,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3719⟩,⟨⟨Z709,(R (R Z5506 u120 120) u124 124),Z709,Z709⟩,⟨(R u102 Z1956 102),(R (R Z6918 u70 70) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z3025 63),Z7817,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4002 u72 72)⟩,⟨⟨Z1037,(R Z5823 u103 103),Z1037,Z1037⟩,⟨Z2224,Z7107,Z2224,Z2224⟩,(R u63 Z3241 63),(R (R Z4516 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4640 u103 103) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1153,(R Z6039 u70 70),Z1153,Z1153⟩,⟨Z2319,Z7144,Z2319,Z2319⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4867 u36 36) u72 72) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1400,Z6487,Z1400,Z1400⟩,⟨(R u49 Z2598 49),(R Z7525 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3566⟩,⟨⟨(R u15 Z531 15),(R Z5191 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1653 u88 88),(R Z6804 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2866,Z7658,Z2866,Z2866⟩,Z3794⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5669 u36 36) u100 100) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2136,(R Z6971 u70 70),Z2136,Z2136⟩,Z3093,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4744 u72 72) u76 76),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1235,(R Z6095 u70 70),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7168 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3352⟩,⟨⟨(R u79 Z343 79),(R Z4953 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1471,Z6567,Z1471,Z1471⟩,⟨Z2658,(R (R Z7557 u88 88) u110 110),Z2658,Z2658⟩,Z3618⟩,⟨⟨Z590,(R (R Z5295 u20 20) u120 120),Z590,Z590⟩,⟨(R (R Z1735 u36 36) u38 38),Z6829,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),(R Z7683 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3856⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5735 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2152,(R Z7030 u70 70),Z2152,Z2152⟩,(R u127 Z3163 127),(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4777 u20 20) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1298 26),Z6246,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2528 113),(R Z7401 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3451⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1510,(R Z6675 u110 110),Z1510,Z1510⟩,⟨(R u113 Z2731 113),Z7577,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3665⟩,⟨⟨(R u79 Z658 79),(R Z5462 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1815 u100 100),(R (R Z6887 u70 70) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2997,(R Z7764 u110 110),Z2997,Z2997⟩,Z3882⟩,⟨⟨Z967,(R (R Z5773 u36 36) u100 100),Z967,Z967⟩,⟨(R Z2184 u110 110),(R Z7090 u88 88),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3221,Z4452⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4837 u72 72),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1369,(R Z6394 u88 88),Z1369,Z1369⟩,⟨(R u49 Z2546 49),(R Z7503 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨(R u26 Z478 26),(R Z5100 u124 124),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6730 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u86 Z2788 86),(R Z7629 u110 110),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3733⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z5598 u36 36) u100 100),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R Z2001 u40 40),(R (R Z6947 u70 70) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3042,(R Z7839 u110 110),Z3042,Z3042⟩,(R Z4024 u72 72)⟩,⟨⟨(R u86 Z1051 86),Z5915,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2238 u111 111),(R Z7114 u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u127 Z3249 127),(R Z4548 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1168,(R Z6051 u70 70),Z1168,Z1168⟩,⟨(R (R Z2344 u110 110) u111 111),Z7149,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3318⟩,⟨⟨Z249,(R (R Z4892 u72 72) u124 124),Z249,Z249⟩,⟨(R u26 Z1407 26),Z6534,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2621 113),(R Z7529 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3578⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5248 u20 20) u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1657 u88 88),Z6809,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2882 u40 40),(R Z7663 u110 110),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3814⟩,⟨⟨Z758,(R Z5690 u120 120),Z758,Z758⟩,⟨Z2140,(R Z6977 u70 70),Z2140,Z2140⟩,Z3097,(R (R Z4114 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4751 u20 20) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1274,Z6122,Z1274,Z1274⟩,⟨(R u112 Z2499 112),Z7172,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3372⟩,⟨⟨Z359,(R Z4965 u76 76),Z359,Z359⟩,⟨Z1481,Z6595,Z1481,Z1481⟩,⟨(R (R (R Z2694 u100 100) u120 120) u124 124),(R (R Z7562 u88 88) u110 110),(R (R (R Z2694 u100 100) u120 120) u124 124),(R (R (R Z2694 u100 100) u120 120) u124 124)⟩,Z3633⟩,⟨⟨(R u15 Z621 15),Z5431,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1756 102),Z6848,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2955 113),Z7696,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3863⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z5751 u120 120),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2156,(R Z7054 u88 88),Z2156,Z2156⟩,Z3175,(R (R (R Z4216 u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4800 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z6311,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u113 Z2532 113),(R Z7489 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3458⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5034 u76 76) u103 103) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1519 26),(R Z6691 u110 110),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2743 113),Z7588,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3682⟩,⟨⟨Z688,(R (R Z5467 u36 36) u100 100),Z688,Z688⟩,⟨(R Z1892 u38 38),(R Z6892 u70 70),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z3014 u90 90) u124 124),Z7768,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,Z3886⟩,⟨⟨Z1006,(R (R Z5778 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2189,(R Z7094 u88 88),Z2189,Z2189⟩,(R Z3228 u110 110),(R (R Z4474 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4848 u72 72),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1376,Z6418,Z1376,Z1376⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z7508 u88 88) u110 110),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3517⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5128 u36 36) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6742,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z7633,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3745⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5614 u36 36) u100 100) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2104,(R (R Z6951 u70 70) u88 88),Z2104,Z2104⟩,⟨(R u127 Z3062 127),Z7848,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4042 u72 72) u124 124)⟩,⟨⟨(R u86 Z1058 86),Z5982,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2245,Z7118,Z2245,Z2245⟩,(R u127 Z3254 127),(R (R Z4564 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4728 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1179 u88 88),(R Z6067 u70 70),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2355,(R Z7159 u110 110),Z2355,Z2355⟩,Z3322⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4906 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6547,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2632 113),(R Z7538 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3593⟩,⟨⟨Z579,(R Z5267 u20 20),Z579,Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6816,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2912,(R Z7674 u110 110),Z2912,Z2912⟩,Z3826⟩,⟨⟨(R u15 Z763 15),(R Z5706 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2144,(R Z6981 u70 70),Z2144,Z2144⟩,(R u63 Z3127 63),(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4757 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1285 u90 90),Z6137,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2510 49),(R Z7318 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3397⟩,⟨⟨(R Z378 u40 40),(R (R Z4989 u76 76) u124 124),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1497,Z6618,Z1497,Z1497⟩,⟨(R (R (R Z2699 u100 100) u120 120) u124 124),(R Z7566 u88 88),(R (R (R Z2699 u100 100) u120 120) u124 124),(R (R (R Z2699 u100 100) u120 120) u124 124)⟩,Z3641⟩,⟨⟨(R u15 Z634 15),(R Z5441 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1786 u36 36),Z6855,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2966,Z7754,Z2966,Z2966⟩,Z3873⟩,⟨⟨Z950,(R (R (R Z5763 u36 36) u100 100) u103 103),Z950,Z950⟩,⟨Z2170,(R Z7068 u88 88),Z2170,Z2170⟩,Z3199,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4811 u72 72) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1341,(R Z6350 u88 88),Z1341,Z1341⟩,⟨(R u113 Z2537 113),(R Z7495 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3467⟩,⟨⟨Z455,(R (R Z5055 u76 76) u120 120),Z455,Z455⟩,⟨(R u86 Z1535 86),Z6702,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2755,Z7596,Z2755,Z2755⟩,Z3697⟩,⟨⟨Z692,(R (R Z5472 u36 36) u100 100),Z692,Z692⟩,⟨(R u102 Z1905 102),(R (R Z6897 u70 70) u110 110),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3018,Z7796,Z3018,Z3018⟩,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z5787 u36 36) u100 100) u120 120),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2214,Z7102,Z2214,Z2214⟩,(R u63 Z3234 63),(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4857 u72 72) u124 124),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1389,Z6445,Z1389,Z1389⟩,⟨(R u113 Z2570 113),(R Z7512 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3536⟩,⟨⟨(R Z510 u90 90),Z5141,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1623,Z6746,Z1623,Z1623⟩,⟨(R u63 Z2815 63),Z7642,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3763⟩,⟨⟨(R u15 Z737 15),(R Z5636 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2110,(R (R Z6956 u70 70) u88 88),Z2110,Z2110⟩,Z3079,(R Z4072 u76 76)⟩,⟨⟨(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),Z6010,(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88)⟩,⟨(R (R Z2263 u36 36) u48 48),Z7132,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,(R u127 Z3261 127),(R (R (R Z4578 u36 36) u100 100) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20570 ok20570)
