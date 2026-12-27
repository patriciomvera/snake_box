import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s32019 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963877533110681628) (lf 1044943972181000240) (lf 90117)) (node (lf 1315073083908046852) (lf 9298167905236374257692) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1098997070630109332) (lf 122608700391460) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 68727732019261) (lf 1044909887320719368) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5033517067) (lf 131954482544752) (lf 891820483057057852) (lf 5033517067)) (node (lf 16040452267) (lf 1080963977670688822) (lf 16040452267) (lf 16040452267)) (node (lf 12987084341976450695200) (lf 107764957872188) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244301) (lf 1044912086343974924) (lf 3244301) (lf 3244301))) (node (node (lf 3422773267) (lf 9297978747454954586128) (lf 118760812544074) (lf 3422773267)) (node (lf 855786745484361882) (lf 8265069188806141919290) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1080992019110461608) (lf 1098993770618060882) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3195205) (lf 118757188665364) (lf 3195205) (lf 3195205))) (node (node (lf 14698111115) (lf 1008908577555300376) (lf 14698111115) (lf 14698111115)) (node (lf 13624713357) (lf 1044940126038065160) (lf 13624713357) (lf 13624713357)) (node (lf 16577880243) (lf 7305676339897124077576) (lf 16577880243) (lf 16577880243)) (node (lf 3178869) (lf 111057922768932) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1597579) (lf 123158389948512) (lf 134154915053616) (lf 1597579)) (node (lf 126456052433030) (lf 6862972514117985091624) (lf 126456052433030) (lf 126456052433030)) (node (lf 9076798002144061472918) (lf 12818677796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056863) (lf 666609717912698892) (lf 1056863) (lf 1056863))) (node (node (lf 86321394720907) (lf 1134986279256260624) (lf 134154915053628) (lf 86321394720907)) (node (lf 12282388627) (lf 116559776251988) (lf 12282388627) (lf 12282388627)) (node (lf 1990885) (lf 122610043617348) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 81367887380500) (lf 3424537) (lf 3424537))) (node (node (lf 83418980732527781374738436) (lf 1080943083460100112) (lf 127557845188700) (lf 83418980732527781374738436)) (node (lf 1441222253529727008) (lf 981897976518230094) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1126030764498567338) (lf 7248535644) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3342667) (lf 4026925092) (lf 3342667) (lf 3342667))) (node (node (lf 720662262378037388) (lf 131949449314328) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15101190289) (lf 891789698409218060) (lf 15101190289) (lf 15101190289)) (node (lf 13724936103172250566740) (lf 1098953083654111240) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3539325) (lf 882798990016774186) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221568645) (lf 954870335869190202) (lf 1044936275599523896) (lf 13221568645)) (node (lf 15637749897) (lf 8265069178910537269288) (lf 15637749897) (lf 15637749897)) (node (lf 120410684874907) (lf 107758515421232) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 882782497342357516) (lf 2023663) (lf 2023663))) (node (node (lf 3154255887) (lf 7822176171160722800656) (lf 972892981386952772) (lf 3154255887)) (node (lf 16376070292) (lf 819750797746552878) (lf 16376070292) (lf 16376070292)) (node (lf 7315693605) (lf 122610043633734) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 8560117993903508357140) (lf 3309861) (lf 3309861))) (node (node (lf 3691175955) (lf 819747494782369816) (lf 3691175955) (lf 3691175955)) (node (lf 15369543813) (lf 9298239996915272777818) (lf 15369543813) (lf 15369543813)) (node (lf 7449731119) (lf 972854494452875272) (lf 7449731119) (lf 7449731119)) (node (lf 3490135) (lf 891813885987192868) (lf 3490135) (lf 3490135))) (node (node (lf 1319067) (lf 954857689472204828) (lf 1319067) (lf 1319067)) (node (lf 118211795902611) (lf 122605479002132) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 118756383096840) (lf 7986667575) (lf 7986667575)) (node (lf 756683904920084496) (lf 1044928579286925354) (lf 756683904920084496) (lf 756683904920084496)))) (node (node (node (lf 1122313) (lf 1080980471888609364) (lf 8560199078488010473528) (lf 1122313)) (node (lf 1053937981860438154) (lf 1080956277599633448) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 68725987057693) (lf 97862910967858) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056865) (lf 9002839847275296391180) (lf 1056865) (lf 1056865))) (node (node (lf 26939175837705) (lf 94567664648208) (lf 8560199086184591867974) (lf 26939175837705)) (node (lf 66524279136281) (lf 981880384332185646) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911047) (lf 111057050501194) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 8560172037099036901396) (lf 3359035) (lf 3359035))) (node (node (lf 10330428896601853558792) (lf 11543707672) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7047012361) (lf 105012487749640) (lf 7047012361) (lf 7047012361)) (node (lf 13577380161132323242032) (lf 666607518889443336) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3539297) (lf 134148203708452) (lf 3539297) (lf 3539297))) (node (node (lf 2214830097) (lf 7822347314543632957468) (lf 2214830097) (lf 2214830097)) (node (lf 51132995510293) (lf 81370236551188) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615731) (lf 891787500258377736) (lf 8389615731) (lf 8389615731)) (node (lf 107214597963800) (lf 14496006192) (lf 107214597963800) (lf 107214597963800))))) (node (node (node (node (lf 155655) (lf 1135014318951071772) (lf 118760812396592) (lf 155655)) (node (lf 1315106069256880132) (lf 783720904437121064) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 65426781003847) (lf 111057050353700) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329235005) (lf 9003056017858387312648) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13624254603) (lf 756683904919994384) (lf 1044942872669356092) (lf 13624254603)) (node (lf 3288719377) (lf 1080966176693944378) (lf 3288719377) (lf 3288719377)) (node (lf 15101272225) (lf 122609640030268) (lf 15101272225) (lf 15101272225)) (node (lf 3375377) (lf 81367081975828) (lf 3375377) (lf 3375377))) (node (node (lf 12013707411) (lf 8043708236831480463376) (lf 1044946171472969802) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 9298239979323086733370) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131957033566376) (lf 14967046236) (lf 131957033566376) (lf 131957033566376)) (node (lf 3342661) (lf 1044916484390486036) (lf 3342661) (lf 3342661))) (node (node (lf 15944730714125) (lf 963883575726948376) (lf 15944730714125) (lf 15944730714125)) (node (lf 61028197556295) (lf 1098983321566609416) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224480056519836713138) (lf 765686710691774472) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3252619) (lf 115455969345572) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 1008913530592428078) (lf 127550597431344) (lf 872488965)) (node (lf 57727649128485) (lf 8264925063722461151272) (lf 57727649128485) (lf 57727649128485)) (node (lf 123159866687700) (lf 134155384815652) (lf 123159866687700) (lf 123159866687700)) (node (lf 974959) (lf 76969840771084) (lf 974959) (lf 974959))) (node (node (lf 11610988683) (lf 6862891436130552741904) (lf 1099005860212703292) (lf 11610988683)) (node (lf 16308920467) (lf 117659287879766) (lf 16308920467) (lf 16308920467)) (node (lf 1892547) (lf 1044942878508122180) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 945837291111579668) (lf 3391773) (lf 3391773))) (node (node (lf 10182981046451145187332) (lf 94568469200920) (lf 1099005866923688040) (lf 10182981046451145187332)) (node (lf 565315) (lf 9298167932724164952142) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 127556167499880) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490127) (lf 115454224236580) (lf 3490127) (lf 3490127))) (node (node (lf 86321998758028) (lf 6420223628153316507676) (lf 86321998758028) (lf 86321998758028)) (node (lf 16175079569) (lf 118756651819020) (lf 16175079569) (lf 16175079569)) (node (lf 139104664461525) (lf 7305739390291907379208) (lf 139104664461525) (lf 139104664461525)) (node (lf 3473791) (lf 7231952432688632627242) (lf 3473791) (lf 3473791)))) (node (node (node (lf 882786900221427845) (lf 107214866939962) (lf 7748515317645549535288) (lf 882786900221427845)) (node (lf 10994520702000933650442) (lf 8265096200508301541416) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 999919527894007962) (lf 111063492804656) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1827007) (lf 76971988353036) (lf 1827007) (lf 1827007))) (node (node (lf 5301985295) (lf 8855193839290336739344) (lf 9002956971651933814852) (lf 5301985295)) (node (lf 1396180759429439510) (lf 8265069182209072152622) (lf 1396180759429439510) (lf 1396180759429439510)) (node (lf 16443580645) (lf 1044943978019749958) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 891794094777925652) (lf 3359023) (lf 3359023))) (node (node (lf 5838921751) (lf 981877083783626776) (lf 5838921751) (lf 5838921751)) (node (lf 6912860231) (lf 1135030259722158176) (lf 6912860231) (lf 6912860231)) (node (lf 16175194287) (lf 9002641686692668473352) (lf 16175194287) (lf 16175194287)) (node (lf 3490139) (lf 101161244229668) (lf 3490139) (lf 3490139))) (node (node (lf 1826977) (lf 1135001674567352348) (lf 1826977) (lf 1826977)) (node (lf 8043744303020015894674) (lf 882786897200971796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 1098953083654209544) (lf 16577781943) (lf 16577781943)) (node (lf 927848735286345744) (lf 1044932977064558640) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 79790579942186610048679940) (lf 1008923977362178134) (lf 945857084065988664) (lf 79790579942186610048679940)) (node (lf 1417386) (lf 837765199745728558) (lf 1417386) (lf 1417386)) (node (lf 12839492374438441861148) (lf 101161445589048) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304157569248) (lf 972885281047347212) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 10035244966473436872712) (lf 7600842263873569800208) (lf 8560235114981610897478) (lf 10035244966473436872712)) (node (lf 66524279021593) (lf 1080959576134516782) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892551) (lf 111063493083210) (lf 1892551) (lf 1892551)) (node (lf 3178813) (lf 891794096254402580) (lf 3178813) (lf 3178813))) (node (node (lf 1946378259) (lf 927837185984806936) (lf 1946378259) (lf 1946378259)) (node (lf 1663051) (lf 891817738707189768) (lf 1663051) (lf 1663051)) (node (lf 140753663541480) (lf 74770817515528) (lf 140753663541480) (lf 140753663541480)) (node (lf 3211625) (lf 118760409694244) (lf 3211625) (lf 3211625))) (node (node (lf 270361) (lf 9298086840443081441308) (lf 270361) (lf 270361)) (node (lf 119311307530437) (lf 81371108990996) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980599027) (lf 909801897694150664) (lf 16980599027) (lf 16980599027)) (node (lf 117660831105048) (lf 134148203708464) (lf 117660831105048) (lf 117660831105048))))) (node (node (node (node (lf 1106053) (lf 92367030345768) (lf 1098989367538040880) (lf 1106053)) (node (lf 12282306695) (lf 954857690277511208) (lf 12282306695) (lf 12282306695)) (node (lf 119311441748167) (lf 14497079332) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672121417788) (lf 6789068428839538032652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13624369291) (lf 837748699420622864) (lf 1044943972181000252) (lf 13624369291)) (node (lf 7583703081) (lf 981897980007891022) (lf 7583703081) (lf 7583703081)) (node (lf 942181) (lf 7248535612) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 945837291111481364) (lf 3522833) (lf 3522833))) (node (node (lf 12013756563) (lf 8855391997673941401616) (lf 1044953874899468370) (lf 12013756563)) (node (lf 8389107741) (lf 8265096221399022469198) (lf 8389107741) (lf 8389107741)) (node (lf 7315742763) (lf 14496399455) (lf 7315742763) (lf 7315742763)) (node (lf 3375433) (lf 9003056024455457079316) (lf 3375433) (lf 3375433))) (node (node (lf 51131384569877) (lf 1135020364117164056) (lf 51131384569877) (lf 51131384569877)) (node (lf 13893198023) (lf 105012755988492) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867109) (lf 882780298319101960) (lf 68727597867109) (lf 68727597867109)) (node (lf 3506553) (lf 14496399396) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409392645) (lf 927848737836482614) (lf 972878686527619122) (lf 1409392645)) (node (lf 31339370061833) (lf 8855256902879259574312) (lf 31339370061833) (lf 31339370061833)) (node (lf 15034163412) (lf 1004410480452206634) (lf 15034163412) (lf 15034163412)) (node (lf 2105591) (lf 76973061996556) (lf 2105591) (lf 2105591))) (node (node (lf 10537279629) (lf 8855139796094808195088) (lf 8560181070686570725444) (lf 10537279629)) (node (lf 16443187379) (lf 1080987067414872160) (lf 16443187379) (lf 16443187379)) (node (lf 1089999768121016514) (lf 122608700719172) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3408159) (lf 81371108605972) (lf 3408159) (lf 3408159))) (node (node (lf 10537312389) (lf 927827290380009496) (lf 134148204101724) (lf 10537312389)) (node (lf 1614019) (lf 981901275053113428) (lf 1614019) (lf 1614019)) (node (lf 1639378441600868452) (lf 5460866824533992112136) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3227987) (lf 7248150564) (lf 3227987) (lf 3227987))) (node (node (lf 778273) (lf 8043537106642709839900) (lf 778273) (lf 778273)) (node (lf 63228026200147) (lf 1044940126306500620) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135041812513980628) (lf 828737104401334280) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 116561319460899) (lf 882798990016872490) (lf 116561319460899) (lf 116561319460899)))) (node (node (node (lf 10134560903) (lf 981897981551394894) (lf 882806689282687032) (lf 10134560903)) (node (lf 96218878664843) (lf 9298122875837170237480) (lf 96218878664843) (lf 96218878664843)) (node (lf 53332555817045) (lf 127556167467056) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067569) (lf 828739301277106188) (lf 8658067569) (lf 8658067569))) (node (node (lf 13892722831) (lf 819749699845537808) (lf 1098997069488488516) (lf 13892722831)) (node (lf 16577405111) (lf 8265096203806836424750) (lf 16577405111) (lf 16577405111)) (node (lf 1892455) (lf 122608834936902) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 81370034962452) (lf 3244337) (lf 3244337))) (node (node (lf 14429642887) (lf 1134999473395925016) (lf 14429642887) (lf 14429642887)) (node (lf 127008023044231) (lf 860268901815189512) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911023) (lf 666607515668217864) (lf 16040911023) (lf 16040911023)) (node (lf 3342685) (lf 107756703416356) (lf 3342685) (lf 3342685))) (node (node (lf 1826971) (lf 7600878299267658596380) (lf 1826971) (lf 1826971)) (node (lf 1744981) (lf 1004411578487455764) (lf 1744981) (lf 1744981)) (node (lf 66528440295481) (lf 882780299929878536) (lf 66528440295481) (lf 66528440295481)) (node (lf 1008913528579162128) (lf 909828284765110320) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 756683911430455428) (lf 1008926176385433690) (lf 118759604715576) (lf 756683911430455428)) (node (lf 1417356) (lf 1008901985586118702) (lf 1417356) (lf 1417356)) (node (lf 778327) (lf 891813887665029176) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 891789699281633292) (lf 3227907) (lf 3227907))) (node (node (lf 9731940489) (lf 8264925050528321617936) (lf 1098997069622706246) (lf 9731940489)) (node (lf 33539064487979) (lf 8265069186607118663734) (lf 33539064487979) (lf 33539064487979)) (node (lf 8121098345) (lf 1098989367538212938) (lf 8121098345) (lf 8121098345)) (node (lf 3375425) (lf 909808494763917332) (lf 3375425) (lf 3375425))) (node (node (lf 6107389979) (lf 1008901980485435416) (lf 6107389979) (lf 6107389979)) (node (lf 12175328513094792527882) (lf 945860934235734024) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986896947) (lf 945830694041714696) (lf 7986896947) (lf 7986896947)) (node (lf 3342701) (lf 1098986069003108388) (lf 3342701) (lf 3342701))) (node (node (lf 794657) (lf 8043744272225569259548) (lf 794657) (lf 794657)) (node (lf 117112149942421) (lf 105014769303588) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315739) (lf 972892977360420872) (lf 16846315739) (lf 16846315739)) (node (lf 131954482479128) (lf 118760409694256) (lf 131954482479128) (lf 131954482479128))))) (node (node (node (node (lf 1138823) (lf 113262785298510) (lf 1098993765584617520) (lf 1138823)) (node (lf 100067236446342) (lf 1080958479844114472) (lf 100067236446342) (lf 100067236446342)) (node (lf 119311441649815) (lf 6376095780) (lf 119311441649815) (lf 119311441649815)) (node (lf 17181942010) (lf 7748299120674179547148) (lf 17181942010) (lf 17181942010))) (node (node (lf 1206973497100812292) (lf 981863889643962384) (lf 1098993765584617532) (lf 1206973497100812292)) (node (lf 1466419) (lf 963886880033259604) (lf 1466419) (lf 1466419)) (node (lf 876611) (lf 909834883244310596) (lf 876611) (lf 876611)) (node (lf 3293461) (lf 81371108507668) (lf 3293461) (lf 3293461))) (node (node (lf 1220629) (lf 9298140877041540218896) (lf 1098993765584699474) (lf 1220629)) (node (lf 1564847) (lf 8855401038958056620110) (lf 1564847) (lf 1564847)) (node (lf 16040943787) (lf 134155385634932) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 882798990016725028) (lf 3162443) (lf 3162443))) (node (node (lf 85837127663781805736280076) (lf 119854821228568) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1843407) (lf 76972189679628) (lf 1843407) (lf 1843407)) (node (lf 13724936103172250681444) (lf 118756382998536) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3375485) (lf 134148203970596) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630683653) (lf 1080971125167358006) (lf 882806686598266936) (lf 4630683653)) (node (lf 10920940892388331913224) (lf 837761897721184296) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 51133398212635) (lf 122606955757610) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056439) (lf 8560054939110678544396) (lf 2056439) (lf 2056439))) (node (node (lf 11610988677) (lf 6420223621556246741008) (lf 909834883042984004) (lf 11610988677)) (node (lf 16376070322) (lf 1135039059036438640) (lf 16376070322) (lf 16376070322)) (node (lf 7047258181) (lf 909835982755938374) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 7305739396888977145876) (lf 3178789) (lf 3178789))) (node (node (lf 954848892909928580) (lf 85769960259608) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 8265123247394833252438) (lf 1613893) (lf 1613893)) (node (lf 7584210991) (lf 6789032397843495747592) (lf 7584210991) (lf 7584210991)) (node (lf 3391829) (lf 1044932977064558628) (lf 3391829) (lf 3391829))) (node (node (lf 188431) (lf 9297915703657241051164) (lf 188431) (lf 188431)) (node (lf 102158438020455122562727954) (lf 1098955282677751820) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 882780298319200264) (lf 8121147479) (lf 8121147479)) (node (lf 79167186206736) (lf 972886382572257322) (lf 79167186206736) (lf 79167186206736)))) (node (node (node (lf 13355835527) (lf 1135020368882270286) (lf 891813888537444408) (lf 13355835527)) (node (lf 102816082649227) (lf 9298140890235679752232) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133398294557) (lf 134148203995184) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034785) (lf 972878683977482252) (lf 8658034785) (lf 8658034785))) (node (node (lf 7600842263877932630150) (lf 963864887921655824) (lf 1044942872938086468) (lf 7600842263877932630150)) (node (lf 1515577) (lf 8855401021365870575662) (lf 1515577) (lf 1515577)) (node (lf 16040927463) (lf 118760813355082) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 7305793440084505690132) (lf 3359031) (lf 3359031))) (node (node (lf 31337759301641) (lf 113261241024536) (lf 31337759301641) (lf 31337759301641)) (node (lf 1035945575395639430) (lf 74773166325768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856946281) (lf 7748299118475156291592) (lf 62129856946281) (lf 62129856946281)) (node (lf 3440993) (lf 14496006180) (lf 3440993) (lf 3440993))) (node (node (lf 1564815) (lf 7822257242551085383708) (lf 1564815) (lf 1564815)) (node (lf 64327135158341) (lf 1004418175557320724) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872496543863466164280) (lf 7453376393276635529224) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 107212852920344) (lf 1044936275599491120) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 1138699) (lf 1135026965952036954) (lf 1098979471933538360) (lf 1138699)) (node (lf 11142328842871013457934) (lf 837769597792239670) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1827031) (lf 1044940129259290680) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 945832894810177548) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 7822239221555506102288) (lf 1044943972449714246) (lf 1204243)) (node (lf 11585104750433446215706) (lf 1008906380142968886) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 108807751488355205487820840) (lf 122609640112210) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506497) (lf 945837291782946836) (lf 3506497) (lf 3506497))) (node (node (lf 14698127515) (lf 837769590141796376) (lf 14698127515) (lf 14698127515)) (node (lf 14698504331) (lf 122610043125768) (lf 14698504331) (lf 14698504331)) (node (lf 16846332147) (lf 74774038741000) (lf 16846332147) (lf 16846332147)) (node (lf 3457393) (lf 108858899480612) (lf 3457393) (lf 3457393))) (node (node (lf 123156108116112) (lf 981870488727535644) (lf 123156108116112) (lf 123156108116112)) (node (lf 134704738771093) (lf 122607492284452) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846119099) (lf 118756383358984) (lf 16846119099) (lf 16846119099)) (node (lf 878301993364799516) (lf 1098986069003108400) (lf 878301993364799516) (lf 878301993364799516)))))) (node (node (node (node (node (lf 155653) (lf 981891931620196380) (lf 108858899480624) (lf 155653)) (node (lf 1315106069458231330) (lf 1080949680529866780) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1098995421161226388) (lf 108864469516324) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 70926889558109) (lf 74774039199752) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 9597722763) (lf 1135039060579942512) (lf 909834881834975292) (lf 9597722763)) (node (lf 16040452239) (lf 100067101835318) (lf 16040452239) (lf 16040452239)) (node (lf 12987084341976450695200) (lf 107758515421244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260685) (lf 76973062455308) (lf 3260685) (lf 3260685))) (node (node (lf 5570453523) (lf 8855274904083629555728) (lf 1044953874362597450) (lf 5570453523)) (node (lf 1126004372998078634) (lf 9298086856935755857978) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1080992019110461608) (lf 1099000918718709842) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3227973) (lf 1044953870738718740) (lf 3227973) (lf 3227973))) (node (node (lf 14698373275) (lf 102262634922008) (lf 14698373275) (lf 14698373275)) (node (lf 1613965) (lf 1044909887320743944) (lf 1613965) (lf 1613965)) (node (lf 16846315731) (lf 7453250292487068925960) (lf 16846315731) (lf 16846315731)) (node (lf 3277173) (lf 1098989367538040868) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1597587) (lf 131954482970736) (lf 127550328897584) (lf 1597587)) (node (lf 1384489) (lf 7600842277067709333544) (lf 1384489) (lf 1384489)) (node (lf 9076798001593970114710) (lf 7248535588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007735) (lf 9002677717688710758412) (lf 1007735) (lf 1007735))) (node (node (lf 9731940491) (lf 6198808649475800924176) (lf 127550328897596) (lf 9731940491)) (node (lf 16308953267) (lf 1135023665873649748) (lf 16308953267) (lf 16308953267)) (node (lf 1876163) (lf 107764958068804) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 882786895388868628) (lf 3490073) (lf 3490073))) (node (node (lf 10182981046451145187346) (lf 9298239956233342550032) (lf 14496399452) (lf 10182981046451145187346)) (node (lf 1441222253529661472) (lf 9298140911126400680014) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 68727060930667) (lf 14966161500) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359055) (lf 107756703318052) (lf 3359055) (lf 3359055))) (node (node (lf 720662262378037388) (lf 1135039055815114776) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1974497) (lf 909832137485139980) (lf 1974497) (lf 1974497)) (node (lf 139104664576213) (lf 6789203534629336137736) (lf 139104664576213) (lf 139104664576213)) (node (lf 3359103) (lf 118758664699946) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10000375941) (lf 981891933633462330) (lf 101162318004280) (lf 10000375941)) (node (lf 128105521160329) (lf 8855364989270316662824) (lf 128105521160329) (lf 128105521160329)) (node (lf 138003407855771) (lf 122608700391472) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023615) (lf 891789696731316236) (lf 2023615) (lf 2023615))) (node (node (lf 5301739535) (lf 7895963147455695224848) (lf 945863680062013508) (lf 5301739535)) (node (lf 1396146674501828630) (lf 8855274920576303972398) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 7852564549) (lf 108864469696582) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 828743702544842772) (lf 3326245) (lf 3326245))) (node (node (lf 5838659603) (lf 837761893560287256) (lf 5838659603) (lf 5838659603)) (node (lf 1026937276495052932) (lf 1135026961187274842) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175194347) (lf 630578720796672008) (lf 16175194347) (lf 16175194347)) (node (lf 3539287) (lf 909828284765110308) (lf 3539287) (lf 3539287))) (node (node (lf 1319063) (lf 1008900885000749084) (lf 1319063) (lf 1319063)) (node (lf 133605361377491) (lf 81370236289044) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 74772965195784) (lf 16577880279) (lf 16577880279)) (node (lf 107213927612432) (lf 882803388063301680) (lf 107213927612432) (lf 107213927612432)))) (node (node (node (lf 1677860873) (lf 116561319755860) (lf 909828287046959160) (lf 1677860873)) (node (lf 1053944578930204810) (lf 9298239969427482083368) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 68725718556701) (lf 122607492628530) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050865) (lf 118756651532300) (lf 17249050865) (lf 17249050865))) (node (node (lf 10035172900632860393480) (lf 1135001673762045968) (lf 909835983628353606) (lf 10035172900632860393480)) (node (lf 3825541145) (lf 8855446057362144362542) (lf 3825541145) (lf 3825541145)) (node (lf 1958119) (lf 122609103241290) (lf 1958119) (lf 1958119)) (node (lf 3391803) (lf 882786898073387028) (lf 3391803) (lf 3391803))) (node (node (lf 10330428900450345598984) (lf 138550008840216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7046995977) (lf 74773166522376) (lf 7046995977) (lf 7046995977)) (node (lf 13577380161132323209264) (lf 9002677715489687502856) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3162467) (lf 891820483057057828) (lf 3162467) (lf 3162467))) (node (node (lf 270365) (lf 7896134290838605381660) (lf 270365) (lf 270365)) (node (lf 64327672045589) (lf 122605479362580) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 9002902895471056437256) (lf 8389615707) (lf 8389615707)) (node (lf 107214866432024) (lf 6174507056) (lf 107214866432024) (lf 107214866432024))))) (node (node (node (node (lf 155659) (lf 94569274826792) (lf 111056849027120) (lf 155659)) (node (lf 12282355881) (lf 819749701456150568) (lf 12282355881) (lf 12282355881)) (node (lf 47834326425623) (lf 122609103093796) (lf 47834326425623) (lf 47834326425623)) (node (lf 68726792364093) (lf 1098953083654602760) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11476787339) (lf 94567663861776) (lf 107759387836476) (lf 11476787339)) (node (lf 7583703087) (lf 102266125090874) (lf 7583703087) (lf 7583703087)) (node (lf 1153045214564909216) (lf 14967046204) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3440913) (lf 828743699055018004) (lf 3440913) (lf 3440913))) (node (node (lf 14161191059) (lf 8855364976076177129488) (lf 9003056054142271029322) (lf 14161191059)) (node (lf 4094124061) (lf 1135009369001230394) (lf 4094124061) (lf 4094124061)) (node (lf 1925227) (lf 127557845188703) (lf 1925227) (lf 1925227)) (node (lf 3162439) (lf 81371108966420) (lf 3162439) (lf 3162439))) (node (node (lf 33537051025429) (lf 981897974504865816) (lf 33537051025429) (lf 33537051025429)) (node (lf 43435743043599) (lf 1098953083654496264) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 801715503818473480) (lf 2007157) (lf 2007157)) (node (lf 3375481) (lf 1098993765584617508) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409359877) (lf 1080971124630487086) (lf 1099005860212703280) (lf 1409359877)) (node (lf 31338833158153) (lf 8855220874082240544808) (lf 31338833158153) (lf 31338833158153)) (node (lf 123159866687700) (lf 860288695306485802) (lf 123159866687700) (lf 123159866687700)) (node (lf 909407) (lf 945832893064970252) (lf 909407) (lf 909407))) (node (node (lf 86321394720901) (lf 7600761199080276983824) (lf 7453376426261984362564) (lf 86321394720901)) (node (lf 133603213631667) (lf 1008926174841929818) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990891) (lf 1044942872669577284) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 118757188304916) (lf 3490077) (lf 3490077))) (node (node (lf 10537312403) (lf 783712100156669976) (lf 134154915053676) (lf 10537312403)) (node (lf 581699) (lf 1135020364117508174) (lf 581699) (lf 581699)) (node (lf 1639371844329750628) (lf 127550597431391) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3539279) (lf 14495907876) (lf 3539279) (lf 3539279))) (node (node (lf 87971467526284) (lf 6862945485923151052828) (lf 87971467526284) (lf 87971467526284)) (node (lf 131956429406352) (lf 122610043158540) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980549861) (lf 7453313342881852227592) (lf 16980549861) (lf 16980549861)) (node (lf 3506559) (lf 972878685990748202) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1105927) (lf 1135014320964337722) (lf 972885284000137272) (lf 1105927)) (node (lf 10994736874783047434250) (lf 8855392010868080934952) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1126021967331868826) (lf 12818546736) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445859000902036996286) (lf 1044912086343614476) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 9731956875) (lf 756683910288834576) (lf 118760409890884) (lf 9731956875)) (node (lf 12416639155) (lf 8855364992568851546158) (lf 12416639155) (lf 12416639155)) (node (lf 15638241477) (lf 1044943972181205062) (lf 15638241477) (lf 15638241477)) (node (lf 3506479) (lf 909808493555843092) (lf 3506479) (lf 3506479))) (node (node (lf 12282159251) (lf 1008898681950502936) (lf 12282159251) (lf 12282159251)) (node (lf 47834057990151) (lf 1135039055815180400) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943823) (lf 666607514057605128) (lf 16040943823) (lf 16040943823)) (node (lf 3178845) (lf 1044936275599491108) (lf 3178845) (lf 3178845))) (node (node (lf 1269911) (lf 8264925057125391384604) (lf 1269911) (lf 1269911)) (node (lf 8929188018558074372242) (lf 1004410478975811604) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 7453367386077380771848) (lf 16577650871) (lf 16577650871)) (node (lf 954870333050617872) (lf 97863783039024) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 92918464454791) (lf 1080981571400237142) (lf 9002956965054864048184) (lf 92918464454791)) (node (lf 11611226252) (lf 927837192293302318) (lf 11611226252) (lf 11611226252)) (node (lf 1826911) (lf 882810542673657912) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 8560172032700990390284) (lf 3162371) (lf 3162371))) (node (node (lf 10035244966473436856328) (lf 7822203192758487072784) (lf 118760544108614) (lf 10035244966473436856328)) (node (lf 12416639145) (lf 9298239972726016966702) (lf 12416639145) (lf 12416639145)) (node (lf 1908841) (lf 111057922941002) (lf 1908841) (lf 1908841)) (node (lf 3244349) (lf 8560181044298291658772) (lf 3244349) (lf 3244349))) (node (node (lf 1946378251) (lf 954858784151683096) (lf 1946378251) (lf 1946378251)) (node (lf 58829979639883) (lf 891787499385962504) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 882780298319003656) (lf 1990771) (lf 1990771)) (node (lf 3178861) (lf 107758314094628) (lf 3178861) (lf 3178861))) (node (node (lf 6509830169) (lf 8043735265026314502172) (lf 6509830169) (lf 6509830169)) (node (lf 134704738771155) (lf 122605479493652) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980599019) (lf 8560199052099731406856) (lf 16980599019) (lf 16980599019)) (node (lf 119859854393368) (lf 891820483057057840) (lf 119859854393368) (lf 119859854393368))))) (node (node (node (node (lf 1138821) (lf 107214062059566) (lf 115454895603760) (lf 1138821)) (node (lf 15503646889) (lf 963864889532268584) (lf 15503646889) (lf 15503646889)) (node (lf 135804250415315) (lf 14496292900) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754468946164) (lf 666609714691473420) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 13624500363) (lf 927820693310210064) (lf 1044946171204288572) (lf 13624500363)) (node (lf 62125695639569) (lf 1008919577772163150) (lf 62125695639569) (lf 62125695639569)) (node (lf 827427) (lf 891820491177246788) (lf 827427) (lf 827427)) (node (lf 3178773) (lf 118757188206612) (lf 3178773) (lf 3178773))) (node (node (lf 14161240211) (lf 8265105194513416765456) (lf 1098997070428012626) (lf 14161240211)) (node (lf 1423205656064114716) (lf 8855392031758801862734) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7449960523) (lf 14967046252) (lf 7449960523) (lf 7449960523)) (node (lf 3424585) (lf 1098959680724369428) (lf 3424585) (lf 3424585))) (node (node (lf 51131384569869) (lf 1008922871206674456) (lf 51131384569869) (lf 51131384569869)) (node (lf 16040714439) (lf 76972189581324) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867093) (lf 891787497708060680) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539321) (lf 134154915053604) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483134469) (lf 954870335600754742) (lf 882803388063383602) (lf 2483134469)) (node (lf 57728186064937) (lf 819747499211669544) (lf 57728186064937) (lf 57728186064937)) (node (lf 1794139) (lf 891817740988891178) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 1098955282677268492) (lf 2105583) (lf 2105583))) (node (node (lf 11611021453) (lf 702640714760290320) (lf 891820485607211076) (lf 11611021453)) (node (lf 16443138197) (lf 123156846018656) (lf 16443138197) (lf 16443138197)) (node (lf 1876069) (lf 1098986074036666436) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 1098959680723877908) (lf 3440927) (lf 3440927))) (node (node (lf 117108525670533) (lf 981870486713761816) (lf 1099005860212736104) (lf 117108525670533)) (node (lf 1630403) (lf 9298140914424935563348) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 630578717038575624) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 134148203610148) (lf 3277139) (lf 3277139))) (node (node (lf 221207) (lf 8264898035527627112476) (lf 221207) (lf 221207)) (node (lf 102158438020456222141603906) (lf 1044912086343999500) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 8560117987306438590472) (lf 2023543) (lf 2023543)) (node (lf 123158389325859) (lf 7305793452179133595690) (lf 123158389325859) (lf 123158389325859)))) (node (node (node (lf 1122439) (lf 1008919579315667022) (lf 9002893914660080746552) (lf 1122439)) (node (lf 129204361732267) (lf 8265123222106065813544) (lf 129204361732267) (lf 129204361732267)) (node (lf 68725987057755) (lf 12818677808) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 7231952416195958210572) (lf 8658067553) (lf 8658067553))) (node (node (lf 11745222795) (lf 837764098355052560) (lf 1044942872669552708) (lf 11745222795)) (node (lf 12282388631) (lf 8855392014166615818286) (lf 12282388631) (lf 12282388631)) (node (lf 7449944167) (lf 1098987173548294214) (lf 7449944167) (lf 7449944167)) (node (lf 3162419) (lf 1044916484390223892) (lf 3162419) (lf 3162419))) (node (node (lf 14429905047) (lf 95669054717976) (lf 14429905047) (lf 14429905047)) (node (lf 1035945575865442498) (lf 666607518017028104) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040714415) (lf 7231790284410349322248) (lf 16040714415) (lf 16040714415)) (node (lf 3318163) (lf 108856349261860) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 8855256896282189807644) (lf 1237135) (lf 1237135)) (node (lf 51132995625029) (lf 909808494965243924) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 8560172030501967134728) (lf 66528306077753) (lf 66528306077753)) (node (lf 1080971122617221136) (lf 945857082320945200) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 92368171745412) (lf 1080983770423492698) (lf 1098997068683182136) (lf 92368171745412)) (node (lf 1433647) (lf 1080959579624177710) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 118760075100216) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 8560199054298754662412) (lf 3252619) (lf 3252619))) (node (node (lf 10805715085) (lf 8855220860888101011472) (lf 1044943972181180486) (lf 10805715085)) (node (lf 33539064487963) (lf 9298086854736732602422) (lf 33539064487963) (lf 33539064487963)) (node (lf 66528037642281) (lf 118761350226002) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 8560199058696801173524) (lf 3408193) (lf 3408193))) (node (node (lf 10537361555) (lf 1080959575597105176) (lf 10537361555) (lf 10537361555)) (node (lf 12175328519691862294538) (lf 945830694914506760) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255332403) (lf 118756382900232) (lf 8255332403) (lf 8255332403)) (node (lf 3285391) (lf 118760543928356) (lf 3285391) (lf 3285391))) (node (node (lf 10805813393) (lf 9298122869240100470812) (lf 10805813393) (lf 10805813393)) (node (lf 134704470319253) (lf 122606955348004) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315707) (lf 945830694713180168) (lf 16846315707) (lf 16846315707)) (node (lf 13087211544) (lf 107758314094640) (lf 13087211544) (lf 13087211544))))) (node (node (node (node (lf 1204359) (lf 116561320181844) (lf 14496268336) (lf 1204359)) (node (lf 126456052433064) (lf 94569275260968) (lf 126456052433064) (lf 126456052433064)) (node (lf 9076798002144061571270) (lf 14966030372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980590836) (lf 972858892767887372) (lf 16980590836) (lf 16980590836))) (node (node (lf 1206980094371930122) (lf 1008885487810838544) (lf 14496268348) (lf 1206980094371930122)) (node (lf 11289920813158002606098) (lf 981901278542774356) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 106994141370981130044981282) (lf 945863680263340100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 1098959680723779604) (lf 3326229) (lf 3326229))) (node (node (lf 15944596496403) (lf 8855446040869469945872) (lf 1044950569519480914) (lf 15944596496403)) (node (lf 4094107697) (lf 9298122896727891165262) (lf 4094107697) (lf 4094107697)) (node (lf 16846250187) (lf 127556167467100) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 93465736462372) (lf 3244363) (lf 3244363))) (node (node (lf 85837127663781805736230924) (lf 1135026961187029016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1974479) (lf 860288693293219852) (lf 1974479) (lf 1974479)) (node (lf 13724936103172250681428) (lf 74772965097480) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3391869) (lf 127550597431332) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630814725) (lf 107214598504502) (lf 891813885987225656) (lf 4630814725)) (node (lf 10920940896786848227336) (lf 9297996775047603634216) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 104576584825608357357961242) (lf 1044940128319766570) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 801717702841729036) (lf 2056431) (lf 2056431))) (node (node (lf 11611119757) (lf 6715371526736136437776) (lf 8560199085085080240196) (lf 11611119757)) (node (lf 134152768077972) (lf 138550008840312) (lf 134152768077972) (lf 134152768077972)) (node (lf 7047258149) (lf 945864786217418822) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 7453313349478921994260) (lf 3195173) (lf 3195173))) (node (node (lf 1237015) (lf 1134992876326060056) (lf 1237015) (lf 1237015)) (node (lf 11953940565910645915652) (lf 8855446081551400173658) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960527) (lf 630578718649188360) (lf 7449960527) (lf 7449960527)) (node (lf 3359063) (lf 97863783039012) (lf 3359063) (lf 3359063))) (node (node (lf 778263) (lf 783720903631814684) (lf 778263) (lf 778263)) (node (lf 102158438020456222074355730) (lf 105013292859412) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 891787497708158984) (lf 8121147447) (lf 8121147447)) (node (lf 79169333690384) (lf 8560181056392919564330) (lf 79169333690384) (lf 79169333690384)))) (node (node (node (lf 1237127) (lf 963886881576763476) (lf 9002902921859335503928) (lf 1237127)) (node (lf 129205167055019) (lf 8855446054063609479208) (lf 129205167055019) (lf 129205167055019)) (node (lf 68725718605853) (lf 860288695843356722) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056889) (lf 828739303424589836) (lf 1056889) (lf 1056889))) (node (node (lf 1187857) (lf 981879286431170576) (lf 9003056050843736145988) (lf 1187857)) (node (lf 3825655849) (lf 963865985822670894) (lf 3825655849) (lf 3825655849)) (node (lf 16577798375) (lf 118760812568650) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 7748515297854340235284) (lf 3424567) (lf 3424567))) (node (node (lf 31337759285257) (lf 116559775957016) (lf 31337759285257) (lf 31337759285257)) (node (lf 8486466157489704943750) (lf 105012487651336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722695729) (lf 972858892499451912) (lf 62129722695729) (lf 62129722695729)) (node (lf 3473761) (lf 6174507044) (lf 3473761) (lf 3473761))) (node (node (lf 1826959) (lf 8264979100320919928860) (lf 1826959) (lf 1826959)) (node (lf 46734814781461) (lf 118760074805268) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 7748524298456525225992) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 13087637528) (lf 101162317971504) (lf 13087637528) (lf 13087637528)))) (node (node (node (lf 1006739467) (lf 1080987068958376032) (lf 1044936275868319800) (lf 1006739467)) (node (lf 1360147563827027982) (lf 954863188104085558) (lf 1360147563827027982) (lf 1360147563827027982)) (node (lf 1827023) (lf 1044936275599810616) (lf 1827023) (lf 1827023)) (node (lf 3260681) (lf 118756651794444) (lf 3260681) (lf 3260681))) (node (node (lf 3422724115) (lf 7896026197850478526480) (lf 9003056051943247773766) (lf 3422724115)) (node (lf 102816351084699) (lf 1080963974181027894) (lf 102816351084699) (lf 102816351084699)) (node (lf 132506789404841) (lf 1044950569250971730) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522881) (lf 8560235087493820203028) (lf 3522881) (lf 3522881))) (node (node (lf 12550627475) (lf 1008906378532012056) (lf 12550627475) (lf 12550627475)) (node (lf 8634058124478159274122) (lf 105012488011784) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 1098953083654012936) (lf 16443662547) (lf 16443662547)) (node (lf 3482023) (lf 1098987168514752548) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 9298140883638609985564) (lf 303139) (lf 303139)) (node (lf 134704470204565) (lf 105015708942372) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 1044953869933412360) (lf 2072701) (lf 2072701)) (node (lf 878304192388087836) (lf 909835981346619440) (lf 878304192388087836) (lf 878304192388087836)))))) (node (node (node (node (node (lf 286725) (lf 1008913529384468508) (lf 1098987168514752560) (lf 286725)) (node (lf 10773348921001831055364) (lf 9298239962830412316700) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1098997070629994644) (lf 108858027065380) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 68727329366109) (lf 1098953083654471688) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10403029131) (lf 138551552344184) (lf 118760409694268) (lf 10403029131)) (node (lf 1071961176664260750) (lf 1135007173199233078) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1585337444088922144) (lf 122608700391484) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293453) (lf 1044912086612508684) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 9297996761853464100880) (lf 1044946171204436042) (lf 10134659219)) (node (lf 1126004372998078618) (lf 9298113878533520130106) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 128108541542568) (lf 14497079388) (lf 128108541542568) (lf 128108541542568)) (node (lf 3260741) (lf 118757188796436) (lf 3260741) (lf 3260741))) (node (node (lf 8043618171440365453450) (lf 1135009369000722456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13557596300) (lf 105012488142856) (lf 13557596300) (lf 13557596300)) (node (lf 16846315699) (lf 972870987127537672) (lf 16846315699) (lf 16846315699)) (node (lf 3309941) (lf 118761349333028) (lf 3309941) (lf 3309941)))) (node (node (node (lf 873778601320824964) (lf 13087637624) (lf 7248511024) (lf 873778601320824964)) (node (lf 31339370061861) (lf 7822203205952626606120) (lf 31339370061861) (lf 31339370061861)) (node (lf 123709622509781) (lf 134153237332004) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007727) (lf 76969035464716) (lf 1007727) (lf 1007727))) (node (node (lf 95118293049483) (lf 774704907478597648) (lf 7248511036) (lf 95118293049483)) (node (lf 12550824083) (lf 1008923975818674262) (lf 12550824083) (lf 12550824083)) (node (lf 1925351) (lf 107758515617860) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 891794094777827348) (lf 3522841) (lf 3522841))) (node (node (lf 10182981044251920580612) (lf 1134986279257047056) (lf 134154915053660) (lf 10182981044251920580612)) (node (lf 1441222253261226016) (lf 8855446074954330406990) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 68727060930661) (lf 134148203995228) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440975) (lf 108856349163556) (lf 3440975) (lf 3440975))) (node (node (lf 87971467575444) (lf 138546787581976) (lf 87971467575444) (lf 87971467575444)) (node (lf 1843345) (lf 909804096918732812) (lf 1843345) (lf 1843345)) (node (lf 16980549875) (lf 828737102253850632) (lf 16980549875) (lf 16980549875)) (node (lf 3383707) (lf 93464662769706) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 1008913531397734458) (lf 1098979471933276216) (lf 13221601413)) (node (lf 127555698237576) (lf 927833890268758056) (lf 127555698237576) (lf 127555698237576)) (node (lf 138003407790235) (lf 108864469516336) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958111) (lf 909804095509233676) (lf 1958111) (lf 1958111))) (node (node (lf 5301723147) (lf 8043537100045640073232) (lf 8560235113882099269700) (lf 5301723147)) (node (lf 1396180759429439538) (lf 837765196256067630) (lf 1396180759429439538) (lf 1396180759429439538)) (node (lf 7852564517) (lf 108858027245638) (lf 7852564517) (lf 7852564517)) (node (lf 3424553) (lf 9002839851673342902292) (lf 3424553) (lf 3424553))) (node (node (lf 3691175943) (lf 927833887449874456) (lf 3691175943) (lf 3691175943)) (node (lf 1630279) (lf 1080987063925211232) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 8559919828922833928200) (lf 16175194343) (lf 16175194343)) (node (lf 3359067) (lf 945857082320945188) (lf 3359067) (lf 3359067))) (node (node (lf 1319055) (lf 1080958479038808092) (lf 1319055) (lf 1319055)) (node (lf 120410953375891) (lf 122605479100436) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 1044909887320457224) (lf 16577880247) (lf 16577880247)) (node (lf 878297594512916496) (lf 945853783786012720) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 2751602697) (lf 1135023667417153620) (lf 9002920936257845018680) (lf 2751602697)) (node (lf 1053944579064422538) (lf 1134999473396580392) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12839492374438441861204) (lf 1044932977064927282) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050849) (lf 1044912086343712780) (lf 17249050849) (lf 17249050849))) (node (node (lf 10035244958226898321416) (lf 6715398548333900709904) (lf 972892981521170502) (lf 10035244958226898321416)) (node (lf 8120639529) (lf 1008901982096457774) (lf 8120639529) (lf 8120639529)) (node (lf 16577781959) (lf 1044946177043005514) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 9002893894868871446548) (lf 3506491) (lf 3506491))) (node (node (lf 10330428900450345582600) (lf 819750793317302296) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 180326886850568) (lf 882810539452432392) (lf 180326886850568) (lf 180326886850568)) (node (lf 16175194345) (lf 74770012209160) (lf 16175194345) (lf 16175194345)) (node (lf 3309923) (lf 909834881834975268) (lf 3309923) (lf 3309923))) (node (node (lf 6509830173) (lf 8043708243428550230044) (lf 6509830173) (lf 6509830173)) (node (lf 64327135043605) (lf 1044916484390510612) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 7748542312855034740744) (lf 8389615675) (lf 8389615675)) (node (lf 113262784528408) (lf 127550328635440) (lf 113262784528408) (lf 113262784528408))))) (node (node (node (node (lf 286739) (lf 1080956277062172707) (lf 1044946171204288560) (lf 286739)) (node (lf 11745435783) (lf 837764099965665320) (lf 11745435783) (lf 11745435783)) (node (lf 12618104422856248672278) (lf 115461539381284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658419804) (lf 666609713080860684) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13624270987) (lf 783705503086870544) (lf 1098986069003108412) (lf 13624270987)) (node (lf 62125695688721) (lf 1135009372222488634) (lf 62125695688721) (lf 62125695688721)) (node (lf 843877) (lf 6376095804) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 81367887282196) (lf 3457297) (lf 3457297))) (node (node (lf 12013723795) (lf 9298086833846011674640) (lf 1098989367538319434) (lf 12013723795)) (node (lf 8389107771) (lf 7896161339924160348238) (lf 8389107771) (lf 8389107771)) (node (lf 8255283307) (lf 127558315868264) (lf 8255283307) (lf 8255283307)) (node (lf 3211591) (lf 1098959680724238356) (lf 3211591) (lf 3211591))) (node (node (lf 33537050976269) (lf 1008919572671741976) (lf 33537050976269) (lf 33537050976269)) (node (lf 12322920488879339945998) (lf 666609717040283660) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867123) (lf 828737101985349640) (lf 68727597867123) (lf 68727597867123)) (node (lf 3424633) (lf 14496268324) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483101701) (lf 107214061633582) (lf 134148204101680) (lf 2483101701)) (node (lf 57728185999397) (lf 783718702192640040) (lf 57728185999397) (lf 57728185999397)) (node (lf 14564376788) (lf 882810541734133802) (lf 14564376788) (lf 14564376788)) (node (lf 14093889000144529899614) (lf 118756651335692) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 9731940485) (lf 8043483056850111528976) (lf 972886384317087812) (lf 9731940485)) (node (lf 1089973376620322962) (lf 1080983768879988826) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1925315) (lf 107764958199876) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 81370034864148) (lf 3522845) (lf 3522845))) (node (node (lf 117108525670547) (lf 819740897712504856) (lf 127550597431388) (lf 117108525670547)) (node (lf 614467) (lf 8265105231896812109908) (lf 614467) (lf 614467)) (node (lf 1639378441600868458) (lf 1099005860212703327) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162451) (lf 6174408740) (lf 3162451) (lf 3162451))) (node (node (lf 270359) (lf 7600815248872875294748) (lf 270359) (lf 270359)) (node (lf 1728595) (lf 76972190040076) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 7748461248061741924360) (lf 16980549845) (lf 16980549845)) (node (lf 3539327) (lf 8560118005998136262698) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4764803079) (lf 954876383787122766) (lf 882806688208945208) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 954855488033030184) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1126021967331803290) (lf 6376095792) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105473) (lf 76973062094860) (lf 2105473) (lf 2105473))) (node (node (lf 9731956871) (lf 9297915697060171284496) (lf 1044953873959944260) (lf 9731956871)) (node (lf 101717107957911) (lf 927837188803641390) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443547845) (lf 108864469827654) (lf 16443547845) (lf 16443547845)) (node (lf 3522863) (lf 945837291111677972) (lf 3522863) (lf 3522863))) (node (node (lf 14429642899) (lf 1080956277062172696) (lf 14429642899) (lf 14429642899)) (node (lf 56630687883271) (lf 860264503768612872) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943791) (lf 666607514862911496) (lf 16040943791) (lf 16040943791)) (node (lf 3244381) (lf 101162317971492) (lf 3244381) (lf 3244381))) (node (node (lf 1269903) (lf 8855220867485170778140) (lf 1269903) (lf 1269903)) (node (lf 8929206032956583854226) (lf 891817739512496148) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1112522164304265398) (lf 7748515291257270468616) (lf 1112522164304265398) (lf 1112522164304265398)) (node (lf 963877532305375248) (lf 882806686598234160) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 92918464454789) (lf 117660831383638) (lf 118759604584504) (lf 92918464454789)) (node (lf 11611226252) (lf 954858790057574446) (lf 11611226252) (lf 11611226252)) (node (lf 794719) (lf 882806688410271800) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 882782500026875916) (lf 3187075) (lf 3187075))) (node (node (lf 9731956877) (lf 7895990169053459496976) (lf 1044953874094161990) (lf 9731956877)) (node (lf 12416630952) (lf 1135002771931463726) (lf 12416630952) (lf 12416630952)) (node (lf 8121032807) (lf 122609103372362) (lf 8121032807) (lf 8121032807)) (node (lf 3277117) (lf 891794097328144404) (lf 3277117) (lf 3277117))) (node (node (lf 3959660571) (lf 963865983540641816) (lf 3959660571) (lf 3959660571)) (node (lf 12175328519692063694914) (lf 909832137216704520) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679251) (lf 891787497707962376) (lf 7852679251) (lf 7852679251)) (node (lf 3244397) (lf 1044942872669356068) (lf 3244397) (lf 3244397))) (node (node (lf 270353) (lf 8265096193911231774748) (lf 270353) (lf 270353)) (node (lf 119311307530389) (lf 1098983322371915796) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980599003) (lf 909801898767892488) (lf 16980599003) (lf 16980599003)) (node (lf 123151745310744) (lf 909834881834975280) (lf 123151745310744) (lf 123151745310744))))) (node (node (node (node (lf 1204357) (lf 107214598930486) (lf 1044950569250865200) (lf 1204357)) (node (lf 12282355847) (lf 981879288041783336) (lf 12282355847) (lf 12282355847)) (node (lf 119311441748119) (lf 14967046180) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754468946164) (lf 7305577262904345001996) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1155085) (lf 954842291477086224) (lf 118761349333052) (lf 1155085)) (node (lf 7583703057) (lf 1080977171810222158) (lf 7583703057) (lf 7583703057)) (node (lf 876647) (lf 891820484734795844) (lf 876647) (lf 876647)) (node (lf 3227925) (lf 81370034765844) (lf 3227925) (lf 3227925))) (node (node (lf 14161436819) (lf 8855401004873196158992) (lf 1044950569250947154) (lf 14161436819)) (node (lf 1564859) (lf 8043744299713359953998) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 134154915668084) (lf 7181262891) (lf 7181262891)) (node (lf 3457353) (lf 93461709930532) (lf 3457353) (lf 3457353))) (node (node (lf 85837127537679366701088780) (lf 1008923970718318616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13893165199) (lf 860280996711710732) (lf 13893165199) (lf 13893165199)) (node (lf 66528306045013) (lf 909801896485978120) (lf 66528306045013) (lf 66528306045013)) (node (lf 3187075) (lf 127550328897572) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 981891933365026870) (lf 972885283597484082) (lf 4630618117)) (node (lf 57727649128457) (lf 8264979106917989695528) (lf 57727649128457) (lf 57727649128457)) (node (lf 51133398278219) (lf 122610043404330) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 6789167508031340363788) (lf 2105567) (lf 2105567))) (node (node (lf 95118293049477) (lf 9297861653864642740240) (lf 9002902928456405270596) (lf 95118293049477)) (node (lf 16443187349) (lf 1135030262943416416) (lf 16443187349) (lf 16443187349)) (node (lf 7315726437) (lf 1098986069003329604) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 828743699323617300) (lf 3490079) (lf 3490079))) (node (node (lf 14295474325) (lf 1008892084880637976) (lf 14295474325) (lf 14295474325)) (node (lf 1663171) (lf 1008922872817385556) (lf 1663171) (lf 1663171)) (node (lf 7584211051) (lf 6272523563778688778248) (lf 7584211051) (lf 7584211051)) (node (lf 3293523) (lf 97860561813540) (lf 3293523) (lf 3293523))) (node (node (lf 221199) (lf 8855193845887406506012) (lf 221199) (lf 221199)) (node (lf 102157552558725185994768402) (lf 105012756578316) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147507) (lf 828737105475076104) (lf 8121147507) (lf 8121147507)) (node (lf 13087211555) (lf 8560172049193664806954) (lf 13087211555) (lf 13087211555)))) (node (node (node (lf 13355786375) (lf 1080977173353726030) (lf 972886383511781432) (lf 13355786375)) (node (lf 102815948431499) (lf 8855419032465845207080) (lf 102815948431499) (lf 102815948431499)) (node (lf 53332555816989) (lf 7248535600) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056893) (lf 7305739392490930634764) (lf 1056893) (lf 1056893))) (node (node (lf 11745222791) (lf 927836090902626320) (lf 107759388033092) (lf 11745222791)) (node (lf 16577388723) (lf 954858786567913518) (lf 16577388723) (lf 16577388723)) (node (lf 7986815079) (lf 1098987168514957382) (lf 7986815079) (lf 7986815079)) (node (lf 3309875) (lf 81371108704276) (lf 3309875) (lf 3309875))) (node (node (lf 963870385950048390) (lf 100067101294616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 963883583311200390) (lf 1004384089891045384) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8855513644349823500462) (lf 7305577260705321746440) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375457) (lf 111055640952868) (lf 3375457) (lf 3375457))) (node (node (lf 1564823) (lf 819740902141902876) (lf 1564823) (lf 1564823)) (node (lf 64327672045651) (lf 1004413777510744084) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515496) (lf 882780301003620360) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 107212048367632) (lf 118759604289584) (lf 107212048367632) (lf 107212048367632)))) (node (node (node (lf 92368641532038) (lf 119854821228579) (lf 1044936275599786040) (lf 92368641532038)) (node (lf 1360113478899417102) (lf 95669055324206) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1843423) (lf 122610043519032) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 9002920912068589207564) (lf 3285391) (lf 3285391))) (node (node (lf 10805715081) (lf 783705508053106704) (lf 108858899660870) (lf 10805715081)) (node (lf 67624059232307) (lf 8265123229802647207990) (lf 67624059232307) (lf 67624059232307)) (node (lf 7584161833) (lf 122610043732050) (lf 7584161833) (lf 7584161833)) (node (lf 3440961) (lf 9002920916466635718676) (lf 3440961) (lf 3440961))) (node (node (lf 10537361547) (lf 95665565057048) (lf 10537361547) (lf 10537361547)) (node (lf 14698537163) (lf 118760074706952) (lf 14698537163) (lf 14698537163)) (node (lf 7718199347) (lf 74772964999176) (lf 7718199347) (lf 7718199347)) (node (lf 3375473) (lf 108857825738788) (lf 3375473) (lf 3375473))) (node (node (lf 15100813469) (lf 8265123215508996046876) (lf 15100813469) (lf 15100813469)) (node (lf 134704738771141) (lf 12818186276) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846250203) (lf 8560235080896750436360) (lf 16846250203) (lf 16846250203)) (node (lf 138551552344088) (lf 1044942872669356080) (lf 138551552344088) (lf 138551552344088))))) (node (node (node (node (lf 1597575) (lf 117660831809622) (lf 127557845188656) (lf 1597575)) (node (lf 126455515512966) (lf 1135001675372658728) (lf 126455515512966) (lf 126455515512966)) (node (lf 8191327264458147414166) (lf 127556167467044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17181942004) (lf 666609716838957068) (lf 17181942004) (lf 17181942004))) (node (node (lf 1206980094170578948) (lf 1080943082922508304) (lf 127557845188668) (lf 1206980094170578948)) (node (lf 11289920815357025861650) (lf 1008922876307046484) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1892581) (lf 1004418178778546244) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 9002776801278559600660) (lf 3375385) (lf 3375385))) (node (node (lf 15944596496389) (lf 1008885489422041104) (lf 9003056058540317540434) (lf 15944596496389)) (node (lf 4094042145) (lf 8265123242996786741326) (lf 4094042145) (lf 4094042145)) (node (lf 16846250155) (lf 127550328922204) (lf 16846250155) (lf 16846250155)) (node (lf 3260747) (lf 97859890708516) (lf 3260747) (lf 3260747))) (node (node (lf 86322065875085) (lf 123153356161048) (lf 86322065875085) (lf 86322065875085)) (node (lf 1695889) (lf 882810539720867852) (lf 1695889) (lf 1695889)) (node (lf 13724918087124272316500) (lf 1044909887320358920) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3416479) (lf 1099005860212703268) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 1135014320695902262) (lf 118759604322360) (lf 9463472261)) (node (lf 12416524425) (lf 7896134297435675148328) (lf 12416524425) (lf 12416524425)) (node (lf 104576584825608357357895706) (lf 1098971775352168490) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056415) (lf 828739301008605196) (lf 2056415) (lf 2056415))) (node (node (lf 6346382602072256233604) (lf 6862945479326081286160) (lf 909834884116725828) (lf 6346382602072256233604)) (node (lf 134152768077972) (lf 7822239238048180518958) (lf 134152768077972) (lf 134152768077972)) (node (lf 7852630117) (lf 945864779774967878) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 972878684514353172) (lf 3227941) (lf 3227941))) (node (node (lf 3691192343) (lf 94569274605592) (lf 3691192343) (lf 3691192343)) (node (lf 15369674949) (lf 1008926171352268890) (lf 15369674949) (lf 15369674949)) (node (lf 7449927759) (lf 7231754255613330292744) (lf 7449927759) (lf 7449927759)) (node (lf 3408215) (lf 101159096746020) (lf 3408215) (lf 3408215))) (node (node (lf 778255) (lf 819749700650844188) (lf 778255) (lf 778255)) (node (lf 120410953392339) (lf 81370236092436) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986798679) (lf 909801896486076424) (lf 7986798679) (lf 7986798679)) (node (lf 107212047581200) (lf 891806191956049962) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 13355901063) (lf 981901280086278228) (lf 972888582535069752) (lf 13355901063)) (node (lf 837765199746654346) (lf 1008898683561574440) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 68725987057749) (lf 882803389875388466) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657969249) (lf 8560117989505461846028) (lf 8657969249) (lf 8657969249))) (node (node (lf 26939175854093) (lf 1008900884195442704) (lf 1098986069003436100) (lf 26939175854093)) (node (lf 3825655833) (lf 8265123225404600696878) (lf 3825655833) (lf 3825655833)) (node (lf 15638257863) (lf 122610043666506) (lf 15638257863) (lf 15638257863)) (node (lf 3506487) (lf 972885281584218132) (lf 3506487) (lf 3506487))) (node (node (lf 10330320810210796666888) (lf 123156845821976) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7047012421) (lf 860288693024784392) (lf 7047012421) (lf 7047012421)) (node (lf 70926084186161) (lf 666607517815701512) (lf 70926084186161) (lf 70926084186161)) (node (lf 3490145) (lf 127550328635428) (lf 3490145) (lf 3490145))) (node (node (lf 8191210140627507527822) (lf 8855274910680699322396) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 64327135158293) (lf 118757188689940) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710125199416) (lf 972886380290555912) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 100059182293016) (lf 1098979471933243440) (lf 100059182293016) (lf 100059182293016)))) (node (node (node (lf 2885787659) (lf 123158389522528) (lf 9003056044246666379320) (lf 2885787659)) (node (lf 1360147563759878158) (lf 963870387358842934) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1843297) (lf 101162318291000) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 1044953870201847820) (lf 3293449) (lf 3293449))) (node (node (lf 5570207763) (lf 8855256889685120040976) (lf 1098987168515063878) (lf 5570207763)) (node (lf 138001260109995) (lf 9298239977124063477814) (lf 138001260109995) (lf 138001260109995)) (node (lf 132506789388457) (lf 115455969452114) (lf 132506789388457) (lf 132506789388457)) (node (lf 3547567) (lf 945837292856688660) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 100063611633688) (lf 14698111123) (lf 14698111123)) (node (lf 1663173) (lf 74773166784520) (lf 1663173) (lf 1663173)) (node (lf 16443662515) (lf 765686706665242632) (lf 16443662515) (lf 16443662515)) (node (lf 3506545) (lf 118760812396580) (lf 3506545) (lf 3506545))) (node (node (lf 352291) (lf 8855446047466539712540) (lf 352291) (lf 352291)) (node (lf 1098997070630109380) (lf 107764957872164) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727732084829) (lf 118756383490056) (lf 68727732084829) (lf 68727732084829)) (node (lf 927848736091652124) (lf 118760543928368) (lf 927848736091652124) (lf 927848736091652124)))))) (node (node (node (node (node (lf 548869) (lf 107212853674012) (lf 945866977925742640) (lf 548869)) (node (lf 10773348921001831055364) (lf 1134992876326813724) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1761367) (lf 111063492804644) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 1044909887589253128) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11476770955) (lf 702640708586242064) (lf 107758314094652) (lf 11476770955)) (node (lf 3288719401) (lf 1008908582655885370) (lf 3288719401) (lf 3288719401)) (node (lf 17248821465) (lf 108864469516348) (lf 17248821465) (lf 17248821465)) (node (lf 3326221) (lf 1098955282677858316) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 7896134284241535614992) (lf 1098989367538188362) (lf 10403094675)) (node (lf 1126004372998013082) (lf 9298167921729048674362) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 131957033582760) (lf 14496292956) (lf 131957033582760) (lf 131957033582760)) (node (lf 3293509) (lf 1098997066267262996) (lf 3293509) (lf 3293509))) (node (node (lf 1286173) (lf 954876376337989656) (lf 1286173) (lf 1286173)) (node (lf 1695823) (lf 74774039224328) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 8560054936911655288840) (lf 16309182643) (lf 16309182643)) (node (lf 3342709) (lf 115454895603748) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1089541) (lf 954870335063883822) (lf 134148203970608) (lf 1089541)) (node (lf 26940786647049) (lf 7895990182247599030312) (lf 26940786647049) (lf 26940786647049)) (node (lf 123159866687700) (lf 134148203995172) (lf 123159866687700) (lf 123159866687700)) (node (lf 1007711) (lf 828739301008506892) (lf 1007711) (lf 1007711))) (node (node (lf 10537246859) (lf 6420169578360718196752) (lf 127550597431356) (lf 10537246859)) (node (lf 16308986035) (lf 1080981569856733270) (lf 16308986035) (lf 16308986035)) (node (lf 1990887) (lf 122608700588100) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 909808493555744788) (lf 3375389) (lf 3375389))) (node (node (lf 10182981046450943836164) (lf 756690501989793816) (lf 127557845221480) (lf 10182981046450943836164)) (node (lf 1597507) (lf 1008919574282502222) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314408036) (lf 134155384815708) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457359) (lf 111055640854564) (lf 3457359) (lf 3457359))) (node (node (lf 87971467575436) (lf 774711505353768988) (lf 87971467575436) (lf 87971467575436)) (node (lf 1974417) (lf 945832893937762316) (lf 1974417) (lf 1974417)) (node (lf 16443662549) (lf 7231952413996934955016) (lf 16443662549) (lf 16443662549)) (node (lf 3441023) (lf 1044928579018031146) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221666949) (lf 1080971125435793466) (lf 7305793459875714990136) (lf 13221666949)) (node (lf 1400875) (lf 9298086847040151207976) (lf 1400875) (lf 1400875)) (node (lf 1126021967331868874) (lf 122608834625584) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1958079) (lf 118756651433996) (lf 1958079) (lf 1958079))) (node (node (lf 5301723143) (lf 8264898028930557345808) (lf 945863681135755332) (lf 5301723143)) (node (lf 11437512781245968695318) (lf 7822347324439237607470) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6778560549) (lf 122608834805830) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 882786895388966932) (lf 3162411) (lf 3162411))) (node (node (lf 5838659591) (lf 954855485616750616) (lf 5838659591) (lf 5838659591)) (node (lf 5839118407) (lf 9298240000213807661152) (lf 5839118407) (lf 5839118407)) (node (lf 16175194319) (lf 630578721870413832) (lf 16175194319) (lf 16175194319)) (node (lf 3391835) (lf 118759604289572) (lf 3391835) (lf 3391835))) (node (node (lf 1564833) (lf 94568469954588) (lf 1564833) (lf 1564833)) (node (lf 8929206034056162730178) (lf 882810540257738772) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781975) (lf 74774038937608) (lf 16577781975) (lf 16577781975)) (node (lf 878304191582781456) (lf 97862709297200) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 2751668233) (lf 981902379597906006) (lf 972892980581646392) (lf 2751668233)) (node (lf 11611226252) (lf 819750801236213806) (lf 11611226252) (lf 11611226252)) (node (lf 12839366271999406669852) (lf 105015708975160) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17248952545) (lf 76973062193164) (lf 17248952545) (lf 17248952545))) (node (node (lf 10035244966473436872716) (lf 6862972500923845558288) (lf 945864779573641286) (lf 10035244966473436872716)) (node (lf 8120639513) (lf 9298167915131978907694) (lf 8120639513) (lf 8120639513)) (node (lf 2023655) (lf 1044946171204460618) (lf 2023655) (lf 2023655)) (node (lf 3522875) (lf 972886381095862292) (lf 3522875) (lf 3522875))) (node (node (lf 1269787) (lf 837765192095219736) (lf 1269787) (lf 1269787)) (node (lf 180326886834184) (lf 882780300131205128) (lf 180326886834184) (lf 180326886834184)) (node (lf 17248952553) (lf 828737101985251336) (lf 17248952553) (lf 17248952553)) (node (lf 3342691) (lf 945863679390810148) (lf 3342691) (lf 3342691))) (node (node (lf 2214797329) (lf 8265069172313467502620) (lf 2214797329) (lf 2214797329)) (node (lf 12544308438262509764628) (lf 105013293449236) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8255135803) (lf 972888579313844232) (lf 8255135803) (lf 8255135803)) (node (lf 116561319460888) (lf 7248248880) (lf 116561319460888) (lf 116561319460888))))) (node (node (node (node (lf 77978150488493595035746308) (lf 92367030124579) (lf 111057922768944) (lf 77978150488493595035746308)) (node (lf 15503581353) (lf 927836092513239080) (lf 15503581353) (lf 15503581353)) (node (lf 12618104422856248573974) (lf 122609640030244) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658288700) (lf 666609713886167052) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11476885643) (lf 819734300642705424) (lf 118760543928380) (lf 11476885643)) (node (lf 3288670225) (lf 954876382243618894) (lf 3288670225) (lf 3288670225)) (node (lf 876645) (lf 127556167467068) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 882786895388770324) (lf 3490065) (lf 3490065))) (node (node (lf 14161207443) (lf 8265096187314162008080) (lf 118761349414994) (lf 14161207443)) (node (lf 68723570860061) (lf 8043735292514105196622) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742795) (lf 14497079404) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 1044916484659019796) (lf 3293511) (lf 3293511))) (node (node (lf 51129237020685) (lf 113257751363608) (lf 51129237020685) (lf 51129237020685)) (node (lf 12322920488879339913230) (lf 1004384090159480844) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528306159701) (lf 74770817613832) (lf 66528306159701) (lf 66528306159701)) (node (lf 3449251) (lf 127557845188644) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 1135014320159031342) (lf 7231952437086679138354) (lf 4630585349)) (node (lf 57727112224777) (lf 9297942731852075089960) (lf 57727112224777) (lf 57727112224777)) (node (lf 15034163414) (lf 882798991828877354) (lf 15034163414) (lf 15034163414)) (node (lf 2105595) (lf 76971988254732) (lf 2105595) (lf 2105595))) (node (node (lf 95118293082253) (lf 8264843985735028801552) (lf 891820484533469252) (lf 95118293082253)) (node (lf 12416606357) (lf 1135026964408533082) (lf 12416606357) (lf 12416606357)) (node (lf 1990851) (lf 107759388057668) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 1044916484390125588) (lf 3359007) (lf 3359007))) (node (node (lf 14295408787) (lf 837755296490422296) (lf 1099005860212703324) (lf 14295408787)) (node (lf 680003) (lf 8265123246295321624660) (lf 680003) (lf 680003)) (node (lf 1639378441399517284) (lf 134148204101727) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3195219) (lf 127550328537124) (lf 3195219) (lf 3195219))) (node (node (lf 270351) (lf 7895963154052764991516) (lf 270351) (lf 270351)) (node (lf 50033618231379) (lf 122604942491660) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443547861) (lf 972878683709046792) (lf 16443547861) (lf 16443547861)) (node (lf 13086515224) (lf 828755797172748330) (lf 13086515224) (lf 13086515224)))) (node (node (node (lf 9597689991) (lf 963883583041880142) (lf 8560172056890246201400) (lf 9597689991)) (node (lf 102816082665643) (lf 8855401018067335692328) (lf 102816082665643) (lf 102816082665643)) (node (lf 9224371956382669815962) (lf 14966030384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067577) (lf 1098955282677366796) (lf 8658067577) (lf 8658067577))) (node (node (lf 11745239183) (lf 783720902826508304) (lf 118760410021956) (lf 11745239183)) (node (lf 12416639127) (lf 7896161322331974303790) (lf 12416639127) (lf 12416639127)) (node (lf 134155989721284) (lf 108858899685446) (lf 134155989721284) (lf 134155989721284)) (node (lf 3211569) (lf 118757188403220) (lf 3211569) (lf 3211569))) (node (node (lf 12282159239) (lf 92367030124568) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821735768159698950) (lf 630578720997998600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911055) (lf 6789068426640514777096) (lf 16040911055) (lf 16040911055)) (node (lf 3277149) (lf 1098979471933243428) (lf 3277149) (lf 3277149))) (node (node (lf 1564827) (lf 783712105122873372) (lf 1564827) (lf 1564827)) (node (lf 8929206034056095482002) (lf 891794096455729172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393833) (lf 972885280778911752) (lf 66528440393833) (lf 66528440393833)) (node (lf 981891930814890000) (lf 891813885987192880) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 79174032212100) (lf 1135024766928781398) (lf 1044953873154637880) (lf 79174032212100)) (node (lf 11611226252) (lf 963865989312331822) (lf 11611226252) (lf 11611226252)) (node (lf 778331) (lf 891817741928415288) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 972886380558991372) (lf 3219847) (lf 3219847))) (node (node (lf 9731956873) (lf 8043564121643404345360) (lf 118760544239686) (lf 9731956873)) (node (lf 1531963) (lf 7822347328837284118582) (lf 1531963) (lf 1531963)) (node (lf 8121032805) (lf 1098989372571549770) (lf 8121032805) (lf 8121032805)) (node (lf 3350935) (lf 9002902902068126203924) (lf 3350935) (lf 3350935))) (node (node (lf 6107144219) (lf 981880382318559256) (lf 6107144219) (lf 6107144219)) (node (lf 12175256455500754599946) (lf 909801897895477256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679219) (lf 909801896485879816) (lf 7852679219) (lf 7852679219)) (node (lf 3309933) (lf 107759387836452) (lf 3309933) (lf 3309933))) (node (node (lf 6509830161) (lf 9298113862040845713436) (lf 6509830161) (lf 6509830161)) (node (lf 134704470319301) (lf 1099000914557960212) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980598971) (lf 9002920909869565952008) (lf 16980598971) (lf 16980598971)) (node (lf 123158389325848) (lf 945863679390810160) (lf 123158389325848) (lf 123158389325848))))) (node (node (node (node (lf 1597573) (lf 107214867365946) (lf 115455969345584) (lf 1597573)) (node (lf 15503646895) (lf 1008900885806055464) (lf 15503646895) (lf 15503646895)) (node (lf 135804250415303) (lf 12818546724) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754468946164) (lf 7453151215494289850380) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 9887580933094851559428) (lf 963849490866044944) (lf 1044950569250865212) (lf 9887580933094851559428)) (node (lf 11216124826914795094032) (lf 113261241368654) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 942187) (lf 909834889686761540) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 1044916484390027284) (lf 3277077) (lf 3277077))) (node (node (lf 7748434236364146507923) (lf 8265123208911926280208) (lf 115455969427538) (lf 7748434236364146507923)) (node (lf 1564855) (lf 8265105228598277226574) (lf 1564855) (lf 1564855)) (node (lf 16040943819) (lf 134154915053663) (lf 16040943819) (lf 16040943819)) (node (lf 3490121) (lf 93462515236900) (lf 3490121) (lf 3490121))) (node (node (lf 85837127663781805736280084) (lf 1008926169741606936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8781650092016033906830) (lf 105012756086796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 945830694041813000) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3219847) (lf 7248511012) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 1008913531129298998) (lf 882803390747803698) (lf 2483200005)) (node (lf 57728185999369) (lf 8855274917277769089064) (lf 57728185999369) (lf 57728185999369)) (node (lf 67626206978123) (lf 93464864456746) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105535) (lf 7305676342096147333132) (lf 2105535) (lf 2105535))) (node (node (lf 10537246853) (lf 774711504548462608) (lf 972888583340376132) (lf 10537246853)) (node (lf 12349489300) (lf 131952939040880) (lf 12349489300) (lf 12349489300)) (node (lf 7852597349) (lf 909835989198389318) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 7231952420594004721684) (lf 3522847) (lf 3522847))) (node (node (lf 14295408773) (lf 1080949679992307736) (lf 14295408773) (lf 14295408773)) (node (lf 1728707) (lf 9298167936022699835476) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 630578717843881992) (lf 7584211023) (lf 7584211023)) (node (lf 3342675) (lf 118759201587236) (lf 3342675) (lf 3342675))) (node (node (lf 778267) (lf 756690507358601244) (lf 778267) (lf 778267)) (node (lf 102158438002440724053245970) (lf 76973062479884) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147495) (lf 9002839845076273135624) (lf 8121147495) (lf 8121147495)) (node (lf 138551552344099) (lf 882798992701292586) (lf 138551552344099) (lf 138551552344099)))) (node (node (node (lf 1171591) (lf 113262784872526) (lf 8560181064089500958776) (lf 1171591)) (node (lf 129205167038635) (lf 981877085797302312) (lf 129205167038635) (lf 129205167038635)) (node (lf 68725718605909) (lf 134153237332016) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034801) (lf 7453313345080875483148) (lf 8658034801) (lf 8658034801))) (node (node (lf 13892968591) (lf 954857688666898448) (lf 1098986069003305028) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 8265105211006091182126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274567) (lf 945866978798223434) (lf 7047274567) (lf 7047274567)) (node (lf 3326259) (lf 1098959680723976212) (lf 3326259) (lf 3326259))) (node (node (lf 31337759301653) (lf 102266124582936) (lf 31337759301653) (lf 31337759301653)) (node (lf 1035941177349128326) (lf 105012487553032) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974385) (lf 7453151213295266594824) (lf 1974385) (lf 1974385)) (node (lf 3408225) (lf 115454224334884) (lf 3408225) (lf 3408225))) (node (node (lf 1826967) (lf 7600896313666168111132) (lf 1826967) (lf 1826967)) (node (lf 51132995624981) (lf 945837291984273428) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259515448) (lf 9002893888271801679880) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 1135014318145765392) (lf 101161244229680) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 92368641532036) (lf 119859854639194) (lf 101162318266424) (lf 92368641532036)) (node (lf 1360147563827028010) (lf 1135002775152721966) (lf 1360147563827028010) (lf 1360147563827028010)) (node (lf 1827035) (lf 101161445851192) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 972892977628856332) (lf 3318163) (lf 3318163))) (node (node (lf 720655664502898824) (lf 9297942718657935556624) (lf 1098987168514932806) (lf 720655664502898824)) (node (lf 11585104750433446281242) (lf 8855446061760190873654) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8121032745) (lf 115455097012306) (lf 8121032745) (lf 8121032745)) (node (lf 3473729) (lf 972892978165727252) (lf 3473729) (lf 3473729))) (node (node (lf 12550643867) (lf 1135002771930857496) (lf 12550643867) (lf 12550643867)) (node (lf 15772377291) (lf 118756383383560) (lf 15772377291) (lf 15772377291)) (node (lf 16577896691) (lf 1044909887320260616) (lf 16577896691) (lf 16577896691)) (node (lf 3441009) (lf 1044943972181000228) (lf 3441009) (lf 3441009))) (node (node (lf 15100813457) (lf 8855419025868775440412) (lf 15100813457) (lf 15100813457)) (node (lf 119311307415701) (lf 105015306240036) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846250171) (lf 945830695786921992) (lf 16846250171) (lf 16846250171)) (node (lf 107213927710748) (lf 107759387836464) (lf 107213927710748) (lf 107213927710748))))) (node (node (node (node (lf 1204363) (lf 119859855065178) (lf 14496399408) (lf 1204363)) (node (lf 126456052383878) (lf 6715398561528040243240) (lf 126456052383878) (lf 126456052383878)) (node (lf 9076798002144061571222) (lf 127550328922148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056887) (lf 8559955859918876213260) (lf 1056887) (lf 1056887))) (node (node (lf 1206980094371930116) (lf 79172890460176) (lf 14496399420) (lf 1206980094371930116)) (node (lf 12550856883) (lf 1080980470345105492) (lf 12550856883) (lf 12550856883)) (node (lf 1925349) (lf 118760409915460) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 828743699055116308) (lf 3408153) (lf 3408153))) (node (node (lf 46731190542357) (lf 9298167898639304491024) (lf 1098993765584830546) (lf 46731190542357)) (node (lf 8657543217) (lf 8855419053356566134862) (lf 8657543217) (lf 8657543217)) (node (lf 15772246187) (lf 12818677852) (lf 15772246187) (lf 15772246187)) (node (lf 3293515) (lf 101158828245028) (lf 3293515) (lf 3293515))) (node (node (lf 88521223348365) (lf 1135030259721961496) (lf 88521223348365) (lf 88521223348365)) (node (lf 16175079631) (lf 882782499154460684) (lf 16175079631) (lf 16175079631)) (node (lf 13724936101522781798484) (lf 74774038839304) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3441021) (lf 134148204101668) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000343173) (lf 927848738104918074) (lf 101161244262456) (lf 10000343173)) (node (lf 15637881001) (lf 8043708250025619996712) (lf 15637881001) (lf 15637881001)) (node (lf 138003407855819) (lf 107764957872176) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 76969840869388) (lf 2056383) (lf 2056383))) (node (node (lf 1171471) (lf 7600815242275805528080) (lf 9002920942854914785348) (lf 1171471)) (node (lf 16376021140) (lf 8855256906177794457646) (lf 16376021140) (lf 16376021140)) (node (lf 7315693637) (lf 118760544133190) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 828743701471100948) (lf 3260709) (lf 3260709))) (node (node (lf 5838675991) (lf 783718697226534936) (lf 5838675991) (lf 5838675991)) (node (lf 14295801989) (lf 9298167939321234718810) (lf 14295801989) (lf 14295801989)) (node (lf 7449927727) (lf 7748263089678137262088) (lf 7449927727) (lf 7449927727)) (node (lf 3424599) (lf 882806686598234148) (lf 3424599) (lf 3424599))) (node (node (lf 10551960966120767406094) (lf 927836091707932700) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 133605092925651) (lf 122605478903828) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986798647) (lf 945830694041911304) (lf 7986798647) (lf 7986798647)) (node (lf 878287698908119056) (lf 8560199070791429079082) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 1630343) (lf 1008922877850550356) (lf 909828285973217336) (lf 1630343)) (node (lf 1053944579064430763) (lf 9298167911833444024360) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 53332555767837) (lf 891810589130145842) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056881) (lf 828739304498331660) (lf 1056881) (lf 1056881))) (node (node (lf 26939175854089) (lf 1080958478233501712) (lf 972888583474593862) (lf 26939175854089)) (node (lf 8120639543) (lf 8855419035764380090414) (lf 8120639543) (lf 8120639543)) (node (lf 1908967) (lf 111063492952138) (lf 1908967) (lf 1908967)) (node (lf 3522871) (lf 882786896999645204) (lf 3522871) (lf 3522871))) (node (node (lf 10330428900450345598996) (lf 131952938975256) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4765294601) (lf 828737104602660872) (lf 4765294601) (lf 4765294601)) (node (lf 13577380161132323242088) (lf 8559955857719852957704) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3514795) (lf 7248248868) (lf 3514795) (lf 3514795))) (node (node (lf 2214830105) (lf 837755300651417628) (lf 2214830105) (lf 2214830105)) (node (lf 64327672045637) (lf 122610043224084) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 891787499184635912) (lf 2056315) (lf 2056315)) (node (lf 100060054863896) (lf 107756703416368) (lf 100060054863896) (lf 100060054863896)))) (node (node (node (lf 5033271307) (lf 1135030264486920288) (lf 1098979471933669432) (lf 5033271307)) (node (lf 11745452175) (lf 1008906383632629814) (lf 11745452175) (lf 11745452175)) (node (lf 1585337444088922204) (lf 1098983324787834936) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3178765) (lf 118756651925516) (lf 3178765) (lf 3178765))) (node (node (lf 5570224147) (lf 819734305072136208) (lf 945866978596896842) (lf 5570224147)) (node (lf 138001260044443) (lf 1135007169977974838) (lf 138001260044443) (lf 138001260044443)) (node (lf 131957033582820) (lf 122609640243282) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178821) (lf 9002956945263654748180) (lf 3178821) (lf 3178821))) (node (node (lf 12550627467) (lf 1135007169977434136) (lf 12550627467) (lf 12550627467)) (node (lf 1663117) (lf 122604674056200) (lf 1663117) (lf 1663117)) (node (lf 16577880275) (lf 7231889363602151653384) (lf 16577880275) (lf 16577880275)) (node (lf 3539313) (lf 111056849027108) (lf 3539313) (lf 3539313))) (node (node (lf 417827) (lf 1008892086491807772) (lf 417827) (lf 417827)) (node (lf 972894631594852500) (lf 107758515421220) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 68727732019293) (lf 1098997065461956616) (lf 68727732019293) (lf 68727732019293)) (node (lf 954870333855924252) (lf 108857825738800) (lf 954870333855924252) (lf 954870333855924252)))))))
set_option maxRecDepth 524288 in
private def p32019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48061278302853707fc14d43cb866e042c1e551ff8bde0c12748d1ff1d220f4c74a51ff87c20f6c7c351fd866e0f2a33ec7530cf947ee01f8072a3f30ccc26e8356a3ef137c10d51678ac61b268b386c8a3eb030413d4307862a0c1a8f9c3150bde0c1a8f8c177034d47be28f809304c509260fe807d049147b62a8854d096143b687690cd06c242b2876c36306be43b28f5c03523d312fc19d47078ea61c1a8f3c0fd006e0f748c4917f02491a663a98698a3cb1c2434dc6ef0d3538166f98e0507b237428a6c4e92299478e29c80c10eaa1e94364827aa3c31954190448388da197424151df897a00b48d44769897a1da28eec4c10a2207f403e919f0496476e8b186b8a3b3020412546d38f2a1b4a8ebd1d7098a130486e51d79ede12f47b84701822a0f3a339c6730e014756165914ca3a711e40a6802502e607728e8c7a50d91473e2368483032a47363ab86a98f3a1aa28e5c56322ce1c8a8e3c5eb0bd212c28dec4c90a0146b62f68618a34f05bc21e519b8df21d763af875ca0e707c41925067808645ac012448b8bce05c417b41ab88ea122a0d4c1a9038206aa3b6c49b20ce14ba33cc0fb024d081e25d82068cef023c25484a504ca05ec01246758d7619ce3cb8678840b12cc102906f09963d1c82581fb0076082436086770e0e081483784cb20960ca47a3803b0992469c83942058cea36bc7a3822f238e46b482e84b320e2143c89f86bd0ce61db4102919b0a5108168388205237a41ca8e4c5ef0c95471e0168f46a38b198c30951ada35a470e1be904aa37f46bc35e51ad8cea0d8c6d751ab8e761e9434e51a18c0a14ba33ac67520e14666114913e8ceb19d47a34fab894612741ab46758cea081427584cf23323eaa8cec49b20cf1dac3ca87629f5719d482e80891cb2024c7d5851103f612cc8d0919d0d7940c62ad852a8ceb0814839805309463d1c8d6904b0082009481891ab0ce940c62b6856f20ce045481846759e8e46fc75e8037040a41cc0fd84b3040e1afc33a878320e241b48e0c60507c6167a8dfcf47040a41cc02984a3235a412c0208025021240c42b784b320e24704101810b20ce46fc1ea906c840707ec10151c1a3563d1a8cfc1fb233d46fe35f86750f06167c8dec60520d946ee287852aa35b3d1c01d832903f6081483984b3237600fc75e91ad231946ee7a3803b03f6014c10290730966128c01291bb235b1c1c33b86c1235946ee194918d06763af41ec810b20cd46e6288852aa36f02f40ce819f03b946d61ae904aa36714bc8d8c703235f1e243b651a58c0e167a102c2051e8e1334825803b03f612cc8d291ada356081a102c4cd040a412a8d5c2291fa946968d28ebd099a412c264906f094612746398c7506ba0d8c82a8daf00aa0d5c01f8395004a45ac07a806ea34b1b0433b8707099a412c8d283e120d946967a384cd209600ec19484b306751c6633a87830b3d19b62e5815305ad0816336905d234a1c1c33b86c10e0619cc34080891cb21c642598079040a0262336c719096619b438386770d8246aa38cc035005e46b2336c3290966127403c8021003246bc83984c920e241bc7a3850f06ba41541ab838706e21c6433686b90ed644fc27a852aa35f0ca48d3c4b3234e0cea8d6cdaf232239628d5cf47235307ec10451a5865212cc0448e59006a0cec8d2905506ba41bc2649073234f0f7c83651a5893a008400c91a4a3471c643ca86fea33b19cc3b6919c840b022472c803501263eac0fe91a3040a3d1a8d2c39106ad468e06d80190026088c03280711b5d46867a3919f806608228ccd0710a1e0cb47a384cd20e612cc25080790042007c8cc8ebd233e41b4302916d0ed619b438c8373086610d41e69066a33f41c4287832d099a41cc25983f120da419c302843522da45641b95199a3320e0c72c519d8a56466e2ad8fd4a33300dc266907300f207ec8c486bd0ce641b43409197831e02728cac019002601ba8c9c7190f2a1ae28c8c0190026463e078806ea31b130c01c83e50675462e1ee80fd024d46262628208a30f172c0a9841ea30b07940df84810d5e1e943aa5183865e15b407e83b8a303049c8bfc6bf0d2f1dcc34b517d8e321e5433f517b831e027a8bcc13f0b7245de0b191758bb645ce351875f0f2145c609e85bb0592176c8b7c6d90f4a1e2a03bc5ed089501d603b801100e914c626f823f059e016c10f452d8a62123c296516d8a1e14ba8b5c107020a07728aec3190509187623d8553072d186e30d862f0c39455e003800122b91c3e3a9870e8d8f455c36351698c5a158c3d191678f4a1dd28b2c7950e311c2e336870aa2c71e543635161800a0004288824a8ed3181c29747338cea1cca337c66f0ed11c36337870ca2bf0e64218515d8a1e0dc28adc52f22b31c648abc7950ed51c7e33b871ea2ab0fdc8a9c331068545463ad868d8ef61a320a6c14d02a200920a5c14f029600928a7c0c1051203a28a6c05f043d452e37087a50f314526035806d0049451e82583d320cd45160e181cb034d450e00e84a9044145060e281cd034d37761ae83631bb944fe0fd8204a27b18dc317817706091f163e2882b05121f4a89dc28b052a239a3e2c28b052a1f1289cc05700b6077289bc28b052a23d2706d137227200a40168e0ca27344dc6a580331a6144de0158031006e34ca89ac1f10641) (ReplayFast.packedGroup 6 0x4b1e188865506454b160f091850a7f0c3c29f52c389fa15a2960c6532491478e14691e2a57f093c94792bd8c760c1a95dc5e505f14ae62669152a56f1e0c37952b589d648e238ac7150eb54ace3b292b18e7e103a957c06301d149c605f81b524e14ab608c815ca55707bc03192a9890a48f40b152a78d421a2a952c6c30e114a8e03180eb25434544242529fa3a21a22928c32124a2058a94ec0c9071d4a6e2fc844ea533047c0af5297868e16fe2e08149081d14fe2f2816d08c2194c0f2846d0eaa1d5c37086a90f060be417b819703321844307917100fa14442b780fb0a561dac8b186d30936092c14d85bf0a7e1d8a909c29524254a56061838f06c2158a949c28901824a46191926901cd4a3629c828b25194a3e127915ca51b49b492985608f43060c22646ad8d5a1e82945c1710bce0be221ec17108794a26123826aa50f014c10e528589be0872941c13f02c54a060bc844ca4ff14dc1c6527d82de116c93dc5e3087949e6260924524ef46fc297525f83ca497a93ac1830bf21132939c11f032d49c617c824722b949be0f29248a4db078c935c65f064549a634786f8a4cf033c8ae52658cc20c8a931c369070949862d48612a4bf120c92ed1cd0331496e2648504a4b31de42b152578bda113292ac537068e0e3a929c6fb0efd494635186f8a49f0d1c1b2524d875e10ea925c5370ac548de924922d8eba1df28ccd19901d1487e3918688a40315248ae51e98aa645728f3c0e92332158a8ecc7330e09473e2f1843aa383492430891b78f061d5a8d3c7070d694696027805103b946860df8766a3331a443bf47538bc61d4a8c4c0c301d146163298461249145ee1ec8ea28dcf1b9c3b051718c1e12f4308514f808646da4a0c46d23091cf62dc873c8f5b07948e747aba45a4342240c65909011ea6018917a8f4f12f48e047a5898a46923cec4bd23411e6e17091708f2f0c5491b479588de487a3c7c31924010b6e4a082da8f1307ec8f3477b865247a23afc51523b11d4e23791a68e9300dc8c4420783f6081a37ec4bb233108060fd8200849b07f4126424b83fa092a1dbc1ed229d0dc61968370853b07fc14e433b86520cea197c32f076d0d3e195834e87670cbc1d943bb865e0eea1dac32f076910f6237843c871b11cc1c646b38dfa1aca37dc6fd0df51b9e37e86e68dbf1bf436f46cd8dfa1b32352c6fd0d491a4637e8690837f1d7c0df46ab8ebe1aaa394c75f0e511c5e3af87488d1f1d7c34746ef8ebe1c5a351c75f0d451b0e37786c28d0f1bbc34346d78dde1b5a342c7530d091cd63a987348ef31dec3bc47278ef61c9a38ac77b0e291cfe3c7873e8e271e3c38947838f3a1e6a3a3c79d0e8d1ce63ce87388dc71e7437147638f4a1d8a338c7a50ce11d163d287448e771e9439d47238f4a1c8a370c7a50dc11b663d286d88ee71dcc3c1474f8ee61d3a376c7730dd91d363c4874c8e371e2438d46eb8f121baa368c7890da11a063c486808d9f1e5c367449b8f2a126a335c7950cd51cb63ca872c8c5b1ea431647a38f5a18b23b3c7ab0c591d963d3862c8ec71e8c316449b8ec6126a35bc76709351ad63b2849a837f1ad40df46b38d6e06fa357c6b3037d19c635781be801f19c4007466b8cd6003a104c1fb097a082221dc46f08751036238840c881f11c4207438f88e60e3a1b7c32d06dd0dce196837286db0cb41b643b9865e0ee2924c46d090111fe236847ea48f07c4919521d862a48721a1c331068501de23b8076a3ff0c548ff520f866e483a8eac4e923a9120e0f78482a0e7198483947018b0e1c028c6c32923194916260919ea48707d40d54fab80aa3eaa920c4cb22a90e5e23d8396888f11dc223437b866a0dea1e3c337078d0c2618a830886070c541814301862a0c021e7c337079d0f2619b83c886b30ccc1ac442388f2108a210c4790841107e23c841e85af0c5c16b435786660d5a1a9c33306a50d561998354879b0cdc1e6441b88f2106a20ec4790839113e23b844e889711dc225444988ee1122226c47708990d6e199835aa40b0cdc902518788f2461a336c3170cd948fe0af923d8eb21a863c786a0850b086410f84e3050948ee79986051e591ac635881be8d8b1e3c36247418ebe1d0236dc78f0db548e62a48568a46f093c18047858d321e121adc05f09d20d6a91ac0d501a60092919c46d0cc21202918cead1fc60634724522f8cc2117c08f9119239a48a2916d22d07ba0f6476e522d9dee0f94860522b8bda185a914c1e30616489e0b68196a44b0f74861473d8cb211c490f83af0e8a1d1c3d2879d0eaa1cf424081ad08191ab637e86aca44707c49095221916e0a5450c521f82e2179c1d7843aa43b17bc1814e919d223d9c74783d71ed512162368484868701041a1521b89be1412866d0cd1e060f8489052198a8a150c25852178eb21e363c7878ca23311b40f2845f0901250617282e705be2502280c4df0a01426678690d707b644624bec6310c72184a16dc97d05b528ce51989c69daf3b5c84c83db211948567fc8eb307b64062909c46d0cc212048cd8322a4230cd428f84b094670c2c5454305862a0c124bec2e305ba28ca16dc97d05b6253a907c10b079948369019206a4173e141e98f68885711e423a842aa4130ab4012825902fe0c1a903c053043d481623b8479078d480e27384e30c95)) (q (ReplayFast.packedGroup 6 0x2d7630593e483b30c5c18c84df044200445b084cb03b24bdc62b41d9862e0c648fb824103b2071c07b823f16ba319c138831717360a2444582dd11a12e6e18b831912a60b745334b5d862e0c648fb824103b2071c07b823f04e209745ae831b18fe0acc62d4b5d862a0c6c5ae8b9b1856038417888d296c32d8418b831923ee08fc6358c3f063632025b0c317063247dc12093eb16c2334c5c44b61a842131c18b831923ee0904643822309be4fac8a184c9285244fc36086bd0e0e46bc3bd83d116c22dd427f8557074614ac9ed850b09612d8618b831923ee08fc9f5835f18de2d84622542b8a1e32daa14c317063247dc12093eb170a0d7c666542797e24ff46034c87807600bc5ab4b61990e0c5c18c91f704820c6c5b04cd386be334a643d3eb06be0c6c643542589560992a11c315062e4f1c156857d1a01508618b831923ee09049f58c03283f0d7c5ab4c0d81f603f45fb93c71819507603e807f185b30b49fe8c96a8372fd40708b9099770ae49e3835f19754f9e18b831923ee08fc1208b5d27d60d7c637425f8aae14aa12ec315062e0c6412f93e704b950661448a08a82f089c6285415862a0c5ca09c109055950460789322a81f45cc0af540d847a0862a01d4030a224ff4619540b8ab62fd2a04c26504d1501e0438264a80b01f404c5403a7d60d7465b4b69a7d60c5c18c84d109ae08840298b68a803143c01d93eb23521af48d7852b06ba156c62253ff8e121b0c10353fd862a0c649fdc51f012609929fcc02d040d4fde9ca87a6a7eb1a6409353f3805a00ac5dd53f18ada0cba9f7c473019206fa9f6c2df111d4fae18b831927d313a402f8220a7cf129400c8220a7cb13048d491bf22d94f8e03f933501394f8601d84c727bf0cec38486c323514f769778196a7b70754321857b0846109a9ecc07f27994f5e208805506b11456040851506e54f5603f809ca7a71c1c19d53d180aa463a9e7c6dd0d46057a9e6c6c10d0a02722ccc6bf0ee616629e5c57b0b614f26327879aa78f0c5418b93c5822a161c15653c3808e49029e0d1af0a514efe9d680988d9b14e413b86cd0f454ef618a831927514eee16e8a82a773181c55c53b78ade03ec9db829b0daa1b4c34c8781024a0b9c2ce53b785be0b749dac1250f0a16729d9c4b520614ec696d809ca75f01f404e53ad8d021af29ccc04727314eae2659152a753021c12e53a78ab6080c35e86bb235e19bc295849509f14e9601b812522fe44fa9d1c41107954e86208939f89ba0d629cec57502060cba9cdc4cd07ea0d0a9ccc4cd25ed4e5e8d4859d272b1dcc35f539387f64e460239152a71f13341a1538d8af6483a9c5d15126e5086618b831900a608629c4c5e50ec54e1e36c86f08b0b197c0f68295252116062c28580a70b17943084251804a48d41285383806e08029c0d15d04a6083c258537f8b721752969c0c925a54df631886410ad14dee058937983e6069a33ac675227d46de0c185f90895033632991b68197032c0668024a4d349a4192537782da179417b53758cc24dca0c4c1e10eaa1d6c338868d0312038a9b9c1ef09094dc62e0814905914dbe2308198a6db04fc2dc840ca00340041af8ff4a6d70a642c582bea6d340a470382271f354d9e1158f2ea6cb1aa43ab9248a6c74d8c9b28f4b044e3f629b2c235045e3c7a9b1cd8d1b6608a46b3536183d612149ab86df0ec14d7e0a5802505420b5a9aec3eb0845419e0439066a6b7116c22c8b36a6b307940b7845524bb4974924534385c24d0a9abc2e1027a16ec164535589e2296a9a9c95d156229fc278879aa6a343ac865835d2241386e0c881931c354d3e847908506ba42728dad06f236a41529a6c15308454d2e229893aa693178c8e0534783d6058a9a2c5b90bad4d0e09e9338821f044c08781dca6830104039533f877a106a99ec13503414cee009801900e54ce632c92a983d64aa299bcd9f06be400a99ac45b06e54cce11f8504a6630c540bb81dca65f05dc183532d80c64b9a989c9a508a62662988c1492625499617c86e38dc61bca3d0c1f124c9142698881830f420c1a283c507093a1422950c1ef254203a2995c3bd083d4ca60318162a64f178c30853258d461b72991c03f00dd4c86393875aa63f02ec8f8531d88ba07ac8db531b82a610828dbd249236e183a98cc0c301822b328e0c65323814c5e19b833508914c560bb81a4a6271704163531186f2060422652b1a5621c92395c6b30e554c3e3568198a61b1a84357530b8d5a183a984c04301790946128915ca59f0e3c1c684d7259e0dca983c3bd230d4c16274805f06b147a606b91e8a6071a1c38453018aa60eaa31fc63f0c314bfe0498260a5fb46dc92452fb8d421bd419252e183ca047c9709118a5f31aa40cc52f787f6454a3d0c26104ba147c3d052f58e7e1d62979c11f03294bc6191819925df1aac37c528f8c764a3a976c73b0eaa1212975c17302ea45228e9c0ab23a54aee0b692baa5d305cc0ba8024a5770c3c95d52e7827a058a972c179034d479e27a806523cd4b8e24292e1a47a059296fc6310c72186296ec52f25b71a1c3b852d98cca4b5e2f78618a5ab170c32552d38a820e322c0c5810c9509e62a08278a5a31be43ae8484a57f05dc95f52cf8e3e1ad2966c05500dd17de2fb8306a597093c94781cd23e54b260b6830b0331) (ReplayFast.packedGroup 6 0x1fc287837098230d848774c0d8596087a603c73718071a6c0924bfd8c7218c45fdc5ab0c292fde2e5934c97eb01fc287915b06e11bae8d483130dd61af25f8c033005a34f212ac25502fe0c025f6d1d906752f9e01d84c706750a6e262856f227e0a6c36986b8978f49dc89f4bbb83c64bc25d1c10317452ed62638bb1807646a25d1c57507712e769f78766972f002c14e4b9580764f7a5c8c6fb0f251b5e01e93d08d6f0a7436b86b6951b0c445464b85824e1a5c382833a9703042c09c4b7b8a2214ba5b0c03b16c12dd619d91b10a55259616f82e712c92d865b0913e96e30154a084b6d8ba616725b4c0f100e92d962b5859c96c34f4c3604b5b8a221e725a6c07f086a0dca33dc6c3040507661018007a37e14aa002c1d907062d34002800709764fac33d8b5b227e2d8435e8c45235e4ecc288850f18664ff465b4b5b800e00141118229045e2d6a5b0c0070cf62d3400284bb227e1ae436086bd22ca1a148d78b612766156c288850f0a5a2e541b085fb03b20c5c18c837d16ca336466f80530c0a0884677849d094e0fd42d84b618cf607645a68005000e12ec5cb837d18922d846254b658d7a46bc36086850d7245940ec837d169a001400384bb16f62db45b0d16d0a1e4f8a33dcbb503b22d3400280070976314c114913f0d821a141be8ce91a3e01fc04c809d01b603840c78b85179a2f9a0ecc00727d60764030867b16e907665a68005000e12ec8d481d9169a001400384bb27d61af48d78b6106ba311466693b32802500a5b0c6c10d0a2e745b2941d00a6026404e80db1946063c9918bc683b32d34002800709762d845b48b650432088c61f913f0d7a46bc0ec4b69800e4fac5b84b618cf62d34002800709762d845b4913f044608a45adc21916b52da6002800709764fac35e91af06ba31141bf942b20612d8600393eb06ba33325a6c007000a00cc01d84bb169a0864111820316c22e5c1c18c3e969b001401680330076001c5d18b4c96c30014019803b000e1af48d781d907062fb45da41d9800a001c25d8cad206214442878c2c800f001c0ec8c51281a31e418d8c8e96af00f48c7400783b22e045b4838303b234a40ec8bb1000a2e0401684c1000e2d5c672807f16c21ae436086bd22ca1a148d78373013a14bc22d8d1a96d319ec6544b61a48a00125abc1d9000e00145d884c1170200b49fe8c3b16a2505c89f4b5180fa1ae436086bd22c61a148d7824b013214ac297853901c219448b391f4800f14442878c3b27fa3392002c1d9183a308400285110a1e509a002cb57062e0c640298221094e2d845a88b9100622eeca0a8bf7006a2ff424e8c2117ea01845b484b5000e00149d9876b093615bc1a183fb18492d5e5a88b6116ae00a45c84beda76614442878b9497474fac1c18b7496c32fb45a8cb5116c12e565ca93fd17452fb60ec86470c6e0c6460e8b91184212d45f68bf10a2209ac2b48bf50ab629cc295828917372e6c3b74bed83b23074a0581d9183a4fac60193fd180e143c60b807f096a14ac3b786850132027406d818f06c22eec5ab8bcd80a64c8a5cdc68528092dd65b28b7186c2324a5a8c1d927d630741ae8c028cf707649f5836306be33220ecd3eb062e0c648fb84df048208fc11182210022012c0ec8b5118062d5c5fd8bbb27e6056c6068b710cf61a5c0928b7528422ff25bac3d127552dc6034835f28362d861c18bfc96a3076418b831923ee088c1208b510402076418b831923ee2d842628b710982131c1208b5109be088400886c1170a2e6c6564b61862e0c648fb824103b22d441118b61227d2d4601b93f316a12d865b081d9062e0c6426f8221003600448fb823f04821b043838bcd16a200dc5ba4bdb8af647f25c4c4c907ea454a5bacb8909922f6c5b2915307ea2dd25edcb5106760f6ca1182b6979b1b0438381d927d64fcc5ed833b06be2f341f08cc297b707645b086c10cfa2dc418b831923ee4fcc35e91af09be0884025801104462e6c6598c3f178e13240ad8cad00d2038427f8b9d0aae0dfc295850f192d2e6e34c84cb22a62fb41e88d1517b60fbc0ad8b9b19e52fb61e883f507d22fb4680815b173703f40924b71862e0c648fb84df0442004411f8c7f09924f9c635915307ea31ca5b0c1d9062e0c648fb822316c24fcc89f81d916c21b043838b7127d646341af8bcc96e32dc462b8b6096e3132c2c58317063247dc11f81d909be08840088b71057a4f1c200915296e3132c18b831903aa137c110801127d6190c8a983e9084610bc1d184fe96c3076418b831909be088400891f7044609045a88037227e1ae436086bf0e5a1a643838773231a2d942658c1122a60f441f48b7116f615b407e918b0b3e116c1dc41d9862e0c648fb8223048207645b084c51736316c5b28c87227e1b04383833b07be2dea12fc50f04bd316e0ec8b61098a0c5c18c91f7044600b489f8b61005a2e6c0ec84c50b160c5c18c91f7047e4fac360870718ae0cec1ec8cba98af1af48d786c10d0a00b42628c3f18ae2e74070941d0131315e1bf8cad192e328c615c60522d92e6e18b831909be088400892411736304618b831923ee09045ba4b9b96c200b418b831903b2137c110801124820df46828d0f19b218149f24b61862e0c6426f8221002247dc12093eb1806507c5fe9241182107665b0838303b1))) (q (q (ReplayFast.packedGroup 6 0x34361278c529a07021c041915c99ff4924990838e99df43ac872843521bd33b6020806e99b312a425184fe99a713841ab4cd180b20772664c231046e4d9a5a8c51116a1330685990b50c0a42ba658c2af034919d633a806881a311ec06881dc995307a40af4c9da69a054c1f584208fd31fa42584c8783c607b40f48886990b1d343984c8183e207a44ce4c5b8a6e030c37c86f70d1e1ca43bc929501d1152e2a584b0988f030c29b838e87930dc42878387079214aa622c08704c5310e319863b0c2530d60b78bf2980307940cb4bf383ca06625f7c1e325912f6606180c50cfe02624f2c2df05ba2672395c659268910ae32c81eb25da4db20a1cbd503920744275842b0e56334c5ec8bab19ea050c08c81a309d6050c684818f08f211dc23d837d13ca33725ecc3830e5710ac3958bd4971f014c03745fd986a300c66e4439806e460489f442b97e62f6460084bb087217f42158037227e1b0434c803717de327407e8c85024e064465345fd89d62e3c2fe4c3198b627b221ccbf317b210e46004c298e761e2a607c435188a2d325fcc1fb0e92476c3af442b97aa0d741e8842b1a192fce1ae8bd4885710ac1e884a1240a13345f9442b87a20d0c5ea83d106c210ac5bc4bf397e6349c1ee8cf897e70f8c1eb8d028e1f1c3c3604bef87d632025e5d17f17952fae1ee859c966b010459a4bd987ea10aa5eacce5190d2f469ca913e979700dc0924bc1845e4fe25d8c08704c12e3e1fc842a96ab014c9a045fd93e2050c5c785fd07062f2a5a0c4d70ed91cae1ae8ca08e3f33b421a8cfe89ab1cac502414393e213540a185fd06fa2f2a26ac4d50e3e050c60189f117e6306c5a0837d18012d06288807d096a0ca401a8b41185230546778c0f07a647ac37f87090e061cb434391af056602742978bf908b62e8a5a0c32907be2d6c8d891ea89ab27c40a18beb195233441ae8d1309aa32c22fec5fd06ba2f4238fc1430e3e27c45a08ca9188d2d061be835d188521d6384868728091cae5a08455168d1c7e0a18c03012a09ac32286350ad227c437e86bd235e12ec39588750e3d1cae37e86bd235e1b04383803309760f44601833b06fa1caa43ac47508ee156c818852d15622ab4288845318711cae6588c310a2240c238fc42b1a251bf601986fc8d6b040c14e446b83e21984192919b248d0f262ab83aa828727c45d8814317c62f541e48bcb08d62f442feccc906c62d52235c35d17950f265f789f117be12dc1e48bd90ada0f542fe8bd109ae11aa2fec47908f60d4c268846b801a143c5f543c988f211dc1f483c8879f00548a9414397622f041e785fd0d6a135465d89f108d611dc68c8cf5086a21d438f81428d6b2f045d883cf0bfa32ec4f884d50d6a346425b8cf50ada0f444f884ed001a1c7e2878d128d6b346431e863508ee33d41ea84350c26336468946039a32174c63a45fd99ba13561fb842a89a71cac1c643cf99ca0f3a006c435065a2d3438e871f0e661ad400683b8887308a4621414387aa10d42b684b7065a2d3438e871f0ee61ccc35a859707660ee426984d509ae17f4301814325650f3e1e78ca0886f10e421b91a0879f2ec45e089f11a320f3c2e98c7513e2321c5b2836116f1321e23c847b06b633025b2c03f166b08f464743cf879e3462598c47908ee321a1e7c035097211d423b83df06761c143b983cf07fa2cc459a84530b410f3e1ef84b908f211dc0858b65079d2f065e08cf919de34225e2c05523f52f065d88d0f17820eb467283fc97830fdc6844bbf86b6331a5d8c9f117622efc5e08bc49a1f10ac6844d0d885632825e2c09507092f062669390977f32045f18bd517b22fac25a850f169a45943b58bc0976327c45d88be317aa01fc5df80331a0a1b04342809d03262f12682c4bb233d302e21a8ba2978340c45e04bb187e60fec1e889f11762300460d8c0f181612e401a833b086a1bfc3968ba305662fe25d8c9f107a20fec1fc8ca1006612ec19d84bb0e121b0c5d84d01a75e4c0c3bd49f199ca34323b2c5d50f1a1d924f2c43513ca0d1c4f84cf3a42e176a357c73f0d5d33be1f68c7e99d315bc2cf4ce588ea11e42174cdfa3461dea66cc60516650f261e49205002a12848a94cd387de3202666c4cd07ea4e42664c47908f631e2661c7190e0932ee1f88c7e996f0fa41a14cb389560f3a59bc47508ee27bc5998455166d300e23b847b0817024c28f837a881300e4601918c8717102c204838b07124682063c0190179031606280c70cd532b63c685da8e0311e423b8700995311e423b847b06a60d54252801906f5267e3c2859e93370b5c1518213096124ce499899f132e11844cd499f88aa116c4cf4c0398061c2213cc0c904f1328e64983248d0348b42b1400f8d02003a64bc1ad0909324e92c86f6991f014c0394c8782160f3a63fc47908ee31fa640c57b240931fe08583c88e030cdc3804c7980aa0d52637c665248531ae2dc813f0cb60b9c19286f50d421cfc3c6816318cf103c1b085da98b727bc62bc45313d5314e2fc8183060d31462878b75897e2dd2240c46d08ba164c24092170bad24ce499934b1269312e1f783429893198c8e44c45892e0ee261fc6970d0530ee8c092448e6b0df46b746d58e6a1b52619c6c3248930b62f68446984b08d47994c218bf614b260ec07f0131305e0bc844e86e3) (ReplayFast.packedGroup 6 0x37746e74de39bc638241ae8dd6a88f018c702544585d62a02a21c5bb027a4682a20d41d12bd50fe32c943d83d61212063c011018d50ee0568024a8673cfca198d66a87304f495443938726017c1ab5437916e019c44554358516254a927cd731ed20d7c7b94711868e493c207873b0e214e1e9ab9387064150ce1af8f40a8630a2c16e8a7504162a0aa17c2df12a950b61fb942b874a10c2a14c28b14e91c5638a8484a84f0e9453f47778cae1ddaa11c02b1ad550863c587930db21bec16481ad0641507e1d28ab2a83b07a49dc541b852224f2a0bc291141550560f893f2a81b48fc242540b868e103aa01c29511155006145829114114ff60f893b8a7f30a5446b53e789ee2862068c0d103a603da9f1c36106c642ca9e9d247226b466c89a53b98cc24b4489a536f8522286a98ec5d322553c6e14a88e08abb0a3453a431f803e02f218ec28b052a233a10cc29511c5027e3198219063e027c31d831d0aba0c6c7a584c90c2a4ee47a7455da6de3cf218ec6330c76157478d931d099218549e993d105160a5418d831d14ee238c55d93e327ce4fce6798484a7c716ec1058a84a7a713249f1531d9e36027c18d8f4a9e3718cc04f863b1eba3cf426486151e362aec17389629e3713249e98f60813f4c7404f84c91eba3c6c2d58ab89e3718ec2fd831125c63c6c4e253eb8d0a307204fd3f3263a4fac2648f5d0c7618cc30c809ea7e74c749f585ab27a1034624f849d0c8e4d0407b80d1019e15529f5c4c91eba182c7ca53df87a210c298ec63b0c66185498e93df15724f8e30586071f314f7e31d86330c2a4c749ef93e30c0e027e04f8aba995b16ec2ed409f8aba0a54471831d05b20e9455a82eb090a2a143ac85bb1959026e04f800101354f8e2ae82d927c62aec14a831d11c617743c8875d090a4f9e1d28ab4a7c7182c7cc53dfa7be2ae4971863b06222714606932ea7bf4f4430385071f394c7631d86330c2a3d7498e8f60a34f469c8c653db80aa47e298ec4cb1ea20b642838243263a15746b4849d27a60d7c7ac8f5307260d4c2088f5707b22a8c2128ab5226a07c496853d38c0a3d6a9e8c29114394f1e14a8291116d4e360f980b101ed4d6e3bd91b123914d360bb8304863f08647af935b063e4d329adc4c91f350c7e7af8f9f0c7618cc30a831f271a2ae218fc2191ebe18ec319861526b63e7c18f82eb05b214cc9e38abb150a1dde2dd855f0bb61e343bb53c79ebe4e363048f96a703238c18688d2a6b708642838f9a85071d6c3bc855e84330a0c10c935aa6cf2984173894c8433156c275936726de3cf410c824500a6127431d85ab26ee2ae4971822106220a0499789c4843318cc9b78f3d09d618ec3228a1926c608649bbc49f0b564b1e971829f258d4dbe55b936d85ce257a9b3c55b0c6618ec30a8ab9156e4d9c18d86071e9d4d9e7b085d31e794d6e1418f5f269b0c6c7a6534b943a0c3450652e5a6ae16ec36c92e4a6930a2c4dd53418382073407b532d83e60682943c05506ad47962c98ab69e3705dc15883048cf3154c669428385064a1c33c8f1b0ab64792964c63b25c62ae41588305062205dc4e251e5893e18ec319861925c62ae4963860b1c5e0abc0d48e95031a271278dc679250e38c431d86330c323e5c0c9849f093a08f46bc80e10052027c33f916306c63dbc266837d1f3e3e043048f1b11c63cee1ce85549d330e4c6694679a50e18ec31983830c3219e42ad8ab90c163dac1b1823d1ae919e61c1928709d612cc2678f971ede0ad474c803907c20cec8f286789e3709cc14081fd1e3519e615a82b11d323cec1f081910cf14a1e9438f5f0ab64b24714531d9eb64c6e3028ab8a593127c24e823d1ad2038446f839d0aaa08341b083571ea54a1e1c18f5106c608f46b452218a1e420a606c49f093a4b22363ca1909e2286a141c63b0c661b1c5fd849f0c7619143198283046a30342ad8ab925c6181c96382cb04320ac46bd4c0d893e12746bc8053181a4b1c14892e28507488424f849d1432156c71892871af2038445b839d0aaa0a0c07b81f325d94a1e24f849d00a64a1c6068281258e3cec78d82f114194bde093800b01394bc60f980f68d8f488424e8f5f1c52156c50c82351ad24a1c13982811e2e144469486c727654bb650e8311134d488631d86330c320e0c275849f25da488496382b1099d488697184f524422874506830f134d4bb67af855b143208d45b48d68a5cb1e2c2eb52e395720c3454452c98502087400c8260a58f18ec18183050502023c13052b38c7618cc5fd52a3894212741658c0d00360ab2910c0b12441076626081d8987700cc61d5295a3da4e02949c1eb25c54a460f392a2a51b07b49484b6d896e2db2240c64f090149662299348a48307949b7522d8ca64c72909c1e7265914262fc8508a41b197c946520583da4a4a10cc219241930d622a8c34a3d700cc89f4c49806e44fa18ac3151891476e01a833aa39312fc8b6519f88aa4d6a8c7c1ef242546161208d1a993b172c64e4c4b899a312a5f8c03b17e146061879376a2ff0fb49d1516783c64b1a8adc1f525c9450e0f291848ebf0ca48f541fd83fa1d7a3a4c1fb0e9144d63309134a0630fcc9c64b95898e0f845ca4d6fa6c608941198d769a5301f4288824a9a3f172c98d4d1b8992486a68ac4d909b6192a687c5bb058d)) (q (ReplayFast.packedGroup 6 0x12741c9834a8cfb3c1c1ef8f0089af10c41de842e869709cc2598223005a44fc36087070d0a1ae48b1823f0502518c2ad834b06fa135c5a88c1d1f7d135e73981fd09ad0d2e25984cf06960ad47708e6b0f52434a051c09f00960914265814101b6088c25980a301a22fc40fb913f0d821a14383867d1c6a0a043d5833b1a7a50146bf47ab87a210c46a094051b0919f604f84b30096088c12284cb01462fc489f86bd235e1b04383867d0d72458c0a080d103ee12741c984c901b638d4139828106964b1c11187ab009a01a469a90531f522d6c82647aba16a3ecc5ad90ae86970d7c19d83d108620d2c7dc8d291cdd028e24e809f00960e4c12284cb099205041118e3504e6154c1068281074a0dfc07980ed094612cc32386450c82028c056802522d6043c201843108361eac54a8dcb1afe375c5fc8d52952b00ec89f86c10e0e0cec70283d31be11eae201802d227e1b0435e8707235e0d2c54a8b8f0f562a3c1a38a98952b0d7c54a877a9c6b127c24e8f3b0281360e1458a709b030b9c4a94d3585ce50c2660c407085d066e04f804b028208fc0cd4b8f998245b48554a95a1e20f7c875419b893e12740cd82731e75066e111849f093a066c79d468b9c162fe46b0419b86fe12741c984b30502066c2ad868b005a44fc35c9163152a3eec1af83831f692a560fe90e106be0e0c85d468b9b0e37ac0fe91630d7244fc01d83831ba5066e1bf84b303363784703835d070637520cdc02d227e1ae48b1868b03fa066a345d10906c2438a0a2c16322e6175a0a0c09f00961a2c0a081450aa6143646f84f9851229ca0a0c49f093a155404f804b0d1605140a084c918862ae455b864f156e13ac10593d11501050604f804b0d16051446f8a950186127c24e855504e6088c259814122c2143427c466f8a1e0762286c22304e6458423985330502082c540866f23d61af48d7852d0a561954287850d071a1c9c31685bb156d19be11e82231c6a38e416f93a689f3088c259849d05020e4c26b91eb01c21af46c38d81235e4ecc1ae850f1afe0df46c144d79a6a38dc1b08e388283051446f8a95093e12742aa8b8f250e09cc11184b30a660a04105823d150239c4019913f0d721aec0a0866f1f5e3f047de82df09ae13e2738ce5f05be2ada5c7c273044612cc24e8281072639c407094651b111bbe32b879a893300ec89f4145a48609049218145049301045c74145828a490c25982230ab6126435c823d0491126689f91eb007639aa124c55b09320c7413991631a52092224cc31d05024f047d642498ab64f0472e4145a48609049218061028a0ce4124424b803601ba124c5331e36195c278855f06ce1bbc3be4145a48612cc18e855328ce09cc111853300a6082c1408cd3226a3a14019913f028a050435c41459f823edc1ae8fbc8283458c019913f0d821a1423981fb03fa01f412493af142a092c0b681e1018612642698141028a19aa742ce8528c239b2963cfb71cda37540708a14a4874b1c9218f1aa8d3164c2ee52438cae13ac18e820b24854b1e9638244a8cf0a5446a54638aa609cc1118281041a334c73894650336518aa32c033227e1ae48b18a1501c2381c6f0835d03fa37541be8dec9ce33a146a383611ce1518e1408d88a1f3381c86c835f21f14f0618e820b226a500c1708f1aa75b4f0435e51618a2214ac3b5877122c61b0c8b0913e8d17012c345946311be0a249d68a72a8c71a2c02593ad063951160f784852877454407153ad807a0834037468b80964eb446f828914e61a2c12284eb04162adc540865b27a31e6c4af468b91be154c0f6895f05b2237c54a80c3012a018c071868b0d42484ca2253ad863a012c9e8824509d64eb29e8c04b258f4b1c78d53ad84163c6c32b9242a58f13c432b82eb2487500c3cd9135852a2342606c1e306224782025c09f0096089c11293c705220e946068ab08e8f1d1c3794c0d92be198424f92a9283a04f4540816b258d012e9e3804b19fe033c50c91352486303418d8061074a285c32e941b252604640d45243a78e28641d28a17127a5074173936ea26b0e9450b81f10cba03dc0e181f3127a12143aa86e1134e490c9599134a487190416c82dd282e0b5c9598299053e28748c08a0c99ff500450c4c0da5664bb250ac0331016501204dc0330136202e9d6913e889f05bc9879326878b37f41a5d0cf06be43ba0cdcfbd06c23f02025d3c7074a012c0b5c63b0c661862025c09f009608949e38291156219840f88ab9012a18ec05889c50622118419086f90d562fbc9208a8902ce30341834169a3260dca025d3c7013e28641d292b32802154c5078a1703e2197c405809503f6128c259863b0a66287405889a725da11848a1819b0eaa1d5c01b87230d5244fc61a92410d7228540da816702d205ac67f838d0cd60da4025834b089e284c1e280a3287544d64d393d125da44d48a141ad884a490a0b2c5dd0f221a8c0b0c165035a0582a30c35d1ce147360d98196833711848a191cd0335517e1f293e0a78f4f1c50c828f11bd19e6a29805f0cf151760bd9148a8b7196c9285459929a0b74518544f9f36513c6bc525183d24942a2bc33d099d515632c93f2a8a7017c10e5451874a296aa27c3631edd51365c88320a2eb16ec8ba9212a70f196c0f49386a8970c845c885daa89316ec2404ddd9bf6) (q (ReplayFast.packedGroup 6 0x207446f5135938a0c4455c4d0f8c9e164c2eb481d8a920b0c4af854905862adc2a482c30146082c54082c985c216ec09e92130d3a1b641644819a47a05722a8c2dd15090bd68b98ca885870b0c1d294031e36195c278855328ce11cc02585510a9a4f04051853304164eec89a881d027a16ec3bb8cad0f221e2c3c986a30db21d8c37d92131a1e236414c81e90b120c849fc82f50c0220644698219114a2d460bb91fe903b51946a248198b7604f417381e90cbe18ec319811f19521a8435186f50f220c842eb83110b16185410c45dd8f1a17742c593448587028c1618ab30a92082c32f93528587197405181f11a6a1d643c682c31032361c4b0481984162552161c1f11a6a1d643c686db0e7e4c04067865d0a9a15442a9804b10322d449dd881d027a4aa40308d87152e0b0c9c69297138e2aa491f8aa10b1318ec32083bf0b4e1622161c2990585361e2788e3896a3082c051481d83e234d43ac878d0c7618cc29993bb15062d442788d870bb2162c303947090332064a0d84b11a8a13c471c8337066620745fb8814a8e7010c09c54718c2a2a129e0c2952781054620f841b02a20d5aa37c3370666106a9ddc2e7277551b619b858709611f6e3ed84b0a83720942584819903212c292ac81b096133fe15182d68cf31ca492a40a38a92012c9e38cff0a92257c41191ed074a152450c82e300ce19045588661255204ec09f8aa70cf2108c2bd80a299ff15249e383a50522506c2a48a1719fe286a33cc5510cf133fe0f48d350eb21e3431d86330a664f9c1738cff28321764303946c8bbb17040a4863b0c821cfc36d85dca8db162c30a8a1c9f7f07ac8bb8fbf0eb148fe0f5811f247e4462a35d06f04523d1a215c13f08564d141ee940c9eef3ddc1af8f6ca8cb16e439d878b0bb5518e260913ea8030efc21853018a924c029f3c4f127cd4c461138f8e8c3f053421045dd881a4c441d682990b1117662ee861f0bb14f063e184b09adf35bc1189362a563500450b50e1a7822382855d2b111b937666ec90e106c642aaa30c30d0bca515e2c9860ea893022c13054318396108a7d7c1491f5d1ab630786ad032d4e1609f9250a5fb4bf49c2541985ce50727d7c3470b823eba884c42f221210c2a00c28714e14f4609e865325514e9e07e8438a3cb0fa42114bfb8622270a025cbfb074e012a884c3bd17ed2fee02583a317f623745fd888b009615242a3910909fa2fec33081f10a66235446780c9013e2384242843105ce1d643aa82050f1a1c8c175838f23ca2342916c1eb0902164c311922ca5930b9ca0e830d062229a44dd8177060a0a6414f8ddd14cd2fee9e8804b0a9218ec31993a717f64b229e8c04b0a924f061448a74a74f012c8848549256207bc963854722ee1d643b086a10e7e1bec1448a6b05ce47846a29213061a29bc5338a6926ef0bac87152ff80c63c0a964c28914ed4b1e1448952a5630a245385243a81e175a8f2d34306c232b28d5c2d9048945de32c8484a2c348fc919510980961524876d0ed22120a1c4675109916e43b61479418a1d70a7c45e50e3853e19b27e0c14908193efe09e86a10f1a058c11a8cac9f7b07ac0f388c69f771964530477789e21dda7dcc65308ba49227dbc29f057d028e17181e915621984a0e80a3036604f409f8a81154e2fdc68f83ad156212143aa87450eb21e3431d8633156e10c427b85dd077a185c9f98aad1572188c304843a9f6b1a340714fb38382112a7d7d2b1071d3ea61d7840c95f70b9c16e8afa9e7704fc0514f03827e35148d581629dcf0e945584e8595722714739c46106224f4a738c2eb058107de0f581f69c730b7c6564e379dba3b9c1ae8f029a8b04fc6a24e35853e47fa3d6c1b30f5938167b682271ba5377609e8d0e9baf0a646874d8789e207c40fb4d858cb24d826a2c3471a7b16e42074d358cba1212694c13d02bd33fe27881f697f30a6415f4b8f86222a125adc1b9071d2d469fe8a7e952b43b46ee46ef89e21bba286c31d0a1929ce67f9401050e29ca3d5c36306c23d8a3d4c9530516257a1a5d16b02a90a0e2dd82e10bb507de32e8283090905064ad944912c503462d784ce81471984954409f8b5e515a025c34b0096028c030895f013e2adc32d81e904860b640688a810b7604f492881630d464acc3c88ab92592175c8f284cf067a2a7a068c04b05d6027e1a58ab70696050402580db0446027c25981f702820d2c051806112be1ea40688ab08f53196c173941d26864a4c540811926ee0b021a5c0a3009608f41a546cf8b7604f48bb46bb8cba4aa21a5c04b013e0d2c0a080a301b61aec07883a500c2088c145865f0d9e13c453a89611566082c954813d15051b3e24f84b320f639748f580330d721b048b186851a5230747d6906105024bfa35dc04b1a6a50d44b0820b285d0d2e02582410145066e305860720f1034624f849d07421552051c0d10146012c55b834b156219640f884850eb20bac36d819a8697028c0a080db0096088c04f849f096612741d0855503ef09cc14b86cf0d76080a0cdca8126ae257a068c0a30282036c0258223013e12cc12284cb156e38d4139820b052e2a0436782df0d7644fc016803b1b4d028e051814101b6012c04f84b301a238d40cd823f0446518c140855b1b0e28546a240d18146012c04f81411c6a066c06881f701b6) (ReplayFast.packedGroup 6 0xa54a335475852a2b62a25d44b123524561458914a8df51bc44f547185122b92a37c28912e9519e1448ae2a26f519c89b828915d1519e89b8920a8bb517414a828b111951962ed8cad0b7223eaa2ec89d051225caa25c28b11e150d608583fc922739bc1b08e7c89f3247c48984f9115d503e1c18a948d6b15bc35a45a38c7618cc2d1540d82560682928c31124a124b616f892c92f30b7c4bc540185be1f829fcc03328c54fbe16e883a8577053415d52fd88c24bf212ac29f04a90a8e15182b88e2b05fca2e43658e2a0d929b0c65b06412c0e1858b0295fb16b430b4af78c8e18ec322863326c209a24e9cafd13a639cc57b5381851625929b2c65b28954d7614581e903c624aa9a6d0710ab641ba990c05b19fd29b602580b314d94c0607d866aa55308449af4a6d80960e9c9544615831e026a28cd09d210a0d8c6e044e38a320992161c63b0c66138c959861514da1694958801d05854b8e2648a6ca59307cc05780f6a487127492152b1848a0bac67f44e389c61464134493783c607a449b828b1255334e02f8cd2a55309ac28c839d09c549562d291c48c3f51bc30f49c1885e0aee320842305760cdc90c4555886210bc32082bb1382108c1f484cf2431138e2718554a487127c2aa52418caa2d222d4c5a9188533fe323863b0c8a18cc67f522da1ae44bc1ae90f6a39b13c47008c97a1e60d7c86947258b720d1c1c787250e461cfc3aa8c9728154586042808303b9016602c835696b716e41a38b5b081d3a1607b80cf14e533fe901822098cf0a7c8ff8b9183960b5a4e0d35d085d208e00f813890430b9c27c481785ce062a409c45f22c11fde2309365248116262dc813f281e176a15dc2bb0845152e2d28c428a870a9c9a64309868e1214990929c8147078c18891e11722343a025c04b0746152c05183088957129c255855489f304fc2dc81e90cb60c448f092510dea1cfc3c68c6682eb077c0ba8320861313e4181c3a511bd09f60f4865b0c7618cca3281728317047c0f4831108c647840bac6f50df21a8435591cc82e704f42dd92428097152c0c5804b074e257a025c18b0a96012c1d38ab68097062c2a5804b074e2ac2025c18b00960e9c2a580a3104629cc058937b02ea05cc8a49340809709f4025830327760c2497f86590c7618cca3a85450a8649542c4813d247e1fdc90c43098cb2152c4e292ff26010c0e051804b06124bfc31d8633060651d42a2854324aa48643fb922f102d0c261738641014619642a58a73138a0bac18492ff153d0c26917923f151204ec9fc427d8a96028c02585330c82204c558882125622ad42a3865b05ce07a490c8a9308e609f44e08a87061a0c8437893890b7616e453f8aa505d6054c67f427d83d20b9c32d8ab514e2270c18883210df21bc48e8827d270e29fa13ec0c90c7614cc32082eb054633fc09d81cb27de09f40b6824706122a1a409c2e71026062c2a580a31d0a07cc09a92a9074e48b2954c177255148b655c8a89043b0c34a0c414f85ae053c10e4e858316152c1d38e84938305dca3348138a96204c1d3818a902b39cc4e043038a8618ec14f9467060605fc130481383d618ec55c8a9f05ce39cc9168481138a4b8c2dd941b1501162640a921885775004210418b8a96028c02590ab21c217742c482bb11be062c155cd8511a1062e467854711aa032417387c3243218ec319864127fa062c45282ab28ea4e020c5c2e7031604ec67f42bb814643842ee858921560aec9dd94708577028c2ee82e70c82028c2ee90ab03d6152c27c91770eb21b6c32c804b0c760a2440992c914ee486467f82a30b4a04ec15d811928191776963888a8b130b6405190ab21da152c025943511be1f0c90c82eb11a216eca3b88d7027a07ac8bb85dd0eb2236436d8dd70b11062e32c81eb08da45dc9fe940d0eaa062c338547783d618ec319848111c651d62d28612a86b028c85582d9286a51c614481eb22ee1d64350921314cd50d605182eb21d90aae2a1863b02ee4cbc1828261055650d2a33c5430c760c1418382a704c250d601092188d5b118c35653f9853e0b5a980ca9f150204f491f454b8146152ca1a52a98c764cbc9fc81a094df0d5c5fb45a38b46184a535c1eb0901152e05194290a964eec53592a90b76195c051863b0c6607ac537930122ee1d643c685d728cb162c30b4a6f83d6028c31d91770eb21b6c14592c894d70a2c533481d851629aa2a5ca6f0a962072a0dc17727830a7c182454b826a152c05881a894df152c1d280a3269250a440e8d8305ce028c537930125ff16b46214a6f8146155c53982eb08da077c32b854b0c7614cc320846124921d643aa86a10dc24f0433682d714de04ec0e581c303a616e40b1938900c24bfc07b830927f314645d853c185320a7c8c092fea42f485c2ec51cda39a057a215c2e708554d869018519096129be1458a6ea6030a2c53b481d81462074954d2a91b054bfe1458a68a5530e942a54a6d89b213fa40ec0a32852153c17381eb0cba12143ab87830eb21e349548a6d0b162072954c65d0b26117468785d90c46156c3064a6d81460a2c319863b0c2a29da40ec4f10bb1153e1458a6c8a97028c18e42c38a9e152a051c0a3058620742a48ee70a92257c2a48ab70cb2082c9b08a808bbb07c433082df090a17743ac523d83ce4bfa40ec5490586))))) (q (q (q (ReplayFast.packedGroup 6 0x267207bc0cf01ed52767ea906f046a36ba91bc65d246e1582929d25326c9487614f921c82eb047c0ba549b927a0b9c50d5499827a204e0f2811f1025525e6cf822f1e6152569fe8a16a9270f7c19d50fb86c60d7c87d4c6b83d231aa990c5ad0861494e9299320a9233894744818f1e592896512828b1495522ea4582eca91f130c7ce52b185824ac415c548d8582522e16582bea91313148165487897644caa42c4bf09723e6aa41c4bb0982131c86c5481a05a0f94758547f87da2e02835d47f07ca0f6c835547fa0a60f74824547da0420f94755547b9b3a08b46b25479a42a0f741f28feea8ef15b42cf5475830647fa7fecffd1b320d8480e5471946e0c2c4da546f97ee10ba800cff527c23cba6c9d0011b3a364c1ae8d90a00340041b083631fd551a66cc8f2b045e4072a32d2b30b4a486251ac9b3061628d2a25cd991fe20d7c7fe4915898212d47c745878b0e2452a1dc0371aa54b76288807d25ba0262a17c4bf23ad50566e390a706c6422aa00cfcd1f9e0d7c6c65337a66e3fda9f9c5ab099d4fbe20884289927197c649926ca3cb4eeca17896093ab10c48f2842e82e70b840b9492d925a27527dacfb5138924b6173892ca7db34d4278868093cb13c42b149df93ca277c173897aa77310c49c0491da65e247277ccef907b23b7a9c3c16f08aa30029c0d01d1ffa0d747f853658cbe0c929aece4b0ba6393a997c2e728010b162dd82c4a643197c2b0517ba2f63aa298cc1e902b94b469689072a5e73f5480e85d320414ac60848138a4e7077c979524383e21984242919b0f4133fe67f89c2a34b494c9354fb586162a2267fc30b150d266e175899a96170bac0a9899a960f07c40f481e31269276e583830d0622276a583cb070616280257cc431078210ba57bc24f265d2b9e12782a724392b5e2f1816f08b610ea4eac9d505ba24e2564c1e903c624e2536c24f04d11b9e8a186e72575277e4f28af8938302cc138491da7de1fca487c90f061a0c444ef490f940e0c2c585490d934a0b7457f48fd86be39a2455c295115523ee2c9845d019922ce1448ae6915304d40d4471188c649ca2aac06309e216e409f87108a9711c42dc91a08957070c0d5427d84fa09c4025439385c24e1a15dc90d11f909f602580bb0a960aec255827d00960e8ca3880b90152151c2a28641051225c44148ac905ce48f456b814d0726155430f42bb82d612ac1d182ba89f30c3418888a88577012c25585450a9609f4536891d113622bc3e8891f05ce205c48780a90172027c1c982bb09f11f1614a87c491570a2457547c585122b4a255c04b14da152c255944a8c8b244414588ea89571f141cc84ab24862bda2a5c27d0a96151c32288fb03de22cc32c8095090a1d6c34688ab00c20912455c1ef01c622ac06180c105ce25a247dc0951166152c2a3864505b207bc32c84850eb61a3445580611f6922ae0f780e319fe030c06089688c8f07c424246458c8a09f4536804b015202e44e08245003a24da322c04b01760b641758fb503e222cc32c84850eaa11f453681f90a96151c2a2846d04fa191c3228641126e4a1c00e8051234a1554930816708424ee4a3a88ab019219c447d813f0292223a47dc8971b0a23ea7dac54b08fa09f4958801d00be016c1c18555152933fe32c848526721d6c0dc8fb4938319049548cfe8a97152c536827d009619044e08cff848a014c67f454b809602ec2a549d38f061832486c29528ed152e0258a6d116624343e2854b25662bda486d45d121a0bac16c847d1b0a0a544e9490d85d651746c288fc916729b4a3788b314da44dc2a3809512194b8ea1d9248921b4c640f5806301c61a343ad9374916729b402591370a8a09f432087d511660914029890d044122ce02587d524c202ec45952618c764954959921891670b644598e731249334e32c85b927e52e4614588a6922b04541e648f99b6e0d7c82947258cb21c92319c0590845136614f8b91060909f62b2827c858716ec16f936484fb012c16184eb14da19043e2913728ba09f448682e7052a0a2432d9175157d09f602584d909fe4b8c53687c50c660b0c2758641121a44dca2e804b25660b9c1028915084a0b9c97f80bb04fa23e414583111161245689b945d05ce196ca3289150f2204fc3518ca902320b02319c56514da0b0c3208633009627063e2890c926f00f4037490d815202e4954463394da4e042188937226e51744868a6d2896517489b8095288a18ca49bc4fd0a8e334c99089c08c6713642758a6d009644dca25863309fd23f649b88fc8c6718ec31980bb24c24d729c0c2c309b229b42b2938091ff23fc17393ec91ff227c16e88fea70344dca2e84ff040a24369c08afa9203196ca0a42c38aca0b0a47cc65b03d24d849b286f50b761e3447c9469120122ae4558311121951d6453831111ed4d76a3a935ca8ef0a2455f493785162392161c04b017613ac121893714da0b64175945d05120b0aa22c65900c64aac0dc9444a8eb4bfc1458e7311614bfe47b828b124549461af90f0858729b489b804b05860a5455f89cd15d6196c031813d24a109f645388e526ba09f497f811f11d524de536913705b2012c17582c326ba0a2c47e88b1124624dca3a535d91e6229c47288f726ba51d62dd831126c9519ea3a8915922a23b2a25d467289551d61449474a8cf) (ReplayFast.packedGroup 6 0x1bec3ab86a908c20794105831123c226641335265848e093c3738982a1e3012c2a489a1052a227c872c0af04e1320614a889e986b05ac4d247a1933a15244d08c810f421be43ae8d3497df15b407e93b481d70f4c0754999812a02bc49681af97de30d44c18d0d133103ae26391da81cb03940d780eaa15b195c37a86f70f1a1de471fd4f10bb51ce609e86b287cf49241f387390ead2eee32a816f08b62eea2c2c0c30b09349e185926d02da4992691d1391a3d342614685390d03197434094f499f305840f492fa99c718e4182434b86960772663c4b9291d329e17189a098c7439485643198632199c2a4864a85eb196c09f82f529f5313e97481a0987f038404c4c398982001c9fc4c1ba7d61b02601d1ef07092efe1c893da96ff07a40f6889a968f2d1c70781911c7d07ee0fd8c1a84bf30fc09241fb83f6097c1c18ca686b71b0c5da41fb83f6329c12fc35b27c107ee0fd8b7f04be088c0208bbf074e014c0384bbf84be33e42658baf8446140212fcbbf194e097c1be8ce284bf556c5d78033227e1b0435e8685235e01fc23a847b0132036c1d5825f1a452f8e1208b54977f2ebc01984c7227e1b04383833b06b711d41e884311a1107ee0fd8ce306fa55620fdc1fb1a4e13145d7835b044e313a1adc07f006644fc36086850132038462741fb975e00cc0fd8c4f044e03841ad8cc706560d844f884c91806338c03f90f1194e02645df867f0cd6318c9c98be29807300c61c8a152ab71304691435b88f211ec1ad5559a1e2329a5dfc47908f601345df50f188f211ec1b1835f13e2170c6634bd1898a2f44a3b4c6381fa03ec6314cf993e208a46274c6398c61c0467c50e5a1e20f64872555781fa0f742b683b8aaab2f6406b9138aaa711840f280ccaaa353d48cd94f6aa9f07d40d2479588ae1e52aa6c06302b949760f2925c8b8713741a941818302170aaa5cc8d19060f845e1530fa61e183a95bc60f256e4d82aa4c3f50861551e95b832281470b7c0515545830617e4182554386224c2e231930b0e21550626485b08b8705f40124151aa7a05441bb84b082a30f0c2e1815086ef0ddc223517585c245d294dc183253554fe141916f1bb954f62f885f5096154ee36193f8961f11cc237846d163a109458748238026208aa9cc4db0b8612c2a9bc04707e2454aa9ac3df1a0d54ce01f92ccaa5301148a953d7974e54a45d08b4f094e4f5aa98c7210d8654be37e8c54a7af4f5c5d445278a1e548c8ac8526aa33548ca8c9524aa5b1b0c5e0552b803604e2a8fc47308de547aa94cba7171a2e848bf8ba8aa4b11bc2369524aa4f11bc238856d0765321623784710ada0f54a938c850765549e237846d0c0a0f5423255258c0a1192a91c47308de143c1b65521845a3122a8bd5171771547e03f836eaa3b063c233551b88de11c407e83b4aa3345943a555178dfa3162a8ac3d327c14bd62878372881f34d497a840ea31f1184188918ea273017ca8a4f77a27208826b6ce691cde0d7473e47ab9ada1eac7bb551589d20d5a6b6cd771ad60d746b65513894a127c2825397898a4e5aa88c34713d115fe2c1857f0c95543e1ea8f66aa1b0f647c3550b80be47e295dc4df043d452e32785e52576452c30755098af215dc3255507847a01d2a82c23f243518362f184570c19540e096813324694e1e0958131246931d6188938698e731d463981dcaa03197ca5e54ff864a06e437a86a1265153f60f682dd25f6484a934c1ed24d153ee2dc85daa9f330748be8370a4d349a407454f7852a4d9269ec13f1a794ca60f39328a9eb19749b954f38cae4dcc3ac875b0f1a1de42ea94f18c52158aa77c2e720e553b609880b70351539e6cc901d06c63fc23e2d4e714560a2446446458f8a1912928c4e50c95416e86892511bfd23e647c905aa9d70d7c7fc54e99fae3f6c3028fdca9cf0a5414588b8a9cb3c941b08d64a9c7014c01254e191960a5453054df866a0cc41c254dd83da0c8a88ec1ed0cbe4472897c1ed223b316c19146c98a7209ec36489e4a217442c89784352239279632b89e4a9b749a407350c5a1a60f5c86254d98e821ca45ad54d789be13faa6ac4a709fd534e26e84fea9a3235c14a8a9ea8fb51f47f854a5a94a3fcc81383e51d59533e1f08feea99b0b0415b857d0559532e7f983631b35532680a8ff507b63abaa06cff320260f6c75640cb838a0734057932d281a04c4065524b8522492aa63c63b298b18bc2b454c38b5a186a9f6c65727d9530605d81a8a8130064a0454bf8cb652f60f892d0a977046491454b989f613f48e34143828627c2094c4c707b603f49d241238252000c09154b7847e141aa5ac22727f152ce28793b293570c344d54b47831e064c7504a05861a28124fecb3b168e116c4fe548594be116c4d9473d88a21cf294ec4c7290949562f492549bbb0b846ee45f38a824a722a1c5f30a85514e2f6928097b313a4a29443788de10da1c5c473071501ee03d8bd889a711cc26946b783fe1ada7e7cfd91f9a0d747e754b1884610ba40cc1eb103152be00a801b00e552b60788270847708ec36286f4a957023c17d811103092b9e57391eca953072c22554a786761194a3cc74d0e0548560c781270016025a8bdd47922f64852a52d4a51d660f7c75154a587c60f847fc54a3850e0a4456954a188be1164529549f85ca)) (q (ReplayFast.packedGroup 6 0x4f846ba47db86660cdc2dc85bb2b0918ee2a08b9c87170e2c31d8119298118ee08c84af094612b425487db104a06a404a80b10f860b9ca22438b87a20e2c09a863a903f219c5fb88349007274c3ab463baae65304198881f08a6568a1c5c3d100e60fe41c540cdaaa603340f587d88717194c23e8333066a0cdcabc8ecb1d923b34768846110061f6498b844703d6059c0e581cd0c72177c31d8423072e20041c587fcaaf311f419895792b06568e76f93e11d2955e619a833725360c3418887faa7bb0a4423548438bca178c421520b868e17ca8a3c871253621122b1c65f0516158a894c5370a72214c2a98828a223030c3e55035a7ba53727c2c1e302de065a77bc5e30caa183a73bc1d10c95302e01d84c717da302a24cc4c709312ed65da8f689c5b05dc1804bb59ee60d747c74ba386620ccc19b8c6306ba44441ec9128877711c423783ba891f01bc8774073802e0074877807300dd0ffe2638b6080e72ed48778331066a0cdc06d80731ed23df47c2920b01e238b401a807f013219fc34391650e12123c8ed4073976a43bc00e8331002e0cd419b8073044639dc85b90c1086a3bdc8a383fd07fe0acc81a8ba30e6e1b0c10184c1219d451e19a833710ba30b498b9573088e21940e0862f0356560277bc337066243041ea83d721a23b7415a9147210a0c6c7f84e77a1de005c00e80730446036c0118337098e00ec89f86c10e0e0cec1e883d307c23bdc09c818701e2026c73b4bb5a1de0cc419a8f8d2196440401d957901b603c473d807f01321a143608bb4aaf355e4877448f891e2d347c655a18066143c61c82951839567e01695a2a1df567c111833121de373c19a90b7094612a4ad084ff0aae3da401690cf0a1e568e2608007227d568619883331529567e1988333094612a42828a94ab3b3d641138dc0a1df0cc41998a95094654141988333249e131cacf8a952b3a128c254833521de379c6d78225227e1af48d784ff0aae46ec1e250ef86620ccc9278a952b3a0cd41af822721be33642ab866f21dd567e017803b1ae5567619883332895566e29c853710ae20b62a9882cab33111c43c559797ee21b2acac83d17ee21baac1c8032b062022ac9c293018614dc8f34ac985a2087a136c6e70eae091c354826d012a2b22ac8c7eb25361f8aac7c333066e04f409f958d906e562e5fb8868a1e7196423f50b186620ccc19b90f321620f4c87455899106216444287f50aaa21baac3c331066e04d41ff484b9106212c42c8879110a1fd441e85370cae05c423980c30bce079ca215583ab0621faac2c7f917ee2002ac1c45510f114fe29f91429007200c22d846110e1200e402845310055606ac0846308c2217aac0c7ff08ba2012abfc135080555f614f82b8a12f425c85183d3211155ee21a8df4985b0cd419b8c2c8aa7154c199833501ae0e5aabcc01d002e01ba873c1cb03860692861c331066e3ba486183dd1dbd3ba61998337222a0d7487383db1dd1445688a83db1e11443e88790cb07b24492abbc0bb070955d61eb83d31aa5373619883371ab237cc1f08dccaae705e498b5571a1a63744ab7c361215d206e40d87feaadb0ccc19a85330a6e0e5c426556baad21f9a371c333066a030406186e2aad30ccc19b813d027e559a30ec0d70c39206ea6f80bb1035559e4198bf710b51b8e426861d104d122e371848a940b526c5025565851e2292ab1c39b227123ee18688faaac3192c21f94f0aabf0e7489c555d9e96556e9f0904eaab344e41ce8074a9e315fc1e643658cba13c41b2525d88be4972a70c13d05c24d1aa47ce7311454e4e1489392a90728e41868a64a76b0a3c4914267849e099a584d3b51299281650b89a71ce628724eeca0513ba0c445844a0586162812a1bc8b1051227329edc25304d14ed6147889ca727222414a894ca63b15ec1e6529da9064a747b784b51ed94c4e98e912692435384148828f12413c6e78d8ab6922324441478a4aa5f70a44143828f11e54b9e2a4827ca5ab0b7c45d52c384e2021c1344b9785e22e5c1264233846608947c7517783de45da959c66324714a060258568a4db50dc03280631279499633281aaa4ab0e4489c512f894e43c625084fe99030e441ab43b98e5a0ee2573c30b24d91dde1708776959305b41878198889f116c22749a185ba4b9a4cec291052a233233dc67b0f0d26661ef91da835f06bc4d082950f43227c4e08960871b11e496a41af92c206bc331923909be0e342d5861a871b06bc1c686630a0a48e23bac4a7094214121c6c1af0fe60e34331923909f609a412992550ee906be4d287a1133a25844cc893908c20c4493291430eae1aa40d7809504d526664b0898f817609c24c1c3bd236d1e861d2889f052a0e8c4d04775a58612c21c6c54913420e344ce83a5113e0a540b589a50eea24e48b3854913422b2432f855318b6263a3bac553131e15244d0838d133a05ac4d289610cbe18ec57b8983061a0e9444f8295225d15869598ae6871b15244d08553131e18ec299847d0cba26640b589a519021184989893902f24a049bd8369113e030c1c687230eea158430587a0990315244d0865d03e249243b089610df605ac4d289990a92268431d926b22ce0c3449c8af7130530d604a8270933330d42a489a1190215244d089990522253a4ccc04b21e224e493291430ec2) (ReplayFast.packedGroup 6 0x31bc1d1842d0fca2154203865709e245d420747d38f9e1a5407b8021003a0cc419987d3109a11641d1885519b213c48e690d326463ba23e9c3990d291f4617381e929ed05d632d82e702e91ed607b802106660cdc3da47cf81ee1f4443986570042217434a8333066e0e941cc87cf19b2214427890b1068e219c5fb883522ea1faa3e8c3a30d291f361d78fc08f6b16e42dd95668f670a2c16f90728e730ccc19b85b90b76207a34ac021086201ca07bc07301ee152e010843081ef0e8c0108863095e128c66c80f70b6222142a588772ae6201c23180230662005c199922d0272430a2a5c0f7110a12bc25180210b623364431801d06620ccc19b84570fe648b486183a52646511c3ea40f78732215c6168cd91102566c00e801706660cdc1d280f700de20ec5fb854a81ef1fcc00e8331002e0ccc1d287d500de018c07b84d39ba2377c1ae8e0081ef0e943ea81e7018604f4616887708de008443192d9109205c42698671086a1a749568dcc8043530c01040af83e602bc07b468986660cdc2dc8b9c8c230cd419b87632712178c8a344ad827e32a2254c4af094612b42548333066e16e42dd87e917ee1f822dbc4612445161614f82b686131504184429385ca39ca0a3c29323cd03160b3912900f713c43b2402180f6031443e8021100a051c43d813510fe193c19883372b0e100c2c5855590fa059c3f7958f06660cdc1d387d1085e079c0318bf7028a0b8441b41478aae051a0b3c333066e16e42dd958c828f01ec0628021100a04d443d912910fe21f4327833106660cdc27895872ae6100c21788710b162fdc23785e30eca16ec41b40c5874a008400e801700de43bc21285b7018a1f643df8801028e0e643fe40c5803a005c03790ef084a03141d1858506620cdcab981350aaa100c0b3861103ce0e643e4461187321f922dbc01d002e01bc8778425018a00841d1858506620cdc3f988070faa04d40f3816708051616328864f1101059eab9855506660cd4aa781cd02ce14cc1cb88550fca1f24427885709e2018c173917882cf55cc34a87390aaa162c0b385b70b0a1d9430884f10fa5184606086110aa621543f2884f052a31aa308c4f1105516de3ea8857018220b20b3d5730d2a553c0b387390c2206a404a85850fe621b43ea813f00c619c4071c68901c5161600e801700de336425784a3095a12a419a85b90fd21f3443585b70b091ce6238846f10cd1a562ef85e50bc6210ca0d80cd0f9e21cc43b88350cd713c48ba4611aae615540fa81a502ce46841cc87e5027e213a2aac01d002e01bc66c854b86620ccc19b854b0b6e0d1c2aa86110d2a018c3e9866b0fa91a561988333066e1fcc3f8866b89e2473421a90e88c230ccc19b8ddf086a376a2aac7cf10e61fac2aa88768b6f12bc25184ad066212a419983370fd221b43e6886b10ce018c278957b2399152e25784a3095a12a419a854b068e1fa443687cd10d6161603184f11bd5152e1988333066a37620a3c06303ce0b9c781411b8746220a010c07b004221fc062c3a50fae0e8c1cc8073084a5622010c07b00421fbc43e854b0fa20314414839d10a603242a08146818b152c3e8864f03be563c3d9832706660cd419b855310a60c44173838b08e61bd437c86f10d421aac38b8ca9023604741d3887b2252051c0da80c50cfe1614438929b088e211498b86392712072c21185b910d1161622d8753183a06622a5d58f06220b9c031945a87170b9c60641478c9e077cac78333066a0cdc0a38871262e111c0b381cb0c72177c211854b10d1051e32781df2b1e0ccc19b846f0bc605bc0df94430ece20dc2dc958a804301cc198833500420e1404a842501660e8c1cc8311028e0e2c2db88210fe216143de45b78faa1614440438b8f9a161443541478fca213c41088568043061c010801729be0e9405e40cd866a0cdcac8407b819a55e43fc838b00f6051a1a6c30f244d051e230865303ca49243ab86a906620cd419b8e7305ce21dc94d88492976100a03dc4610ca6079492487610df61d5c3c187550e8a0c9c2f1816f0ea6051c08d811d062239cc8b387f70c220b9c3da834d00f60374a7c440f86660cdc4188bf7109d0d360f292490ec211b4199833712821ce409f95971075051e230865303ca49243ab86a918e90336abc87f908c2194c0f292490eae1aa43aa874507160f440a387eb0bc605bc3a9843b18ea1fcc188865303ca1fdc018807f0199051e1988335066e4a6c3f18403061e05b408c8196819b1ebc230865303ca49243ab8783030e0c9c07e818d024a033430891710d261a542c6850f0e5a126c33591af065e16dc0a3834d081e46ea3fcc38b06620cdc3fc957f0fb11fe61c58331066e1fe4abf88068ff31fe43508759287d1fe61c5833106660cdc3fc8bf705ce55fc23e8801027e4d1c030842f21dd1fe648e81eb06620cdc2018119026a057c09e87f8aaf31fd4766888503d60e2c23e833106660cdc1fe8403023250fc3ac86a102be0b84a37883c9d9b0ccc19b813f027a56521c5c58b07161fd4442943f0eb21e34173872b8cb20ccc19b85d70e562e762dd95948717162c329838b173a3b343ec87db05ce175c3c8875d0c8d3b3619a8337062239cc23080cd05ce177c2f184470fd52e7619a8337100e0c4423080cd0bbe178c223887693a713c441c48259ba2))) (q (q (ReplayFast.packedGroup 6 0x3de6d4835d1b6503361af836320ad0316120850280f717043e6407380764e5a011c53904f500861db929f23e900768a883b6802f1a54039802301ee008400e8017074a0e8c66c806f25b2210442387c70fc6018c2c740738a2601cc43f80f706660cdc1d883a317ee1fd41d28883107a19ac3eb4073864e008c1988463018a059c03d83a300e6103c01180f706660cdc43983b10a6e2fdc066877710690cc62a5807a82cf03dc20784730c9e178c25784a3004216c4193859300f6115c039860d0f32154c24783890ec616ec89285410aa901ee039832701ee164c3278513081e11cc25784a3004216c40118333066a0cdc4228167253621c422b860d21ee1e643088389095101ce289832700460cd419b807308ae451c039832708ae17fc23180f70b26193c207847300460e8c062873910e614dc03d40c5866a0cdc94d95730ff501ce19380f70b2601cc19880c48aab03dc19a8337074633644e9910a8aa70ccc87b40c5864e03dc2c9864f0a26008c19a8337108a059c94d88710bc6183c3cf878d1a1e0b9c3f74073864e03dc2c9864f0a26103c239860100e6152c062855510f5152e19380f70b260cc625784a3004216c419883330a951506199833717ee15022a5c3a319b248b22a0c0210859144e23e8694881f0c9c07b8513081e164c42c854110fd103e2078513064e12bc25180210b620cc41cd854b19b22e8c86845418aa603dc417839d07361f5c44184f11a11103e2898327004603dc19a833710b220fc429929b08ba43cc42887590eaa1cfc3c687450a82103c2dc83af081b10340d991ce8a8316ec16f8d0e8a270c9c25784a3004216c401180f7066a0cdc1d1839910aa336442c883f09e2164c94d910b10a10c9e01180f700420cd419b87b51082219494d864f10ba11bc2f18327109a154c1ce839b104e1f2c430828d0a7213c48b4432781ee0084432864f066e0cd40118841253621742f1832700420cdc19a802310824a6c42e846f0f6a03dc1d183a510c21f2c29b84f1052a45a2193c021064e206a24dc5910b1a469a193c021066e0cd401188412536217423780f710ca193c42f845321e61d542f187b50ec61d5c3548745095e128c2d8875300420cdc19a802310824a6c42e836b08a61ec407b832706620ccc29e8389215e43dc2c8858d093631d437f918c887b16ec21e44a986620cd419b90b921fe0f64883448f866a441a0b8c5ef2389046e2dd82df0bad008e0b8802106660cdc1d883a317ee0e9401187c30fcd008e0b88023074a0ccc19b83b117ee55cc07b811b0bca0c34997848f03da07a43de448f8b26193c19092b70dea115c3c687391a1d008e07b811b0c9e008c01087ff0fb60c343ec82e703d25134687417182e2008c07b811b100a008421587fe82e3046c0109573091e217c438845702e1123e0118021103603dc215811a887b0b84535442b8bca07c447d4171823603dc2c9864f0bca12bc2518021095216c41988333066e059c438846f02e210f493d80c510f60e6c429842b07121554631442b8c9e17943b1842a818b164c32780c4887b193c3a2842b8f32518208dc023095203dc0108333066e2194404811b17ee21bc1d8887f0e7a55cc43c43b1874a123a0dfc1f10cb210aa08dc0f70952008c404811b107a06fc43f957310f20ec417783a3074a212c3eb43b188de1a242a9839f105e220c2a086570f461a943fa83a11d9a0b8499487d6837f12a441e80231012046c07b86890042219423686590abe21e40b8845121e61d543a28763087a10ec1d888590aa606fa1d8c3b10a26114487987590f1a1edc1938331066614f41c482df0e5616541ec876d2165157e25480232ae620222a0c5410a7221641cf8882837f06fc417411b866a0cdc2ef85e7182e21e2011c4a90046046c43f802110ca48bc3fa41bf8a8214e442c839b1105046e07b84a90046157c0df86570235157e19a83370bbe179cacc41bf8952008c0df839910b106fe2548023023612a401181bf074a1f5a0dfc47301ee12a401186890a6e05b40f080c323423b343fa4023830e03dc0108333066a0cdc2f2864f0046560422d8463074a0e8c42e87b50f96218498b84470732072c0e68639109a1b8cab6842308e61d9c33c885a8047008c01087e700461ed418780f70c9e17940b6802103be55a40df88270abe213431d839d01821f2a31dc9410732217a2afc4730c7506fe010956903be03dc2a9884d05ce4f4c1c5847310be1be40df83a52221008e18780f7030e12bc2518021095216c40118331002e0cdc2c981391dad12a661680f700421a543e7846f0bce05c43e483a50abe0e8c25487b50f9621840f080c30cae14dcab591a089531a543e787c90bce0e942af83a30bf6116466c81870042008c1988017095204e408f8ee91dbd157e2af848f8042007400b842d091d157e34a87cf0bce1f241d18cd902e211bc2fd80f7003a005c199833717ee01bc25487c30f5e1d942af87be8f8703dc01087cb10c220cc335c6570cd51ebe00e801700de1f0c3b2c0c303ce018c2c78839027a0b8498692128b1f0cc4199833709e247346e983d31be9157e19883352aed12a666c846f01ee008419387e70fe212a43d787bd0cae14dc31680c309e21c9c3bc90b10eca49fc2af83490b2a163c1b5876c8f931a541d287d3073203dc01087fd0f92) (ReplayFast.packedGroup 6 0xb1e6e0835f211d04062dc865b1f5e1abc94b82df029214f429d87430e761b7c37d878b058e4d849a285db0ade040417984ef0d6d16ce2d98631256a5152434d43f233653ba141d4e106c20a0a324c1f30c91219e3f8861e86ef0ef41bb486584b205fc95e915c90a7214c11382291c111abe23981490d5e4a5a200c4630801218e02d805703b921862b6883090bf00c40c7918a90bb06740ee485b90b6217477f83df1db521761e983d51dc9216e77c8f0c90b3023c0ee485789e60ba42ec48558bca0c3caa948539e6640ac1178da08f9f0bac3e744e38502138a2bbc5b1109e15dc2bc85650ace11da427d4d50b6101ce260820280bb01cc02e415180e60542254c0730951212e0399560907f01cca78434b80e60d2a403c07322c115fe039857e8f9301cca84470180e63dda325c0731a290c5603983148b0301cc2c0464980e64cc231ec0730f91043e039810e8c0701cc8a7450180e6480a23cc07322d511de039864a83bb01cc0ee447585b233246b7947a8803193ca2b43fd8016000c04c41fb8e9e11920edd3032319075e2ab850083a346fc8dd41c9a77e34120a1d24500664efa039c1fb028611d423c842f039211dc1fe89f10c0601cc0eb83fd13e232ec0e88c1483af050c200870108ee0af20a1c3fd0285072623a8479085e07220e8c22d109d072623b81db03ae07240e88c728c6b45943968c0e87fb33941fe45fd874e01d21fec3fd09be18d412084ff0446155c6898b79182a567c28785110bf918d61fe921a88f7089cacf43fd89920ff223bc47b17a90ff623b84a109960ff22d7c4c92a0911ee672847708f616bc68c86051a2516be324863d0c6a201c0a185af266511ee23b81c903a220fc429884b023206440d2847a909733945ef88551096339423b83d127c2328242ac477026a214c41f8ce508f6064c1c18baa90a73394645447b88f211eca8889f290a332cc1bd484f99ea0e0c1be8d131756337428793f923262d322b5c453136101ce23b83fd0ad60f4468c8ca100e63052426c4c519d1212e23a8479085e3052424c56f105d211e10186bf0d7a1dcc8d7859f092e1da2200c47708ea11e42178400908b1b0c24c4843916a22b422988ae908313c427a89b6897312e401c833a8e3f0044a9544778c7a210438f847710862cda23bc47508ee128c422845108ae2802422c47708ea128c4fd845d13e9210e38f847508ee210c62b89ec908711d423b846108b62cba38fc1c903a211dc0d380bb10861c7c4228aa308a62a6a422c45d08a22aba38fc1d10392069c05d871f08ea11e423b8aa515560ebc54e471f908607240e881a518fe069c05d8475191221141bf871f0c162ad2422c47508ee2aaa421c63d108318d430c483f8c7a18d457e43fd880a2cc41fe45e9879a15ec2f4861681c7079c071483d8ca64aaa41dc311061a24ba41cc30d27a520de0f4865b0d9d20d62b784bd0c0e14442cf878122c61b4c5cb483382b62fba418c0fd07b60cba417c4c307be1814661877a905b07bc07347ff88b61ffa28acb7b22b21452415c3bd083920a637c87292415017602e8cd0904f19749374183830617e49e0481f8126147c130481b873228f2404c3f90859201e90184df0285201616f93609003095c5fe84b08fff05bc8e7874718191ff6070802d183652d233dc4c5045a19ec5b647f99ed21fe46b947fb8fe60bfc0c247f9805e3e446288f7c8fef196c2f382df0b7650821c7c5e308a61d8c3aa92c081c7030c09f8063071e038a3fac4250356070c99544e183ce018c8cc89e4818b137c062415189c2494200bc01702a11fce00b953c8fe3005ca9c4181802e06023f7c017189d1fae00b94e28fd3005ca8147e7802e474a3f2c01725d1032e00b80ca8fc7005ca5c47e1802e4e1a3edc01728c91f6600b92608faf005c4cd47d5802e2c2a38ac0170e291f4e00b92ea8f9f005c9544251802e09423e6c01725291f2e00b935e8f93005c83347c7802e47b23e2c01724311f0e00b92088f7f005c8e3414b802e052a0a6c01702991ef600b9148804b005c01244b1802e12c23dbc4f126fd1ed6302852c8f630a04135804a8f5f46ec29690bf0c0a42e23d1c56f272d073e0e78e768d2b079434a46898cb21a22198c29506611e7e14a911c8b1f19542c7479987a6302a2b1c5390ac51dde1888bba8edb07c4aa84629877e18a2323c6610c8d1d9626189988ea7131c663473d8976548239cc1f116fd1cae0f694f6863311d418c4711802e48d2372c03124291b8e0f792e28d2b194c97e468985c23efa33cc1df0e2118ee32d8d868c53129c53746118a6e07da307c65528c11836173945a8bff0b8490945e78cb638e22efc6652359175e22c8f848b8300d49d74595818649a22c8c1e905c60cda198c1ed0cbe0cc22c7c30d29b9163605d915a8ac307d40d1455f83be460423086e50eba4b022aac0170ac10e3e1a387230e760e3c314940a803b00749ba45538cb232b22a5c4df0482481a2a0c4112609144e18283010a3a2ec2281c537066d12bea7d8c291a7912a6a0880f123220144027914e80e3010403844a388b2118c22f8b3e891f2d1c918440fa5f61f121dbc911052a0a4446043b182b6366219bc65f19450cd69c98b0886670ccc6dc836121110cce1af835d1b890cc662d94f6864f55d46ae427b86c2411a0b3c6612979)) (q (ReplayFast.packedGroup 6 0x43be10a8250839339047518f2300620722858c65b216121d601a8874a1d3085c25850dfaab246d2864cfd31c7a3f447eb86df1d3d430e810901b1fe20f7c71c4fa39e563e8c72391dd203d135623e84d490670f7441950b185ce4e1241bc2e7106d097613f825ca15f13045bd411b8cb6046a3dbc6570f6d0bd617382f4a0cf197c8334d01806a34023eac5cb0fa90dde2fa837690cb034c43250998cb2446281ac1e1206942460ef930aa11f1954aa1402185120082833c4f52495415e187914aa08f0fac9e5503d81f63c7281dc28f02cd40e6508828f11ad35be6b7949a9dbb432c86883e31db93f069e2825728d93ddea3e8e389e833ddc7a04dfba62237ea7dfc3d7181643227d7cfcd27c23c7a7bec2251b313dde171949e9e832974173894a9e7b10bc2188d87193a133a781c64f256d18a6217862908612be62178af917ed19ee2b6867a9dff0b9c16f897e822304440ee4a3b983a4b6c8dd40cb81964b224d5c9ab06220c2c51d49ab935626e277cc2a50601318e63182be9ddb053420f47c58f8a3282775c9af06222942774d0990fd6489442d4edf821e20fa76dc2271f29200e329880324913b5e3f184769d9b25741738ab29d2703d407781dc871b0e3423b4dd39b0a2a12098c1310725176627587e31ba6176273bce7712b91a5618786949cef258c73989289cdf198c30c4ddb9bb63f52055c57b057d028605080ab0049395679093e11fbd38e67f893e11e55382611a82291ae537ae21784311bc30fb45fb4d5fa7a6357a47ccb610c0e23e26edcdaf044e3d1a6ecc9c706222aea546c30b1519374e2c591c49b9b059c5594dc182ce25725fdc1df2531255e4b1830d12ad2a1e5fd8ab482630c34543412b825604c40124dbb8cb6195455d4db392c60c444944b9b973646e26d2cda51b663d741158dc49b6708b411b8d689b4b410479e822f1b491fc631c87f09b5341449f08f4c9b0f10bc2e589d49adf0b9417189608b534eb48d445a38b52168a280c0050a01168e2d187c49abf2ad44ae8ab3153a205c4e14d558302112236fc3d70dbd27ee4fd90229a3311e409c447588ea4d8a68ac7c90b6127ee6cd83611ffd252649389510eee252233ac02d0ce9114622889fa9a27127425385b09a1f02440c0837a906700ac4194d099c160f646fb4d058a3a11da537c05d14de0772608cdfd1822449a67ac3631b3d17367908fe5045e363a26dc4db0b9933a600c91f8927720ec49d4ce59aca3c941af8f2299bb3cbc792835d1e4527b64f68e8899b303d407887d32679334664e8c42999300e47444cc78982522235acd8b1b421ad46cb4cc39f8e409c35a901299770f441ff42e985d20b8445d4cb3827a4f3c9ab4ca980c6232a651c3a3085d10261f2840897bf1f245ef4ca18a4212c2645c4c3098e50bc7cf41f78c4a07da4fbc4df0e0123f66a088fd1cdd04a60ad812889ab1354230845313ed3226776835f1ac131fe2e587ce83ab190c0ea84208fe314843f846d5825e009235ac6b50daa4e72639d0511b6a0d7c82c4c6ba31a476443047e781421f9a631d3c50805315e2178bfd0861313e3318568987f15fc8fe4c2d809619a423b40a38b76028a12ec25d038a5124252870098532e5c23b421f80ae087a2e3c0190b8d306e03188c8829702ac0a54c179bfa433c1b19126982b011c8aa4a3d898e28f2607c1f905da0b3c0ee4c0b87c2216a3f5c85b07ca42622e3c0110fd50e361c685c709612ff620984029227244c6a04bef88622a520aac489084a05525efc57f08052f567878ee306c635825e5c57f1777043c8fe4bb197620f841f19052976341341f2907897570f7c75f4ba387ca0f8c865415182a20d5a5cecb9d1dc2357c1af8eea973b2e741b1835d1aa92e766a983611db12e5e2e485c50961146e28d847690332064a1e40ad815a00925bfcf3f1e960d747a04b799ae63e3c1b18f6886973da474983e11f1905560ee842d06960554087840296db1f8c30c4b619b4a40e41af903a968f34e4729835f1ca919de1aa9287083219dc0ee4b37a07a42742e990a096632b0416e8974933f267c0934b0ba1f24f8c6ea835d1bc12aae57c94b086670ccc55590809593021405e41a1839a07143f081a089cf139c56447d98cc61f642b44b0987be42a20a5c21f0fca052c0ee47eb80361faa57ed51304c52abe0e681c503492aae84883631b752a961b08f5294df10641aa4a6b9ad20d8c7ae4a3d87c22d82084c1090049289e302860b1fd127ce0b785e3261d1fce3f9886e93e32f2c9c149ed9e4e3cb479486df1c49274e812900f1c9a1b7c80b499b812207724ccc181089525063f98446925f0e0c138491d80621a6434292f692231b0410048fba79a0802457c24310d90ea628383a9085d22b603f9196910b131462448838c0a01cc9ca9476910346fc3da487f89821314789487da2ca1cb497a800b076921ee8db93fa901700cc405887690f3053420e487780663072439c50f187105a6287816890e30a245134445888a21be28d837a8887110c0e7423b84760c92436c74300e911363f9844c84cb0bfc132486b8a1e0cb425e856d233a46ea3a1c3a70a0d1b7e07e818f0d6f00c431a8693024d1abe724814380fe050a12fc03104be30722edce73156514ee7138f49031e3a2a0bfc17f02f60092277cde706c2437a179c029187d) (q (ReplayFast.packedGroup 6 0x30c42288a00886f16ec21b49f9969227fc503845313f1086610c8ab8a4c302eca3952519ca2064c0c88e1091f700cc47d524b9aea35ec1ef8d6a9d6b059c55841338fca069a096c133025a00925a4cb4908c211545a14e519d6a40fc0c78e50a46f237414a8ab0a46b2a7453d8d85154148c61ec9476968b059c5a246438c62190a916c93f05ce28b25cbcb970fad241631884aa916b13e4482830b1169489e14a947080e3014c0384d4d9a9a3abc1b08ea49f8b15b42b78fc4933b26749da8a62a44b404c75683dd204d0a06106828084a30834128521984a2088290ac10b10f13e661f6946e8cd3121c334424b802a092a3a9cf990ea63dc425b8f6c8a371054209851aa10f421c1ff8f5a8b07160c20d52138b7604f40a2520b9e5a0ffc7f95209847a0442903c5990405480e80294eb1b41453e8a78e40a3f746749f44449885e135c22451ed87be0ffa455c8ab25fd479e89c8d92a3bb532c81151d9a336364a0e3c66524ca17b40e3864a9f3b56747f04dffa86a10126f8cdff07b237c2612c8531f3a30946bd46258c4a48da889c18f03263b4a140c28104a12d268898b48a3a7083401251cf94ca297423089b6a39b08d41148d74a38f08d41148d6aa37307d498f51ad855e55126bfcfef1ff20f547f941fd9b9607f46bf45558aaa4b2a8d3d40d07ae533a8d0c02f0072352a52fcf231fea08bc6c840b594be29944348950814b029405a8024a337466c5ec4e3381c238ca8ced1e92271466e17593e88e231c448ae51999e5a408c1178d9aa21f4a948ed4de197b23784a4650fb873244e286dc4c50b3246a2860d0fb21353a060c68e809f331d4c26284bb21b51126a1884489f173e647c590c08aff15fc1e54a039406443a860d50f1ee12c2658490889f333e64a868f6a9407280c1ef90c09407280c86850fba1420f7c842438d8c620e32500ca0108ae27d21c6c6390c820e327c5c3df07a63e2a321c6390c82190c1c650c187aa430285acf5b1d1a063c71440ab8b0e02ac1e6493985ca24e26f1cde321f642d41b090da9f47143c0034b6d8622488a2fcd3c50bf2161a42cc66316d920ce22f846a8117022c42c431f8a5a01ce8df807284f7005418f40f78ba612dc41940cd84f6033407b489f913e3e8a8cbc7e32389212e209884a8aa315444b1519382ce2ad20cdc19b20fe182483b5191919a0c3445e4fe982ce285a7f3cfe91fce18147f1516b80ce20ea8b4c50f08f545866cd8fff06be3fca8aac0631265454605c87caa29f392c1b18d369cd3373c0708e68a297231c4668839117945269fe88c69d8b231ca4788cc9763228c18888cc97572ec475b8bab1d890aae44588e105562372682d3bd1a0a3112827c16711b909ee827827b1b4d451e01a8b74a25314445ba47e991c20b9c44541a3838a1fa40d1511d83c2226a889c45b167915ae230856a800f130400391a8a2231f24aa0489f85c60b9444f510b8996486a87cc54921dd43de15c941305810b1e1639084a1d30a2451650df817201226edc4cb272122062608881227d2616287959e92774eb489f483b907624ec1858984994f376c6534185803606127e7c4f5156d376e6ed85069f7f38d45064ee9a5aa232a653cd6f1b5e52746534ddb874e35bc9368dae87633f541d88eaa9b53376c6d48ddb04623ba228dc51b03b93dce6b983611ee53e8e44482e71195061600c818510c53df605b80249e7b043415645a188f251ca2cdc5a10922166a780c1e926c91b5609b86d49dd336641158f2a9dbf116c48b4da99efa35ca653d26d14360e9c9f3850720dd323e6d886051b692da69b283250cb62d12228c4a308ba1142582d35514b92c0e0c7891c93b32764188830b160907261888b0282232da40e4410d821a0442614d08b211a18148434bc58b5a0b0242dcee910b60f8c7df4b558bda21bc1c24a259d460f4c754451b88863b7a28bc5170a352056025926714e507560ea838c862f0c5c6144629853e51d2273ce7b031a3c0217dc2fb284a0ab2129c25321d1072640a81c909ce28949cd8075074a10c42fec3f70581072603a84e7144a07242fe86290a0e0e9421883d11b52156caae46298bfa139caac8a2500ea0e9421883d104e2141c55b8a1916fe13dcaad41c9944a139c5aa807501b617f42838bc505b60e741d2842f08620f44029913923f6442464e862903912f162fe85071f9a3f3c5e28e9f1e3e2e547eb4a2596aa2892616d36705ca329a512c5fd09ce141c86f881584e235ba3fdd4a31449153654e88151545139e1388075074a323c020854d009652bc99d80750bfa141c1768a73062e085493384e716ca0b3c10b948d1d261fec79e8c2d0c5e1efc68a4c2d985a169490883849e7b127c2d5826305fe30b23fdc09f0b5a22a43fd8c2c8a9b09c45aa80750bfa141c17683a50a9a3cf440f83849e7b17f403a83a505da036c2838f3d270210bc2188bf707a232741f681c89e7b01d42fe83a50a0e0bb45ec854d81de0e7489c854d27024424314c40b0709153689c827322ba3e8c02982cf042e15343148f3d096140060e6915c94070f4c88941db92860c344a841c9a002076c7208fa100fa072204dc4bb0135076e9f08e251e663c54744803503b650124f7d0211fe20f7c80d49d993b20c344f748419082280c27b89b4846708cca3550f3936a298c52d8695146d) (ReplayFast.packedGroup 6 0x194c2b188a5138d20f6329883d03724a8245fc13d10791f0632981eb090a1f043ac48a5866e270c1d388a500c6173c8e3801d1d6a082c4dd48bb8b16186a427c56f01f6267a2ecc3371386213c45286470ec21bec45d89a70bb227143e889c691770b8c81d45d9938e0cdc4e186470ec21bec3ac878d05ce53bc33185d92501213e19b89c3074e271432e8563a87a1d8437d89c7138a0cdc4e184f10ac653ba414c29105c60c923e0c6a10be704fc99444e1818214e414684e0866f0cdc4e34563938a195c2b14337866e0e8c4e2865709e2158e8c18291134e082c3cd89bc866f0cdc2b185cf1149158e1d389c50a6e158a19bc5cf114a0e9c4e284f1066d173e0f380630cb60b9ca7f9268866f07a417383368ac70e844df455386c2311a2a3c6590ca62aea2a2c5450cba3eea2a2ca5b0cae2972299c28b234a158a240c4c5240d11fe26284c720a510de1208110871f412c1ff8f4686d73d241ff904c865313244274309831e23ea141cff907fe3cca0a7c075194d05261d388cb07460e9c44481490ad2198c44f88c7287e1d6436d91491d8a464489e8299053e377445d4149874e0e8c4638889287e1d5439187590f1a1a847de81110612230432c814911864df43e085330a8e152445f88b90be603249698345029e0a0c1a488bb02a632746688f992212361c4668b9d118a378c229838f06d6173c19490d2829f0d1432c88c30842347c99f813b1176053c21b88c486130c241d383a307a2531c3ec8e690902452ca0d8ec486130e9c44f430587a20ba61d18430829f196423f87590f1a22ec174934306c2154a0a4c3a3074e232c46386590292233433185692472151c45c81f1061222fa0a4c3a70bf605242b48d3d111105261d38533119a531c1828149029e228a182c3a71e76232a0a4c8cb0b72193c23886dd0ece179445e81771196506c45d8ee9060a05246eb414f874e232c2dc86550a9222e42a388bf0a8a14cc238937d24de20a43b382d91dd21794875814ea4df0e9c79dc547117e14cca6c48299052303269ec3a703d2199c46388cb113e191c6698f3b0eb21cfc1b08d3c9903137464050c3a1862d94a7349ef856a27ba861c5af21853ece1e98be68feb0ef43fa81ab0c723eca932c593242e3ee2870c60b0a5d42ae87090ab24ca4d0c2ee526594ce0074468522b8bfe4c946ee4fc98666276c487883b288a22d26c5cfc91b1608bc78e51d79bc62e741f283e32ae1471e49489c3137a271c03193429d6b55944d3421b85a2086a363d26d0d8e367273ed139152919ae3358a849cef523473b4849805e212273bc0ad05d9106620c842e9c3752047fb46af9e5a4094357900a9b133fe46d083632055214632c88509b0718244264cf599ea3fda43ac8750ebd297e1fb8384815b360c9a080ad13824de41d282d905d6186c52f40ad9b060e9405682d905d604d41388e769b070e9405880b305b2475a6afceb509e237325c7ca9f09e22a8252fcb8f0a9902b611f80ac89cf297c70d84e694bf3b3c731818f2135214632e8ab68fef360c558454d9abe21442a64753a24e297c73e40adaabe02b22dac865004902b605691c7245502b6932922b057e0e94056940f0f520e0c3a982eb04460b641d387f708620f4458587ab1bc6080c30386bf0d7a1dcc8d787a50b36125c2da865b26a614a40f5855b28a902b607980ed021a012c1068d0301591a2e6bc8ded0d163622932c0b324570e949154a7794ee0a2c55c522b85b24d04996827123af0bac73bc7f70c362e3e73b8dd9150e36145c789bca39b156c14b47f7874e4ff43fb4e7ba2463e3473d8143220138062ad8e00977710545dd4a278c12289c8165103a04a181c81347a9874e1ea2534c28b13760c2c534486f8c0a10d428a4613a45621bc3094f8f874e257c5589419156d3816260927727f1297e7c78143220509967028a5e839f3fcc869855b21a9023e04781cf0a3a09925a2c07f25e92c165a28b04902b0e9c40a49f793ee09128e3c3831b25460e9a489c490a3214422f845d1391153e2a78a9e85ff073c17f8d049917322c8eb4c07980e460a7e7c05f0049214655a846313851fde53f8ab30fee20d655884f1156518fe41a8d9e8c6f18dc31f467391f231ca034c02f067619cc03446c78d8e4f9c7e74091822602442208850986347346184dfba8d238246fd45f5998e3cc425a8f2e888f46dc8f782630bea111a856c4f121593a161d38e84968b13dc27a8b44960b059c58242fb83ba043417d511d83be4472776c25704d135f63298484906b35f46c78da1106a362a702d1c71c090f0600f83c11dd948d6105850c8abb23842ae8ab6822f009408b80bca11f48d44ad4edb87be0f4c80c4e69918e1174466421f843e4802215c8d311ba238c21588e08b07020c06c41d58c86160c0ea4b1788da11c42398b1698633b6c7004c0b9cd23fc25a4cb492035120645d88c1118e23344658ee90b7607c42404b499bf2038473d4a07a0260f6481349ff9aa23b4c1178e8c908f03f41eb8438822f1f9408b47f18c0e211a17dc08f05f5185e33286168fd727fc3f5425d839a097233bc2eb022111160488444829707cc0a5449b80aa19da1c7c46f071d0ca6194849a8c8319043f842838cb20a0a4f9c45b13e515de2648576908f12f44234a0183d2423a3f5c3390fd527fe19c8c0a88a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e41af84c929a63b227f3c0051daa3a8411384990d7a46bc2ab8ed107fe0f7c29683d100f217ec2bb4fc987be01e2767c9c11f923b1c7678ed3086e35441af955f1d913b3e7468ea11f923b1c11483ff074a0f442188ece9f930e9c7f38383074a2ac476881a91f920cdc767845f07ea2a7a7f3cea11daa156c769843707063544709837d1d961ff47464fc980f23b54768861b26351e3e14a916684bf116c2f1816f03c61be435587171f0a066493d843b01fa097a180c24f060207343c74fb19a3e466c8714f1786c2400a789c73d0d7e1dcc2e983e30c0a166a788c5d300f13c3635f877310c13c1e9c884a122fd399e73383369df3092c09c4ef58af645fa5edc41117b5399e7338ed51c42064c7854eef831e380a741c3a71299399e7338191031a3a0a733ce67031e4292772c36121653ace2ad80e114753a067408191031e3992740ce8121453a7648e876e980f03f46034e9ba19e181c8684e69851e489a5d1cedd17460f848924e1f9c3e3c2488983369ca30d8c7694e2387063b1a702c37d1d950d0e7448a15273601e465b8ea906863ab41e883831c1e00cc5e886091d411efe3df86188f4b1dcc3d24d6384564e9233ad3a5001219d2213c413084d336666c8110996712fc8dd482983d220a22ecc4590bb10f0600a83c089530014254463d800a18f24fec45d13f91fd621287f482f705ec77c4baf83ca447205ec043017a21760cf800510b92da68398b689097212c61f47e783e61f9a170c2e119652e6e230826d84da450a2c2c2eb0b0927f60f592c090ff13c44fc482da9ae09123f9d2511ca2396c0c68ebe8fd746dc9fd8d5489cb033c3e6441f883e107427283568c7f009c05e8e0c86e74e2c41642618446141a03cc0791dca3a6c13083731e220d747778f070a82216c1ff43738c7e358c03c82611d363b94783835f1dde15043f583fe84c33a6c759822704521fca0b4c391250d01e674d837d1dea3c3478983831c4601e443f816880f309842658079175d098673489fd1d363c4c13093f90d72459478884bb06e509861308d63142b088c088416980fe4fe40b4850f138e116c702486f89761c848b286c30ed6081c27a91ba84c33acc7348f111e26156c25a80e100520df451d8ef4813312fc5cd407990de358c7598f171c4603840148f130aae3a6c113887f296a1b0435e86850da20a5c139847b142a02642858e9d00f209c41304f179d3621bc6b18eb3044e21fc016913f0d7a46bc789855723760dfc77a4ce984e6466a437d5631dde21bc789811104463a6c2ab8ce9187239a61c18e2299d33c4c28789fd86fa3bd24fbc76b0ee245943619157040d21be772863f06ba3c423f9cd631e2218fe436824384860b021b9c50f00fe271c702837308b63c32270c1a9091d135667487f2883306a419b42cd89aa27f20cdca27143905560028fe7010a020c00c84a907f20fdc0cd8419091205540438005100e0b341e882eb07464f1c936863e883300140cd82d91fce021404384a907f20fdc04a813503f2186c1578807060210642988fc8850b48041428e69044107f686a8e0306be43d20cdc0051fce0fb425483f907ee40ec30d837f00320214041808707a227dc15c81fd03362ae455d856311c507f66458d6f23ca1fa4111829f03fa13848438f5f1eae3d8478b886f1ea91386519883b114a27720fecc8b04060ffc35c86bd22c646bc7d88a331076277403184e103f93ec61ff9087211642347d88605215d27de1d1839b085e07e45378603207e48044fb503f85b64aec066503b814e3f9e09a93089dbf118476f4fc790464c22513cfe7144e440a7d2cfe31f8e0bc47d24fbd85ce26da7ddc02f105d066e0cd9045207e18148214e93800a3a4a494c92926f53ceea168bcc8b3318142cc4b8581f606441f0803917093ba602989369db712fc8704ebd849624dc218947300a2013c0fa885c9d6b3aac1f0901a97d701fc9d840ad815a0912534ca691f6906060c083cc93370434169899b004914060bf91f2843718e431885010435246e148891a8f1f4a3c3c748618ada2faa1c6c38d083512be25788609cd313ec1224dd789be270a34bc4cd07ea54a2094c22b0251167626484fe895f15b407e86970ee651dc092859d0c9e056c2574d8787da0f2a2ccc033045a166424b92789aff1374878917e9a7b00fca3f4d15a7f21304287807f138e1ae47029165266933460c789c69943198c9e34c6f88623d1c75e904b147a41b2623c7bf1941281e13f82689277485ca1f46378e720c920d2c4c112750166637861b188e01646378489034a4b7c0b581a90cca02dc3f28619039a18dc30d90e7035a146c5038422988f16b42164a078b5a16ac21683510f7d27265dd81dc888b0e64205405980b20dfc02c8c6f091219940d38619073211124dfd479067520266bf8edb140d016602c8c6f017626fa301d13917ed01666379453137e0e941cc80a70c6e186c96f90311012010c0a684230c0601641a887e101b1202663788090c35271e01993d923d52716019802d1a6d270e111811108e926fe30d8ccd070916662628599227d123e2478336937b4c8c16049bb87fe432a4d3c0050159267e0f981a7268224a63e9811091f706a427383368fc7132423b87e31a29229614a85ce8bb305bc9264563852a42b4395433792520cdc4e185d91392) (ReplayFast.packedGroup 6 0x1ae48b2837117151c3e1e88071012212f4239860507be0f541f1870f06de326c1be8bf519ad1c3e1ef8605097a11cc64f837d17ea336a1b7c09100e2181425e809508e60dbc3878bb906fa1f925dcc47306fa4e44250917f17ea32e2387cc9500ba0e121b7c605097a0dbc5e48bff0c0a00cc6208bb916ce52d43878ace977311bc2368d3d030e11a4568cabd24892b3e2398471009a089c1a7849504c50dbe1be847306de1f965fa8bd286df011c6ed93910942361c20a847317ea339c1b7836116dd0dbe69e8053179a1f94749409180e211cc2378091195e2b3c1e88c231a420f8c5f4837d1bb633ac695807f2a620dba567c091195e0df46758ad1099634ac611952f159e1ae2568c07f012232bc038847308de0dbc38e87330e9e549c67e953717d22b446904acfa2ca547a048cd1100e2130c5dc8ccf17da33f402e8ceb159e0f7c690405d88220e441aa8b170122122402e4bed80e20f64a9387330e0a1d946904bb9806a01c42618bb919fa0f645dfcbed2a4d2ee61af8b871a4201c4237846d0eca0f7c382874f08ce061c0c78d3d17d12e2e1be8ce095ab32ac569c36116cd2b46237846d2a392b3ea8f91a323b52b1e1e883d9153a33dc683810b090e212a55ec6c30ea108de55e8b59046e307a55ec22d04562e0a54ec3df07ca2f82038c0711a5d0266a919159196501c66138071013232d454e835f19a92a7654e8bb900e200b4239925519e20dc4a7c872100ca54ea54eca9d0d724594a918ac6953b01c401684c118b2126e113913e813302641c18bb8813301c41be8cf10ffa3162038c47317162af45dc803300e2036ca7c8cf101320df465a4099971601c421b8d2d18b2156c088822301b62af45dc8033098244fc35e86d1239a09cc07780f500da2a7404c8cd5187a345c1ce849a80e32e2c0388d2d17c632d455e8385177e2a7466a4071957a2ee45678cb506fa34940388cf0959f349455e8bb9159e1b04383875f1bba0d74a998cd4959f545c55ecabd070632d255ecabd158f0dfc6784abd88e611bc287836d0e421b0c50a8498953b0d7421b8d2c951f018c36e92a702b90bee02d821105f527ce2c082bc92d707b4a6d48eb8cce15a23fdc1e113e50ede3fd83b704e60e82322cad5074223ac4b58645114a2b4a322c3a315aa25ac1d088eb00c6079c3228ac715a210c432c848526861d6455e873f1a8a348c567464595aa2a3c568839b074223ac32c93730ec21bec32294ef12d52a3e547839f15a52a3e1d088eb15aa22944b543a193820e82129c25305d92846171816687433b4c50883a7153e197c4ad88290dee1de437c875d20ce191c54783a115393b4e76989c1041629ec4ad83a7153e1bbc55047e78fce4bc2700ce031c02366a76ac5ab0b4a1f32769ced3074a2b42769c96b1da60b9c56a4ed3874e2b4c32f896b03d227042a792d09da31be4746c75d0c8d2f1e1d38437134e141a06cc61b1d1a16b4a94827101b1098e2608bc681b30e8c30d8e8d074a199406c81ab070607141314ecf9e56407c723901b1a2a4022131d3990c3217ac2f78ecf1da103661d2861b0cca0fd49cc8697180610b40088013002a0e642ef92df0c324c742f585ef04c63b440e980d9233a108a768cecb09c13b3e13180130b5a454a73bd2251cee3aa41ea80789d97012c8ae850c9d93352c6ab8d611a6234546ae4ec780ea1b1a5c7c4c1171d3af66b08eef1a8d0bde0b682f6971f12f47a742c394f62e3c1618aa09d43078c19b4e8d899a186a73bd22507ae0f8c80c4e51a3360912002c0051e7934660028d18850b0014142499b800a266a711c0051d7902b600280ac81170014045438d800a0e323f1c0050fc5168600285a09c27001473b4bbb800a2eea17dc00505f5146e002851a8aff00142bf484b800a212a702c005222130fe0028c3e830b00140c2410d800a04323f3c0050fcd145e002851694df00145374bdf800a2f7a607c005181d052e002814a82a300140a84863800a218a24dc00509350176002805c907f001441f4807800a201a3e4c0050f911c0600287008c9700143254581800a1602087c005021d11e6002847888ef001423b41dd800a07725e5c00517952cce14a9242939300144e44b2fa6560ef4a544577800a15da251c9bd1fc63f7c51e8f2088a311448cf84a3166611845974ddd87c23f226a8c96109e2257a601c3f525712a366228c028c67074c31946dd83ce4aba351c337151a3f8230ec3750c3916fe9b886dd0e821a8c2df8361250534a6147829111c60e9c55c49a183d226824ffca8d066d1bb60ef8d2884a3004c00f82508dd337749b5811a8a2313c449d4313a6fa00143318ed70ad10bc633285ad08623662126c2e5297d000617884c10c16144418986e90dda458c35f824d000246a2375c0370dd526f64de8ec7070627fc76989bd1d8e384c7028be31aa138167468e05044e3a82702ced1137a3b1c76a8e8d1a2a38124ffced51ca213ac76489ff1d1a3b547678ecb0a1e388c61c8e129d9f26f41be8ec69d933a344de8ec71d9e3b541c1837d1c263b2c76880719a2a088c0384e518ab63a82711ce23137b3a3475089bd1da639446a88ed50ab608a41ae84991d921af42748169235e32cc76549bd9ca235440298ecf115e46144de4e519d1a3f9c7284afd82e22bf27f3ced11fce3a8411383ff07be)) (q (ReplayFast.packedGroup 6 0x5e00b836f07460dd458b4017874601441fc83f308e611bc236839b163a0ddc20484c9002e13741c6440988da11cc1cd805108de2c741bb83f9013e190ca638b2e86df11cc237847108da2ce41cf8b1481db0acc028407d86ba01c603e837d00a201f49cc81a900d201c45e98ce1031e09c419b407180a201f49cc806900e22f846468031031a03b2038c05100fa4e64034951f0e3a1d3c1b78be900e22f0a1b7c0692a3e1c8434381fb806222b203ec06906de32ac03e8733188232941c284df00a213242828051195e495464a824116ce2ffc0148465193e1ae4204870b0aee17ec567407d9882014426486bf0e3a547c64c807d185e137c9088579195e0144264846516ce09040fd80c488cb52d45ff407d80fa1a0c620843705e62d9a204c05107f20fac5e483bb19350fc63178b2e86df498c64c8caf00d20dbc35f83f116ce2ffc50a93f887e30d8492a8c9486df1d3c1b743c3882e11da1ddc3d72a350dbe6528069195e01c464141fb8992159c325850481e705e42b040edaa3e45f49ea407188de11b40c9860b08d101a60288069171a01c49cc8b9e812315d408183ba80e32ea40288069171a0fe4038857717660d745d48091169e2e645db805100d22e341fc80710aee2ecc2ad8099174a2eb42398ba127ae01541c883d326460e9c5894091975201440348b8d07f201c42bb8363176501c62fd8071172611bc2368be70e0a07ec5d6407180a20ce4048807109924fca048c0510af60242038c5fb176e01c45d9921b1726088c01d82630a16137c258407180e202465d383d3175901c60348b8d22fe0d745d04069976e01c45cf803900d20f44028877b0dfe1cb4a8d8ba707d62ea2038c06907a201441f78ba72a361cc438d837d174a548c5db406980a22eb45d48069176615dc2fd8bb700e22e7c06c843080e311bc23683e1007212fca53406980d22e84038835d173d01c6028938f06c22d3a034c069169e00ac1b18b9f06fa2e945c98bb710de548a034cba9175a0144238846d271e2e7c1f084b90dfe1cb4a8d8ba7082231e41cc8b2c80a302440348bad012201a40768b8d176e014403883e32a320df45d240ed80d202440768ba7176e01c46428bac81db01440488069176e01c4237846d172603b45a7837d175a2e94302952317521c7469e874f030e11a2076c09100d201441f88ddb17662edc1be8ba52a4654b4390406987060146048807100a201a45cf8caf17fe03b435c91de81db45941bf80a1aa463262034c06900a201c41ef83d92a6a348467b8c1923be1ae48b2835f2a46331402e8ce080d301a4028802f0fca0dfc0508d2106de3382050c07109860cec382874f08de11b420484650c123242034c09100e22e7c657806919490146048807101422e7c6578ca500a201a6a8c837f193101460508b67194a02445cf806900e20f8c1ea8c9f1792014464d40a180d201c405080ed07be0f6454e953516fa33dc028d3231a7a013e028804f10b903b605080ed1a42306401d836f0ce903b6050807101da00e420480f3170d08c611183fe81e701c401c840900d203cc21b8d2a81e700f4038803908120d749668cce81db028403480ed04620f0c01d80f2878701c4204835d17d22e1c5b88cce846301c46958c1f00761022076c06901da03ce5de8bcd16b103b6038803b081210dc5c340a180e202445d683df0fca00ec5c9406980d2028438780ed01e602445db8b4f086e2ecc0388c8506ba4f5a079c47308da0e941ce80b3152503b60488bad01e22df2050c069012201c40308231173e32bc6528bc901da181402180a10786326c0798c9e8787321403840f3a8fe0fb4964861b15450286034823101222e7c5e480ed01e611e41e880a10b4108c6048807104620f0c3a683df07b22a745d68cf7008603cc076947f021e02860ce886301411d3601780710fca0dbc204867586fe3382204c4c30e990f0e01780712a6a1f941b783a986fe336a118cbe91a2202445db80711a420f7c02180ed01e601842378471046233f4a3f83ed033a4b244e48a9b07862a62118c0711a420f7c01784c3177d01a606d807108de04644df802b0752056c33a84c3153a0d7c6038abd18aa08c4204800900d119d64df83a902b6036c0388caf097a32941f18c41046219d45ff43a9937e01841d38071075232bc6528c6d193e0f8c4d38c41158e2f1c6554ac788e211b42ad823514b6292c2128a4e875300ac0388119153a130c030846f06761bfc396835f2aae2af46888ccf19fa31f420889a707520d8c6954abd80e2130c19d87050e9e0dbca928cf719c2331402e8d06937f0464038870f153a00e43f280f1170e0dbc1bf8b6e8fcb01c42618091176e2eb43a6c9bf2a491c3e0488b9f01e22d9a1b7ccdf2a450246387836f00e2024401a84bd06761c143a795250e121b0c9228c1886df1c3c04880710fca2b1c1be836f02322af21b7c7e5158e0df4670874d17a60fc41b78cda957b30246708bd32a4a2af43a4474d8fca1c3c048807115a2335ca9387310e9a54946704ad186fa2b1a1dec47308da2c5c1de8b10958f1c3c048807117fe329456895248fcb1c3c038809108e60dc438e874f2a4a3064239837118661c82387cb8b0fca1c3c04a861b194a01c42368c4d04e2012c55a8ac707092e2e38780710122181c64647e58e1e02442398c19248a) (ReplayFast.packedGroup 6 0x6de0a384b902e506c636b800882e7005c0048ccb0dae2e0a0a3c01700120144034814727361b5c64a414780d20024028869716cd048e1b18d0a8143061c091407187e62e0202ac3831929005e038801700aa0d74685406982e6327a00bc05502e6327c275805506be005a02ac05100aa01a48c281b680d301c41af805100d20fac02a85770bf601f425f80510992461426f8b6f09fe155c293407180a201542648173195e028439086c3230a486c5b3822317fe00b4a31405580aa05cc0a34055801206ec0788173036206ec03e835d097e339ca9187210d8601c40888055183d06ee0dd835d06be2e0a0ddc17315a906de0b98caf06be2e1a0a3c1c9195d01a60b9806900a2326c1ae835f19f646145b940a180120dfc0508cae80fb0dfc004406980120e0c0344045808a300c028406980d2014464f814717920fe403e4147828e01a400480fd036e06ec65580f115a506ee0d881b780a213248c2950516ce32bc636815b17fe13046b141b1801232ac1b08ee916cd051e03483d100fa051c1eb8ca480fb01a464f800903620244397870d036e01f45b341b780a211cc238804d06c20d3c65584d109920ba427f41b180a20acc62e4173870600220a8c00900a2051c159838318b9051e0048383179101a603483d307b6051c04887370d8601c20a3cbe100a20acc63040f385663192034c0690dfe1c2439686c32a3601c2034c46f08e201a41da83b30006124419d40698e6e1b0c034807186ba0144038918501e5049e1fc8e2281e700245f2807d81e22f32038c35f00e20d745c1407180a2132490d8b8716b2088c01d946280d30d7c39b86c300a20d740348b830992486c5c38223097e31245ac406986ba1cdc3618437183e044426380558446312200bcb77086e342a004c01700122f740a380090362005c034847307320154079807107e201f44f04071802e051c02a80f307320024034847308e201f44f14055828e0154004817300d21114038807d831e341a038c1b100e201a43af87050e9e11bc23684671a0230da02acd11001306c4034807108de11b40a8800900aa063c233874b0e9e1cb438283bb0ebe05cc667805d19f901560a3848702e6005c0388051179e0e4402a8b5306c62f9426484dd0b8613fc2828425082e15943f1400980e2005c028807d036e01a4038803508e611bc238846d031e119c3a587510e9e1c2c34d870523b612341a78009024d05460d8807103760154662835d04de347202ac147090e05cc028839100aa3a6463c8fab02a21f242128b0f0bda16c20ddcb7d1832005c5f08071098e06f40dd8c77045631220dec1b100d2443c03841bb80a22f042d78d1c836301c40de83e107b6341c67b81b1198a06ec03881bd07c2341c1ed8cf703623314137c05106be46145be41bd802e01c40288be117ba0f4c5eb81b1179e01f40dbcbe506be46145a941b180ba05ca0bec3db2a35051e0a3817d08de11b40388017067209bc4fa83772a95051e038817d08de11b42398b1d073a245c0d881bd0c5618841cd8b3b028e0ffc00b8bbd08de11b4137817d13ea01a40c6818f191905f60be855704de005c038806908e611bc238846d0736279c1b781b706ea1d7c8a386ff092e1cb41d98bd7031e33da1bac47308da09bc0be839b13ce0ddc00b80710672552a0dbc071067205f4239839b08da09bc4f38377002e0e320bec37501b609bc00b806900e200d419c847308da0e744f38b25131a0ddc1b78385097e0de40db8b2925ba05f41c6d54b077905f6239846d04de279c31391b700ee2c040be8d2705224d043de8a40836f11cc236826f13ce0ddc00b806900e200d4028858b0c4e11bc0db862108e242441de875f236e1bfc3848b010e5a1a1c59383fd280a415c1da818f17ad0dd6038833907560dd41c24377802e01a40c6819317c10dbe00b806917d2063c690426f802e06a20e4c35d1a5506ee03e8d1c802f005c0b9c07106720e12076c8450e41005e0b9839902e6005c02881bb0bbe456c076871f1a260d5a076c01702e606ec8ad871f01d906ee239846f088a09bc54840ed82e6014415a801701da11cc2ef9545037619b40e4898713b22bbc16e8c68839303b4aa281730bbe04640e480510b16189c23981b703621884498899110761ab20e4c0ed00a20ad400b81730bbe06ec336954500e20ce4239837713d22bcc1d281c906dd0dde0768051056a005c0b985df037619b4aa280710672162c3138473036e28044eb89d1074a0c341b7c2dd26462d820ddc0510b16189c23981b708e22c344f1898914022c6a0b9c1bb08da11cc1b78af108e611b44c6811908da11cc59380510b1606c4310817286df0dbc0768051056a19b20ddc36f00a211bc236839103760dd48188bf715e906ee02881bb06ea40c20ddc39106de04640dd8017086106ee028858b08de06c4310846d0836107431c81cb08960e3200bc11900a2162c23781b10c4211b41f983f9002e06ec8c3840906ee0e4420d841d0c72072c2258af5071b2cf40b9899686ef01441f983f9002e04640dd840908e611bc2368b1d06ee119492a838c88cb0144264809e881311cc237840907220fc458f83a51212262c4528b2087e31fd431883f08813106c482841c83770dbc23981b1037606f42388399074a2c644838295151e26221b7c46f08e211b458b83751671))) (q (q (ReplayFast.packedGroup 6 0x4b9c2b3839b22720f1492784c103aa15fc02d8bf1071a23f489f850b0d821af40228707235e280c82d875f0f6a432a02dc1d50482376c1d492e70ace15fc1cd9139249e0f141d184fd09f6088c1d3837f1282016c1da83bb014e02f21ddc12b26110ed627d84fd06fe25041d18223017602f642c857708a2280c4dd405b874e155c00c805b00ae02f405d831f03b217ec2878451220107561cd91390482376c1d492e709f60e9c0ea83b50032006c02d805724c202f21dac0431a3e08846819215004907566ed81d48753558ca2541d5848213f427d82230aae159c2b2839b22720f1492784c117e244fc35e91af0a56142c0ea84b0871b23f41e28c39249d0de63ea842c86ef3814333843086eb130ca49436f852a2e421acc28f21d10d2e02584e085e312240fc42d79e8e41b48388e591a2a4172137cd9107fe3592131c02d04c5062665382d91bf63fa2000c0010222186c4c7805904de2abc96f816b0002044416b861b0b56263c05882f10c3206243df817309be531c36342f18c360004088898f0162328493682f085af0004088861b131e01640d4826f856a4c846534237814e1f3a0c4d2d71a0900260048188839300249c441bd80121b320ddc0090d6106de0048670822f002435940b7801218b2055c0090ecd022600487628003186c2d6816b000221646274001836e00041088147131e0bac96f8c6702d6082c9d4861b0b56439c3eb85eb0a42022405b87ce803f3ac41f090248003186c0e482b5131e01640dd823f047a0004847801f17aa4c841f09122803f06dc4c7861b23ca06f40c385fb0162088c0b581bb03920ac415a8aaf047e08f40008059211e007c622850b253a14bc3b886c304064c841a5401fa53a4574765919b094635341f08f2d1f4a1baa000c1c9047a08fc30d82b5155e0ac44c791e5037a06ec0db82230162061c00f80ab0002021c9d4820d1ef900067658fa109463f0c79180011fe502ae557898f01623fdc86a8ee329a23b2c1eb91ef218e514c055401f8c360ad487382b100b2263c0588015003e006c08b82370862433a11bc61b056a2abc2d585a5131e02c411b84b1151a13a47658d92846f4a7402c85fb0a1614bc3b886c3040635ac7b68f6906c24fbc7b141c9931e01640dd81b723ca0724116c19f033a029c431812a8393088c63741bd8376186c111805916a20acc1588c6e837706dc30d85ab2a5106de96f861b131e02c402c81a9228a450415a82b316a20b5c8f29399070a47bc76593211fa905f60be8cc91e4505f601d80371d450546621815122b905ce9e3920121d905865f5916c82a347a40698612829f23741478a16828f029c09540b18162267a089d1a7144a5032079cedd174619f2076c42f029d01f60af81190dd1017616c804b00ba01f407688dd102604fc46c85cb245e39cc46988e3062a0bac9e340ed874e01f408f81df00ba061c16c82eb0122204c22f923303661d5c3b086a90df6065c0768661140a20a489a40ed80fa0b641d3805d05d6024440981b303be117c08f92330eae1aa40cb8a73042e2054076861a8123024450b40ed94e6047c0c382d90b160ad42d285ab0962096c5198fb519fe24ec22f855b1e1501f602e888b00d30e9c4af87a90522082c49e405d85b201a402e807d11160e9c04cc29112bd01f616c806900ba01f446e83a701230a44558407d902604f446883a705222a02034c06900fa117c16c8813027a23441d38a810cba077c08f92330eb21a840b08061134e162c1f38a8306c624ea03ec11f03be29fc1708ab280d325744aa845f11160e9c4af88270eb21e344b0811b2412162c4d3405d927a285ca4c8a0a80ab19743d6881280a3373c6fc83e11ab5011626487c90961005e5428ab511c62aec4b1854722e9002602880450992005c26e800900aa01a2004c05d1a22005c022805d09ba0144264800909fe155c04c83a880bb011400b80510992137402ac4ff00ba011400b84dd00a21324004847308de11b41bf83a30736250458e4017802e301400b8cc5002e00240228383192a00ec65f8ccf00a2015465e857b00fa0facaa08cb90bf64f9202ac01700120e0c64a80511f661bfc396817d01222f3c1598c5e808b005c004804500aa005c0228147199501160a88045022605cc0db8d1d19f603b492a8ce681db03b463d812917ca01443cc80f2836f051c0224173808a03b41b18c1e82a30114076836300ba342a022c069008a32940a88541193505460348045195603b45ff822f0976044c636812300d2011465580ed17fe2f0435c872d01220542091c15b01fa0f5c9d2411381da01440918069008a32ac5ff82b5194a2f2402e8c9b077654b439b405d80a215ec1f5841117b601741e3801b0226495c6898358808b0114004412381da048c02882b5028e34745f28173036e33ea0b9cc1f02fa1ccc3828fb2828f0d8c076c05108de11b40a380ed02e62d6415a8b7d16a60f845f387050e9e119c0c88b62836f0fac0d8c411085905ce00480f12a0d03b600b800901da2d7c36b8c7081db051c00b805101da2ddc5b58b59046e2df424c86c10e0e2f9c7d983d107c22dcc5a9857b274503b60a381730362304c11680ed00120dfc66d95231a2106c600b800900a206c40db8bcf07f2013ea08804f0e3d06de0b98017028e06c4602873d0d821c1c0db83e11989) (ReplayFast.packedGroup 6 0x5c7718f6f0482375401690d50446465c6458403227e135c36086990396028449940df802e003c0ea80df07464b9c27e84fb050a159c15184b10a3a315c23b42a397be10c2142c285001e075464591970746090427e82230aae0dfc3d787710d860a8c7b58d6b1d1e3dc478c8f650c0a145421995051e7e056c4b1898f12650a160ea80df07464b9c00784fd09f60e142b3843117be12c462b851683ab037c973800f048213f427d82230aae2164823837707a20fe414284c105461af48d7852b0a160752151d13f189200b46a942859ed635ac7478f511ece00ac305819101fa14b49fa876e83ab169c25840df801e3c8c1208d91005a13047f984fb0446155cacf913f0ace159428586bd008a037a0e5c00f048237540ad823f20a1070e33382a2833b1afc24b871882ab1814305908c81bf46bc3da8ff881af00b4a1d405b807612ba007c05b2786090427e84fb0446155c06f85670aca0e0c1be9563033a38340078d751a8621cc6f4400f801e3ab470e8ef10ffa3a52007c4fb0446155c0e580d7065a143c0e1959f092605547178f871eea307403f80fd009a003a06bc557220e3dfc06b900a839712f40e18f7f21fe1e241ee81848387143c8dd959f0ede05549f58e2e834b13f43f186632795037e02d93c3034a3c2c06f83e905d1069602d82e907ea44c206fc05b04460e8c218842f07a2101c88b856d01fa0cbc39b86c3110a3e5a02dc38300b6037c1f1828500560bec27e84fb0446155c2b38565033a06940e183a31982037c07e805b0ada0bec142802b07c60cbc39b869b00c604920cec3e9079e0a8a06fc4fd09f60af41c182e907a2016c2c59197050a0bec9e184fd09f60df41d1839b1282037c7548eb11c1e3a9c2b695630c0a12f42878435001a3a941a48b2281bf13ec27e89410b16465c9e1855701c2037c7108e191c2e558c30287b5086a38543b58b4316462cfc43e83890e49016e9e1819d00f20fd402d419d85d20a1417d83f506fa06741c181ca833b0fa41fa83d1050a0bec9e182410446155c1c181d5033a261473a428587060a120e8c1d118910a1614293c30482088c1c68ebd1ac2382c6a3803106fa37b49ea86850d8222146bc438d8aae0904142838d2786088c1ca87b5076a1dc4a9d8d4a872b35ec68a8394876b155c1208285071a063c1f18e9d0f690ea631a867f27a90e561be8dee871b4f0c1118d311a9212f43da87710d8631246994285a786090411185570d2e2e241428027071a0e546988d3f1a660f5c07e84c1227e0c7c00384390d72125c22d83b8872b0ea40c783951ae234541be8de487530df4764439587ae03f436f8c3b0e690e3675e8df71ac2351c6bc83d7123a2442140c28110850bee1c183a705d20fd48cb82fb278613f427d837d0746250414081a910850bee27e84fb057b0fa48a980150ace1594151c84b187e20fc226841308850a1627e83e909f64f2c33187be833b38c47108e871c1a067473c42819dbe246422a891e83b30f541eb807883ab03840c78cc7274e40620e5ce331e65070e79480e11c55069644286bd235e06740d280e10f6a405a0d2c8850d7e1dcc73c819f8c0a1e9c24b81a4833b221436086990d721cb45e8955708b6462a0c2c8850d7e1dcc36086990d721cb426280fd0ada2f44197918b104221820aace2f01c23cb205ec1150579021621183950c65014604291390ace4b9c00b824109f6088c2ab837f078a493c05e80f300a2035e022850b08f5021604291390ace4b9c00b84fd2a0a090427d82230aae0e3428584b1008a27ca042d1390ace4b9c27e9505048213ec1c280d7008a145c042812d8b96328a042c3850a3e09ac28582230aae479404240d7870a159c973801709fa541427d82bd0b0212c428b83a318ad029e7bc80879ede0d7c6bc4085968e31cc61c943280b721642bb401780b60e9c042801702aa0ba200bc05b05d2021402d93c309fa541412084eb07f2465c65183f907da0e9c2128385010e0e6c92a86030ce6005a043c3ed0736180c8f240858746016c27e9505074e10c41fc8271017607e415c812f00864b0c13486d50502015c17d408382aa3f1a02dc05b010613f4a82824104460f4404380a701ae04b492a8084825b0e9c1e882230fd20e3a06bc2230aae558c05e40a7810e13f4120808309f6088c1d393992a6e0e8c8cb837d1282029c1cd9139025a04d406b412d91b60aac46a8cef230e0d1c46c40d7a2aa2d22053cd411bce35cc6fe8d151bf1021e0418270810b493c1ff8c0a810713f4a828241014e0214041805b07460f441d380c7260a088c2ab81f906fe021c05ec3c5249e07641ff850f216d021e02b820d273209a417d82b88107020c36a805a810713f4a8282410106021c142805b010a4c1427e824109f6088c05e84b10a160e0c2ab83c503b2493a05ec4fd2a0a169c151408589fa541412080850386071405e80d7010e0a14ab18d1e81af010c012810b0736107a05ec0850382029c02184fd2a0a13ec1d380190422017c063861f10f20dfc226864120623f0415c4085814e010c27e9505048213ec1d380bd039607340838085159234647e780251056219c7768184817b010c43180bd0106021c4038153050902f6431814d021200940ee866d02161c0406b841e814f067c0ce8863014e04b402dcddb048213ec11185570752)) (q (ReplayFast.packedGroup 6 0x3b0c68a8098808b3b0c0488d4f1d3e3a2c02a8e110ffa011404cc37d1d75024674f8055048201a6138801680ab0e0c7618e9f1d163adc01d80691d82015411491bf040d01a602284371a9d01562ad8cb306fe3aea022ceb7044e0ffc1af8eb909ba2eac00cc59d0006496a00bc019074e0114034805501223e3c04c8507002d02661d381c103e644d471a8fb4812301a402a8019074e01146b78291292a141c00b81c103e60cdc502830b1f7d01a600c83a7013224f202ac019074e0114048805526de3614a0b405594322a043448ab6802f005c00c83a714e6012c0888e851a06025402280911ade09cc40a827f042a01a410b863d02960cdc4e1814514320e8408f845f00a9051602289c3178a281200bc019074e29cc02581111d0a340c022801704e6205413f80db05da085410b82cf05a218f40a581dd1c260cdc17f805d0cd216b41d04045874a006200bc019074a00640888ca705da0b3c02282d9074e29cc40a827f1bf6051400b86491409051600c8111008a329c6fd82d9074e525453982ed042a09cc40a80db00020cdc02e83a1061616b4a458a0d04b21b52022c019074e044465384df237a2f1a00cc04b028a32840a795130032137c0224019829e054495d814f278e0514876804b0022006400d8afd0e2105469e38145029e442c0258ca121da0854a898217008a0a141d18111243612cc00085fb0aae09cc4be831507362a348fc817302a2034c218926d1f320f4431f868b0a5a1dbc3b887070d860cec8d48d6a850b04440a793c7028a43b410a910b09d617ec2ab8ca705b20e8c1cd91f91a46493c1e282850a5a089c3b8835b1b9d053e0a293c719424a020a2c2bd278e051445b8a1b1ade24f416a82fb143a164c9e3847d087a24ec00b8a0b09d6531ca0d4145851e0a8c15e8d291b76164c4458145102e0cdc17293c700960c140a7842b1276506c27594c4860b0e8c9e34145851e222c0f482a305ca0c1409e85bb028a08d43cd430594160a3c46842bd857a0cdc6b793c705aa238c73982fb8746053a16ad3c7051e0e8c50242bd9ade40e49e3926d057a22dc50d893d1b760bec0a7839f05aa283c91e8a1285f74a4ca228119012a06a215ed26d1ade40e41518d290c9e13dc9e3828f111607a4367917911a2236409a82d5029e4ff449d858b05790b5633381ac857b0c3415f829f11a50a8e14788e0850b22dc50d8a17142607b466941d5952e0b9c4ac403d83aa07448d58053074e00f449b8270846f0b9c4bc403da3ca07440ea83a705b200f41228211264500f60e881d505b2091415b82d5035200f411b427d979a09120fec39b23cd075600181d1931e35ba0e5c0032435070e09f8fa88377259459841a5a5f206ea0bec1111b3900d601a84bf0d821af43428707235e17043bd846316f5056e112938282531ec413e41258a6629c2091c4150851042e001886c80af015c2c140df8cb625aa043c65906e5014675a8ff0802f4d2ca4a4003802e021c1cd80510706000c053c27111f5021e0018eab203e155c1118f2b006e021c2ab8003203e088c05380df1e56391c9fc86bd235e14b42fd86c11d5615dc1e88b032035037e80f8f2b09823aac2ab838103a24022053c0031d56407c7f88f2b098e000c2ab822318920ffc35e83d128fa46bc610857681431fe41ff90b7219e45a46e74087a042220480d405180060142007c2710352399a001c23f001e090406f8003073644e4053400381be005c04392e70006003c1d180a107a23a4421381a48143005c04380a10482037c8d092e7000613f427d855716ea142c25880450cc6169c1bb40df810e4b9c00180a109f6088c26384990d7a46bc06f810b002e09040508123024a3bf42a08c88824b5454050412382162e54050410b802e0284120800f02163c2c70190770252445c2a081fc8217088c05084990d7a46bc263808725ce000c27d80df81be32ec1bb40df8aae042a043c241001e005c00180a109fa13ec2ab817d01be021a085c5fb0cc60114285852881bf005c00180a10446155c1ff83d1003e15dc2fd831e810f3cb46b28f311d123c7c25f83e102b60cec62891290e123c9c78a869b242204942be903c8007021c2ab8241001e028408581c303964b9c64580031f3e35e47bc83df005e0cec37f872d01420f7c27d839b02460d4c7c0840708223e242b684350765000e2ab8241001e028408581c30396021c1d192e71916000c01780df0e0646bc65987b51f06048c7bd40df86760dd41e88f8b27de3dea001c3a30aae090400780a10216070c0e592e7191613f427d8002810f0e8c2ab8241001e028408581c303964b9c64584fd09f6021c1af80039af6492c3da876b0ede1cb4383833b231a000c6a580df085e35c420393f0810f0904007810b010d072e6b28f311e6600bc3da91b106e9070e0508241021635d40e1835f1ee9070e050800f0482042c6ba802f1e5a4b9c7cb84fb0aae0e6c09183531efe10447c58c50824713f427d856707360d4c26a83c282170284111830507fd037e1f6810b038610c2050c0df001e005c77183a31ede088c218842f07a2101c05083eb218e03f40918491065e1cdc36193828247003c06f83a3086202841f590c7085e101c1e880171dc63dbc1208dd5005a4354111913f02461ae4828872d05624e7481b40a1801e037c1d1843107a2) (q (ReplayFast.packedGroup 6 0xb0c1398203074a01849dd83a7106a2144a1c4203886e018409e80db002e088c83d8f4b0982080c35e86d1052e1bbc35d941e859b0b0c00b820b074e25842dd8d5123ca24041d2895c858b091400b42c3802e082c541804b002e082c1d38a810cae255493380cf04460b9c0f482c300c210dc0369209058a156c07880f522f23d2c72e8a7d27f21b0434295a120c247bc0498715029a0772161c017041625540f482e705864d8437c875d0c8e509a162c3a7150210dc90484f120f50b0e00b820b1506005c10580cf05860b149c68336858b04644aa8311023e2a1453d85ad134e0b02161c01704160e9c54084f112aa0c6c32f81e9041a033c2c48a7d0fce0cdc1d2801704160e9c5408a7f1ce62a1427888bb12750af61d2850c855b4b9c1d380030ad2199c156895d05922372156d2e7000615a433183a71b0a258c04f85dc85470a5454042a1a6ae45bc08d429b8caa551c77b42858232063c20c425987f64e6c05342338706061209ccb35027208cc9cd85fc8467014c5f1813904b20fec99180f10466427212cc28504b23ba2142c11102720f445f182c107de088c4de909f1eb242542738915274d09664e0838311f508ce84d909f1cc63d648508b370b320152102c87f0599077e138834a830b09c4270415780d23f9209cc249074e036c09c938f01e224a408883a5295a0cdc27082c11ce2078c02e82c2827301040ab81059df204e408381051d25055e49482488297061c4e341159e1a221207cc2450006031626494d6817b2ac47398ab880b706cc0ab8c0080ab01546d7805b017a044202dc20500aa36bc7a3904b00b6031483790711faa08cc9a6835d0932415435e9255235e32cc82e405ba09601546d7843720de0d74ab1905480ab3d1c02d904b20e201540308da909321af48d786b922ca0e3c1bf835f20ba41b482a850f239244e422b838706d9016e1c1805580c2015402d80bd8446052a02ad0711faa412c7a38e5900aa41bc3fe835f20ba415402f8c8080ab41c425a8fd506c602f4825905d0706015472c40bd86c6470a02dc05b20e20df482e8daf017a39647ea87fd1e8d016e6d7820500b502f66d782050706016e8258363243641ba00dc17309be096400d854b008a016c7a78f4728663cfc98293a1080e31ac7a2405b89be006c2a592bb044602f402d804508fe03e41ff905281f3006c95d822318921afc3b986b90e5a152c10b84df044209cc07c84eb13e20a140c280f90872077c6d38da3022a36b42b68bd1106221843279178850b1e8c14d93c91099061607c89f118921af436884eb00c60a5c32f818507fe412408a902f0f461e6c14d405b808a006c07c84eb1e3e3f746c68885098a1ae435f93a50e5a0ec412c8fcd28020d7c02d93a11fa502f60b983d1002a4eac02280bd20d505ce26484df02e5098e26f8259899605ca120c61d075508de01d91a0842f00e401b942283f7129424f817283e7198494841c1870609c400193c3070607020eccd8114e9075e32d86551695072e13881c1802e13820cfc11117c6392c7128e4d0446391c9cd8e4f1c92067c71d856f03823cec70741c1a7ee22120cfce4d0c0a38941578e0f110a1afc3b983e3033e13c42cd419f9c4a221435f8773006e067c72641b7a5460afa0d7c1d9223e0f8c77e41a3803647f20cdc03716b905ce282800309fd0586287826282a3186c00b819a829f3ccc9f08ff88203159c0018d1b0201052e1c1837d05ad040608082b8828b13240e5410180061524080810b194e051400d92ba828b160453682ac8203000c4368003194e152490d84c9054243bc1388043291903a60e681a2813f027c00192b301d207b418d810114da263c41d4101800648e40d792b30a9223ac1058db312ae25544ae913d053235f43ac86db0589027e1d1820b013e47949fe895c813f000c1cd81af26fa531c1d180e903da082c2ab8a6d131e05143f6897b1302277c4c689350bca4784061810102da1bc43798995036e1b843c1813b05f210041238993233a09ac04f820f08460dfc1df87c4828b4ff416f892d046e1f7c3ee92c481d3000c1058549074e222c18988a1074629b44c7889b11fe13e49fe409d818203a490f92d281230c442db402b8982271a005c00b00560df49c783d10706312c0228091006e051426081110446312435e91af013a395c71e94b317c6397204ec045001600ac6258383271e0f441be8091006e02740a2ce5f20c641a483b80fd028902760228031098243248d486c10d7a24748d7818f20be52cc21b9074812302447a2400b8b160df41c1802b008a002c72f9063006241dc0c793d50d0a1b043a48f4c801700ac25e8383008a002c71e8fd71fa200c40c7814a8017002c72d905f0062143c7a480070ab62f8c83a400b829e395c00586850d821d247a1400b831e00c41f1809d001630ec7a1414f8c0a12f48b6876f0ee21a14361874903f6389a0a5c60502c105160c783a88123011407e8f491c4e14ec35b8f42805700ac6db907f008a41e45c78f4f1fba02441148be320f900ae7a78045005641e40a2907d0706132c730818f06fa41949ea86870ee241fc5c78d152376088c0eb4145a0f2011425d822f01230df4832838319a2398202ac0291d65011602a80451d82024475b835d1d72026692a838481233a2c74f80451d8208a402a8e111d7e) (ReplayFast.packedGroup 6 0xc161d38e83136a205c53142ff802e364a17dc32b096e2d0217cc39107090b5e989805485ab10cc5a242cd805e00ec6b242a58b5e52dc00181c1115e0e6ca858017054a35946c88da127c20f7c8b042a5874e49b20b1c1e502c50a1604a828484cf07942ee41d78cbe075a12bc3e91e0d07de016849a81af00ec06b41e5819e1ea20d0c42507e1065611e801682e3005c7f4415f8a362f2a076c0ed1e123b841e98efa81db43141f0911481d30fac42540cba6ba38f2057c9a705d90076065801d124202bc1d28a5c803b02bc52e801d00b226dc0f180cb14c2197c07480af14ba007402c89b706164b6451c401d819600740769483143602bc8dc8a5c81db032c530865f129e07a4074c3230196298432f80af14ba0e941cc88cb18b62912065c267015f286c05789b70196299423e91cf01d228e40768a6102be2704465415f82da0c3c92f809525121b9a076c0af136e03a451c80cb14ca204440785570a7d03a6057847d0196473c53289b701d200741d388cb06b22db2074c0cb14ca02bc23e91cf136e007418883a7119603b491140cb81d2286c0658a6102be0a2c2aa8a2c82bf03a450d815f019602bc4db81e508fa3b445b4415f85b20b6c0accc67243a17242e28800822f30d493940e9a986293451c80af136e48bc4a740cb94360e9c4658663015e26dc4a794c3149a48bc51c81710bde05ac2d580b305b6487412b83168167198488c87610df6047c22f81e508fa4b8431b80e102bd02be50d80af1196044406540af815e000453280b3145a03a4911845d017622a452640b3816629840008a6523c602ec24188a908ba2932057c0b314c224841458a2d022202ba074d48301ab0c0495f82a501aa02940d040b38176000453280b3115211f4526845d022d02ce05d83a7119600041ac8159016603a495f948282b30e9c46583590002299452681f708ba4afc51c803d1071045e08b815882bf1d643ab86a10d52057c0d9819484cf0e8c52e40b3874629749fe803d298602ca0acc3a3149a297422e9222822f045c5328a5d062226dc01e846a822f297433083a7119607bc1338a57249211ac3ad87610d1a0e6c52280c3231200044db816f022e05644a742678bda39ba0fbc3a30002299432a83a7119602fc5268a5d08ba01a404a86e31952253a076c01701b624842a492cb016700741d1801d074e232c1ac80170aae29944db83111022203c52e91cf27a64b1416d8a39053e0c0200eca65136e00741d28a61062203b4465401d94c229944db831114ba473c00e8a2d0516488a00ec9b714ca29748e78311244629844db8a6514ba463c465894f239e02f400e8525228639cc3aa875701661b843548267147248bc8c0922910aa07ce08e93b6803b29844db8a6514ba253c8e7831103c600740fb91c0803b298453289b7062207a400e8a5d239e488c14580bd0ab628b434a92591472343452b401d94ca00741d288ca803b2984188801d01db1e7c1cc8a44803b07cc2a284f114ba4dcc3b086fb059a079c03180db1242059c935801d05b2000416d922d29060a7c0bb90e30f2e03b20f9c54509e229749b987610df61d6c34687590d420b340f3806301b62104490926b03e61b740c681b926310b364a684f1129d0b2660d894c858b0b0409b92b08587459c18892ef0cf10ab60bb829f0f2d0a8e06094f500471d548e8802284bb3c8c6b283631e5d087645e8295146d060600182448097012c09bc04304e1012e09b8181043a0b6400b801300220464175812b066e012c27580031e36058c14b865b195a45cc376404b83020044009812b05b2012c12e85690546198c333854c84bb005c0c082eb043a097478d42a3866e005c17582d9009615a433186671bb22a1c1568e731509097614b80130022046409581631d420b8210ec181002e00fc15a89a68303005c01f82450302087402a80cf002e000c0ec825d05162ada12ec0cf05ce1ea210ec017007e0914001850d041606040e6d1e500a9060621883a5002e00fc12280030a1a082c14b84eb1e36196c3cd81628283238c4b18ab90cd62aea098c10f177606040ee40d383da0a5414d40bd956e3c6c05e9428813f0e9c05e87f6809301244b08ab305420b6400b80030096313c55d80cf11c20bac45f8a828093005c06782eb0556012453f82c912b90126067801705d60a8406982ab047a083c106804b22ba000c2b486630c5e0b6404f82a30262096c73983370a8644f425882a50f8605041a08865025601220a0c0952889027e00b82a10096000c2b48663013e258a069c2a10096005c00180cf0ad2198c317873905d60b6406a80d3039a0974183813112ba25544b181411ce61b54557833682630a8c10e813114fd08766c2821d14f10a8e6e98ab48543033c78d80cf246e005c17581631b0a0a5e15188d082c7500c4af40cf874a02f40008337002e036c13980cf02c6269c2d6805d0741058e00b8163017a083c101c0190c35058e16280cf817a0004161801704160e9c0308b0723ca033c09e81630d3a1b649ab8ab70d762aca067c9611aa225742dd8900817b005c10180bd134e162c166820b27760b0c10680cf05422aec1d28ab30c8e39cc3ac83370db61f9c9b88aa8817b080c166801704164eec161820d019e0e941d38055085e1f9c19b80bd0dde176c55d4203a412005c166820b2776))))) (q (q (q (ReplayFast.packedGroup 6 0x37645438db326720d9457d4205822201b407884cd04b2454a101c437074e036c3a982051cf507ce87f905f0cf644120f1c0d72351070e2878eda837f13042d441b78a6e472c93f41af842e3a3a0d6d1bf2351069626f8202826309c409841a387d2046e208811a833330c48cc417982f2019c032889482f32304031894682eb44e49c0411d9272249a07fc37f072d038e083817901fe038c525811d14b6117461693d2823b05e40ba89b5033228dc0d18c2d01fe0474464894d03ce038c52591e10de61e0c307801c834703fc0718a4b08ae163452a417982ea26d407f811d061a28dc0bc82ad053e28ac2078e2d048e46e408e88c9018203fc4a680e31496296c4fe875523a209d20ccc175237226d20bcc94d146204f4a2c80ff061a28dc32a8175136a038c08e88c9265253f434e840f0db20c0495f824f15ee4dc42fc81d3233a18e42118a4e82eb03fc4a680e31496205c00e40ff94c6253408e80e3149600044da8c2d003a196c08f8179129a047446480e31496298c00089b5185a00740598a5b081e03fc0ba85df08b229520bcc2c919f1038e0bc94c314c6038c52d8c2d1ce505e6083813f1369038ea61811d01c6298c32a8179136a116c18b865502f226d44a68821003905e61cc8a43023a23241648c2d02f216520c3c7470b1d03fe0c38017023a23242aa8e6881c703fc07189b481ff03fc0bcc017027f02ec45440e3a986038a07fc11d02220b246cd40e394c60c4432a83d1023a23240f0880d01c629540b785e3027e1fec22781990d4e1d1493e8ad70732290c061831301fe069209fc11d119202541cc8a43027e293c2128111169104fe203813e81c7047446481a10732293c52180e3027f4c141a38fff01c204446ef40e38732290c0d08a4f023a2324071894c823b068c0bc89b5027e3a0c0f480db14c60e9452d8461228639cc3ab94590d52047452a8183146e43cc42a834d0abe12f40f9411da2861d5c3c186a90eaa1d1423083110caa07a463a85e324b24d6493e811d22e228ea0d1c13f2986292a09fd4511d0619840d182d928b205e44da922f223228dc3ac875521c61cfc3a2813f149d068e7418661034650f40b393fd0eb2005c00e83070f1a06fc8728a4f28e20c142aa8fb0834711f49ef413f9d0604fc330922f038648fc51b8a55030651620bcd0e5143105a618a916682970dbca1b4145a2762b0c1448902825f10440d193a0821709a409840f387a22e0450140a18262000c05080f3026e0bb4218812f21f103ce0a2813104d2093c00181b72a0902860988271017604c40a5814504e209a41c180a1080a042c127839b2a1603cc0b440a1821604c4134824f04e20e0c0018775028a14c40a5822d06fe04dc1cd950b014237fc87c82ec81430b641d38557014210840b490c1116a243c4ed81ef0b6505a64ec82c681430f2c8618a03014227647ce414b8b5e186a098c2a5115e000c00b83a724da366203cc55b00ed01067cf843702d20e0c0bb816906fa05a489591311d0e014c088910d00f24c8c1fb80ef008101e61118178808344340b48041226204c488f84351d0e014c0f18111044635540a58d1900f206bc0c789ea826344ac029816903c6010465b83e9094206b409841e381ea33b20d6ce872262014c088822301de4c8c0bcccd100f105a650a90dd00a605a49918079147a44c20b4c18b1d0e4374029912b01b610dc899811101de03d4036902d0dfa1b04342835d21fa05e40b48391094a343c537417982f23a1a0c5c05316ad05e643b910c82ef1304a43411b86a60d5425381a2820f257c0838ab1156e01dc434410780ee2adc2e7830280ef046c55882bd00ee082c00b407782362ac403b8059066e078c5408ab7020e17bc4af8177153e047c17041778b5a185a083c11b156201dc02c8fb515022adc1c9895e80ef05dc46f810700ee257c0f48a81027a2adc55c865505b2046c558806324560904306921305322a9c1918593227a06b454f417782362ac408381f500ee257c55b8a81019e0e4c191817723e232c428941079502257c55b9135072501de4af8179066e2a0416e82a1153e047c02286ed0316208c38f804b1702042434f8ab9004a1aa4083807723fe2ab47da85d68543046c55882dd066e0a84553842500a90a8608d8ab103c62adc1d282418cb60b7446f85bf22e905e60bc811b1dcd05e608d8ab111be2a044af81f5156e05e454f8135262a0c8c1c9417992be0b740f48001157219542c980632425046e55b936d08fa046c1508a9f02f20cdc22a8aad0636033c12089831f6a510218dc11b02f20cdc22a8aad0a1a0794a0e8509064505e60008ab908a62ab40bc831b26f6143218dc0011572005c06788df04162a0445f895e84834c1412042a188be117418d8336823711f4235924727a6005c3ac83230d421e3408d82a11502438c14f8aa7041614340f284ad02320ada150c95f1b0a2ada08dc01705420bac286895f1502268403089a70b16046c55b43239f6a2a24000830d15710c6e0008ab8862f0c5c18d832314aa231418883990f3e28fa191c1a11186293c775879f10350c6e4d781a113610c5e52c81a114a10c563a3927c8387176431181c2862715b425e886b237614f43b580890e5a16f4197417f853e161412a8211008605fc67187ca861f525c11a82291af10c1e16d82ed00a9) (ReplayFast.packedGroup 6 0x44fc1e886c106d60ffc5818e52819f27fc6d984d9277502f608e82e31f79009610480250d7e125c3d240b189a602be64b83632add029e0d487f3066d01b6262811480b713140bb4009a4921d5c35487590d42018c02d806d02ba0374004409f940e3b52049c24f02f608342da406d8dc606d45f9405d800a0f22012c607037d008e3128802800b270402e8173004600941d28005002e4c840c4405d8c36008a012c9c101620e94583805d074e041c1d28ecd004a033c3fb405d8c8e1d548e880a701620cdc1d38107074a2c1c011800501b601b402a8025134e017406785ad0a9d01b61d3810700da091c8f2820b03b20a2c13c839d03a901b6011816b24ce02c41d28b07074e041c19b809f23ca3b340ec921d1a6a14e43b086fb01264fb40364093813e0e9c083802302d6499c04940a7874a008c990861a813f02c41d28b07004605ac93383a7020e197c01281630fee50f43ac87610f1a1bec145865f14ea0c8431d8a69243a299a036cae71515008e4e083a7020e01b401180b1002e0e94543839d152614dc50b84f50b22324c49a406d8046005c0368a1d1422258a036c023002e02c4048833680470e94011809f00da02c419b91430ec21bec1d38163071602f2011c023014e258c4348aba814f02c419b80910045022e37d91668047008c1d2839d0162029c583808b000a44e4543812509d60cca053c20b074a029c2a89192814f02c419b83a7020e082c1d291670dea1be43c6875d228629fc31d8ab281170e0c1d2808b06fa03bc05340ad80ce3702053c3830396098c04583a5000a5524056409b886652142b584551371022e08782d901360e0c1be83a5000a0e9c06d80a70a0e1d4c5828e090115029e0028383021e0bac0579399014d043e0878005048a001408783a7099620b2087c0051382329a04dc39d000a043c04d91391821026e087809b073a0e94002842f08620fa430182d9048a0b6a087c0050e86132c04d82d9074e20b204dc005074e026c111850701e9026e1c1837d000a04f404d8173134e36d48318e5f0052043c9e18054821f397c06d813a813704f404d810f07060df41d2800501b6269c16b8db520c6397c0778142821f048c087813d870601a41d380e3073a0e9409e81e924a64d9429b86f91d1a290209ed5011295043e00280f5021e04f45e3410f82460e9c087850720f5050e014813a821f048c00e84eb000a043a09ec123074e141c04dc3a52a924e641c180051e0a3e4473f91231bfa449c0c7822f0135048e1c183a50446048c9cc95491cfe448c04d818f1e09026e1d2954902e6449c1c18e7f01b6026c7c8412384460e0c1be839d000a036c4d38db520c6397c014805502764f0c83d8361024504ee03f907720fe01140c780970d0a1b044428f4c824744e482c410fa0f636d411a8fda821341d47eb855b20ed03d6187936881e313c427a801c81df297c2184099848a0072045c55b01c501f626091a880ef04dc084406d874e033c53b406b83d204f403e400b8dae0262002d4ad074e001403b80cf073a207400584f12851002e1d38005019e0e943fb80770cba07940f584850eb21c4c030836706721d543919209001603c421b80db0c2201ac0ec8a752526144472e8fad07ca21d2035d26325a5008e1d38106800b0e9c08383a7086e03c41d2920901160e74002811100d601b407a91e51d9a082c89c865d03b214e40778961152e50f4064802281df4bcc9f68deb0fde2c1a045cd5f1fb100969b290ad1b99002e08880ef01ea01841d383a50016009408787bd011604eca5680cf00ee1fdc0f286bb01270a2c0ec4025822203c407a80250fa6069a012c0050c360444049802506fa01b40358d55074a03c41014093812603c413881950015024e012837d01e250ac52f80050581002e1d28093086203c4012800b0222024c0cf8123086e00142fa837d0446036c1e8833d14be0d0c357861513d9048e088802506fa0e9411180f101de03d4091400b804a0df41d28111044603c407780f50016048e08787bd01163b3c1f48122801710dc012839d074a0014088806b00da088c07880db0126002c8a98429093a180c110827307423cec73b400b8bea0df41e8833d14be002c1a189ed13a6312436086990d0a06340a186e503e640420c6ce491c9e3c4c7254093804a0df4088822301e23b3a012c005022201ac03680f101de03d421b839d070a0094049840b0be210fc22387eb099e1392012c39d070a024c2058025021e2662086ce411cd6156c7364005a41206342d285ab02d60444078827101ea000403680ef0b5a3464002800104090016000811100d601b407880ef01ea04343de8337000a022c16991e50fe5001628080050426266c62342058b5a346415b418d874a06342188204842f34642474205822203c4138839d074a0634102806b086e0e9c68983572702033c53b809f0a9e11749a8418d822201b4078827119b209040c68071042d090666c80f104e20fe410bc3a5030a10dc1d380cf00ee460c05e8a77013e11842788e811e11063666c80f104e2081410b83a5022203c421b8061074e09044ff8dd9150e36cc38a865b1ada4e0474980cf230604ec0c68818848310dc9a7421799b20444078827100d60d141d2839d18f2461c20f813b042e3f8403083a7017a027c0f291e52671085e5838061074e)) (q (ReplayFast.packedGroup 6 0x1e44138875d228602ec0ca4329851e0c8e19789a9065a048c13e832914520c8ca63801d03b624fc916806327a2506450f830d28362882191c32d02460ca4514801d03b64dd43ac878d0d4207bc27585e7143e24fc91694190be624ec932830d0646162c3228a211bc23ec2197c32d02460ca4514922d1ce50cb613e832b834a1f62194c3a304f9048e517828902450c8e43881de862b0c540714317857201dc1604315852a076211ac0c5046a009a133cf11008908de29b89e4835f09fc3e640d7846e035c0d7400585d60124002826700c60c52155c28f062d001600282aa805300140144249800a09220a2c0050289020e0028082816700140594297800a0a5a10ec0050439050600281408433001410c4281800a0a0202bc00500ad0bc600282f0864300147654179800a05e218ec005190d0c6e002899c862f001448d4315800a42aa189c0051d8d0c3e0028738860f001491a4305800a2eba125c00504950c0e00288aa84f7001413d42f3800a3b1216bc0050fd10b4e0028bb0859300148c840c7800a031a163c005113d0af600288b48577001460742b7800a2482156c0050a190a860028334853f001478d428b800a534213ec005081d09ae00282ba84b3001447f4241800a519a117c00528b9084e00291368413001418e4205800a0eaa0fcc00503f1080e002889483ef001444e41f3800a239a0f5c0050f75079e00287b883cb001445b41df800a230a0edc0051171076600288a283ab001446b41c7800a238a0e0c005111506fe0028902836b001446941ad800a22f20d3c0051121067e00288ee832b0014453418f800a233a0c6c00511c9062600288f682f700144784177800a23a20bac00512150576002889282b700144504157800a23020a5c005118d050e0028888827b0014476413b800a223209cc00511e904a6002889a824f001444b4125800a223a091c005119904860028924823b001445840fd800a221a075c005124503a600288f281b7001448f40a7800a226204dc1ad215d01d651f89ad0eee291a037c09b14b215ac52940539e6608ac6d04035924e46e40ed400b800a01d411e800502e6014c9918ee90492036c053803500ea03a410581a9125a002c03740e9800a014c9918ee9001206a4273814a80df01bc6b640db81d22f8c06d40e9806a0014124839902e9036e01a818b001200148ca801903f60e141cc837b038e0ca41e88e38814f015401ac0a7006a062c15a81de814f00d40c58173000a01d413e8129030900d60c5939b070a121c0b985690316001403a8035013a08f400285c72646082c053409d831609c201ac18b01b60e6401a826b10f6111201ac36902e64e6c00280750446207c04e850d20463fd479790291f4e392c01a8498813b041c002806109e235442ae88e114ea2a5c0f3809c81b70014125848727362f3477481df01d20e12053d1e5014d03166e380c5004e12d406d8db9024234ec6c7855b1ad21bf435e91af23760df46de40db9ad2031408e83390242031401380fd0d821c1c1ff83330a32370c0908d3b0eca03ac1f080da824304841c18db8824335a406280271b1e08a46e384990d7a46bc1bf94b31b79036e6e489bd1dea36fa062cd69018a155c0018dc71b1e005c13883831b7200ec1bf8fa31b7903166b485070446036c6dc803b018a372424c86c10e0e0dd46e1411d804e35a41148d8e81fb12ec5e091eb1a75036e1c1837d1a76371c06d8dc2812f025c8e281a5298d025e2d587db012e03f208ad13917dd03f690d8c4e812f000c627800307364b9c2d183a3070644e49dc40299b9a413c2e78dc0802b2f6464e8de0801b3d6400683831c5100361318027027235a41be8f5f1eaa3d6c25a850f002a305466684a11ec218141b08f5322fe3d5c5a683d50ada1c74006877309da165a00acf5f06fa3d5403f8f5b027235a40148095137a42d400a81151eae19fc34980fd07ae025c0318120802b3d7c7aa8e2900fe0fa409192f5023a10cc01393ab002a0f340e0912e824738a47aa807f0e421a1c1798f20823b0dc41c381a315490456287807f065a00a48b28b4d06e24bd47ab838708660fa40d185871ea63cd402681ff2601036e68a8dbc804f428c01389bd022a42247ae80db1b8a04741138fe481b7009c4de80db16ca4102013c027012a09c414241159fca0df484980270272371485387fd1eb9009e0138e6481b7429c08a89bd0246422401c90a307c2036c3bd4123a14e0e0c851813905b239941be90931eba369468a4115822a048a08ec3391eba428c1ff8b09212e047428c412382ae009e1c180272111047677a8332822b0b64087c00504f903760028bcc81b71c243618f5d02b63f92067c0052a65009e85384bf21460ce406d90a91612033c8d8802681b7428c06d89bd172a3d7206dcfe5000a3d7485384bf0672036c1998127269d036e19c80db0d821c1c5f390971dea427206dc1f7093228546e240cf86fe428c8498c2b214d009e5f38f5c8013558c1d3807500063ba4124805326460e8c01393811ada04a42b48c4f0c9a09c4004406f9c6e063c9a8400980064e048da803d074e1ce49be94c723ca0cdc76687e9019e38dc105818f00124b1a013c3a700ea3ba412483a3085e014c0378027264609c4111800301ba479406d40dd8862327416040dba53a01148da8b7f0862) (q (ReplayFast.packedGroup 6 0x240b9902d142a2212004cf311d6200e48148a15040d00167fb8eb1231a40b40b99029003e12e2001c003000a09c2001c03d0746000c0888008807b000c176800502620b44167867707460014001839b227201a46c989d51ff900266b78017006602b40b84005800604441d1803d00de00241c1800502e6016c7bb406f801200f41c180050746016c861400985d200f42b38565070600140b980030eea07ec03880750216501c00482bf1f6e0bf423b8bfd09b5002603a803d000a05cc0fd810b280e0bbc001801500e20f4404b8043045a51fc15791ad074610bc2038cc30d6a00240374075807a01d40024071800a00f4038807587460282038c003002a0f441c18e3880b7000c0508014807b0e6c1c18e7d007a0e0c1cd913900060bfa01ec383074610c4002800301a20bb41e8842f012e0dfc1cd80bb017200f40a4805b104a01c426b91091aaa0d444a0407193f224cc140828f0b9d016e8b5806503060a0489c80b0807b0dfc001800507060b642ab801d007a0314013941504fa567c1b192208093071c18681b4807b0e6c04b809500060b4c4d592ed00e200f403a80c3010e01fa01ec00314da0052004c0650501001602480090706137c00c800507a2155c01e8d911ff23c8c7fb802d004a3f7a01ec0490012016c00283d1007a4f846b2403d807a025c04a800305b602f4163856500ca018c00e81231292196c18891670306481494686f1128648b4370828680b701241c1800507a23eba024c00909be000c00a801702e6012410f824f0eea43da024c003002a0024080812d000600542a48d03042a454400b4009873600241c1913926fa531c0018049002a0c642a48017019a02e416d8af921dd01261c181fc80130e0c00294e70006329c9be94c7002a2a5418c914d260a017c8ce9555260e19b41e08153014a01da002c383000a0e8c1cd84312272512a002c003002a00141748100800b0e8c1cd83830229000e001818b0011000e0048383000a000c0fe40058736060400483a306fe000c04b809526fa0b6400280b9017602a489c8a9501621124217893313f20a040a6944505122aac21191d3075a2b7406d87ff1395002606f80090006064c0fe4009809200240c08049aac608f41d1824900b601242a482510746000c9be837d028e27542178431067e05320a3c003028e244a02dc05b0446155c18484b506fa0c7c1b083131a6d0c7e7218f2527f21af48d791bb06fa3fea184c05b1e2e367a11ec05b01be064c11e8d9f2ac63c5a11ec30900b608f40c980df0446155cab1831306c23fec4398f24862736544398d648613064c06f805b1a6e0d84ab18e42847b0df411e819301be000c8ec40db9166036a11ec0df0301064e06f823d0301051e02d80030446155c7b98c1110e613ba06fc27107460024002800905b209c41d1802880ff025404b80df248225aa038c37f24e9016e0a380710706016a039c60b063d016e0018557044601cc189832310e644b403f80710326016c9cc83091e1d064e0018557044601cc189832310e644b44e38193004d0c8e138800306460e8c002900c86470df403843138006392c11ec3a3062501ce13883a300060cb2038c23d00060c8c0388f9b00e6088c1d1832f09520ca2197c39b000608f489c8b0a847b08f4039432d800a3cba039c32300063db486c822300e6000c86c929d0aae46ec195c37f217501c619180030446155c1bf807121b242ec3378f6c80e30c8c05d80b90006088c11e8f9b225a0ffc1f083df07a63c3c8998071223508f6001929d06460dfc2ab823d237614b4882860b004d08f600182230ee21b0c24c9563047a1eaa191c27106460e8c002832b0aae000c1119029201a143c61c8f2e86570e8c00180051c950c8e138832286530ffc1e8843121990c8e11e80030746001492a8d92862709c4002430fa4aa2c2a0a3c0090301020e0a38082860f143c11489f727650aee302830e806736d46b38313057636dc1918d3900660c1c6d3837d191e4f946d54323860e0e0c6d34313860e369c18983831a710c4e1898dab1a2a36c2189c30706fa369a187c3e3026d0c1e6b393e1060e36c419c83df07a636dc02a8dad02e63bd406643078672359c6d38045172a36c215dc17308e906e6278865703721dfc3c98e3e83731a4435286dd03724ca2143c5e524e109f6535800c84bf130c918417f85d605fa11ac22d28e501060208e0a84370c4412f41f9841e12c20e9c1a91c3d06762838312829308d42e6408583a60212082c063107900fe01f8104826f1304922819d24f1048e0ad806512a1024e09b8092811f0c1c00b407783f252ac0ee400d801a3d4202bd2c300ed005602b827d050e00543ec830f0246023c33b8bd90291023e176801480af141c1918015002e09a413883a30ace15941cd821b00ae023c15d4323931e005a187c92f002d052658583330c1602c200ac0150512052400b817303f647dc942957d28110a1e1438014834b181c0624149802a0a1c0a4827c802b06941918015138506961948139064609f400a82e5034a06240048bd909be098c639801911f10056194827d002a0e8c0bd4015865209f400a832b031100561948323065a04e432c847d09ee0b6433b813b061e019c93280c522f21914186813d03e600547d8432d865204e432c832309ee0b6400b818d195a) (ReplayFast.packedGroup 6 0x2c182812901be022c09d85390f4203bc9f6408b8116056c0058129010603f4a618d0d040610c40d3845f0616426a045c0a3011a04a41cc815d010603f406f87a1046e022c3bf40a381be0234094839902ba14dc32887a10146049c05c85b90bca02dc05587270e822d6a051c7a1011a04a404180fd0342080c08580a30187082c09240b99a1a069a046c08303e203f46868b9b034d016607780590215020e4c781c080b3082c12c4051851a14e436591f480270ebc39d87450819002e00594c3085a004c24486650c3217ac96f816b0bbe4b641cc80d904d211141c280b9280e02a413f814d2272057c211400b8c360e6406c800b227205cc54a4013a986199430d861925b216ac2f580d902062a3400981ab038a05448f281cd00a2030a009d2d90cca18642f580d9151a0e64a6180590912020c5aa8385002602340a840838c3616ac33286190bd6040c06c85a50bbe039ca618059018e09ec04185e903f2043c08991e50185004e5aa83850026023410b410381ce530c3328b9706f212aa073c0170261030e083895b1542075408181b8814313dc07840779dfe2432015c02b19c901c61058271021d01464f780508043000403b80a1024201c4010833107322caa010c0710242018c17182dd003a2bfc1058aed0a720082050c00102a601dc0c080c30b9e0282061c1e905ce42b41924077830207d4000807702b6269432f81ed07322644ac980c3046e0cc44a8877d05be1a3ca76897f01ce02541088132830300040b88181045a09c20c0c001298205c20a2c425260903c607880e28007000c0a240e38006038a03cc00300f1041e001810682c7000c0b1417980060a5a0bac00304390506001814082e3000c10c41538006075a0a8c0030641053e001831a828f000c6bf413780060aaa098c003033904b6001912e811f000c047412380060c0a08ec00316d1046e00183b6822b000c15b410f80060ab2085c00305410426001829e8207000c1454101800609aa07bc003048103be001822e81d7000c4ee40e98006084a06fc00303ed036e00181be81a3000c4b940cd80062b2a065c00302e902b60018ad8814b000c57440a1800603aa04dc00301d102660018ac2812f000c57140878006273203fc003157d01de00189a280eb000c575407180062d2a037c00315bd017680e805d1e5d016e124807100ea016c02ec00520560e0c725802b20460aec757405b800601c403a8475048a038c1c1805b000a00ac02e85d30196099c15d810880bb01c403a805b070600ac02e8e3d1c923c4c707405d80e212ec23a807507062714015913f0d7a46bc35c916500b601dc7eb89fb00de0df40d1900b0732017203bc6050f3a125c2404075a5e601d202dc07108ea0e0c727902706fa016c002407588ea0262038cf2b1e5e3c7c79985d3096e0e0c7128f2d00e23ca41f480050c0a0df479380751d12524401883e3109e166c78e87810b0e459416a407584ae0374a7240719e5e3cb41c18e251e3e3ccc2e984b707aa01c408783f701ba05e46b240719e663a24430878510bd01be8138d9b1d5a03dc80940699b4218146cd405b9a2a4042027c0030409011e25f91b30ef500fe01f800305220a3c08e403f80060c5201ec003045e084c170826a8073000c2834009807a002401c802a8013000c0048001009e0ad45138046801300f4004803e809f00f4004804e807b0ad401e80cf115e4014815804d06ba3fe2026c003056a0fdc1258a270c3608d4023c67704e2050201ec2b5198e00140158da1008608b4016947f23521af48d7803d07024044513916c807b20240a7402b8056001401e8047009a362400182610006013414192031afe2022026d3c310a60df48088d15204d011e15a939902e611d40238d9104de364c77a8d9707a6366a023c00302e611d412280e3008e0ffc1b18d931dea40541e99022808f00140b980471fda34540e7404782e63fd41b092551fd500f67278173199a453a015c005138a007c9e180470012046460a837d094200ac30293e51c8a04dc1ea900701de483c8ad947e805712f44e291a90d7a46bc35c91651b360664811900b1c9200ac40588730a1e2d141b8876903c205bc0cb86a70e46154a01cc383003f001400f8d91005a3fcc302803927ca3fb201cc369000a007c7f986051b2200b400484bd0b16026c7d0837f1c82491493c81370d721af424a849710121c2c8d790db0f6a195c8af840b0882135c216811b0912101c20a8feb06c20774026834f017e06da00fd3e10006162c1ef880923ba35fc8b0400987a20fdc1f6800927c2001425e8d911fe63fbc01686050ada167c3c386c300f900261f683f707a2001425e811104460ffc7f988831fdd001600f902d0012367c002817302220ad4087401f8012367c08882231e62007c8148be31fee0ffc1ef9024803f00246cf8005203e033c8018f3b06ba3fda004c0091fee0e0c726800500123fdc9cc902d00c23cc480f93c3205203d41b0900306fa095c812900f202e007c7e582af021e09c40a8401f87aa2f0408186350d7100260018061000a0ce41b19337203e40a40b98d7f205a405c1ec8f3100060022002c00304663fdc002902902e6386c79880098462141a002c23319ea00145f18008800b04441118eb120523cc401b93ff04660012004c0050e121b0c7588ff71e62)))) (q (q (ReplayFast.packedGroup 6 0xc4409c80030cbe116c0b487771f0a4c9c018823729f101c609f818e80df04e40c7813f032a0c44037813905ce007c026839300aa0bac0c6406f884a208407b406b8006013c029c053114a05ea029cae5009f013c02940698f1e047c16186f503661a84aa6406386221e7c038405b827a06840cf4003800601d4005804f012d000e0018087011a01ac001808701a2026c0f681070c8a02941738593237201942f2830d1e06115c2c6806e80070344001807f05ba303437a86a1013617fc052400380b6000c04b831101a2018c32288170149018e068809b00c6029417390b100d2015202dc01f05d60132029c05b00a501c61cc896880d7000c04b4069884a02b2032c96703e602644528ac480a7000c576404f80a625d453a8001139e019416c81bb02b22b14917804e80cb014c074816680a7000402980651256014c032895301a203bc921876d06160b644b2815912cd0196173876d0002021c059804e80b7000c091886912ed014e09c8003031200040ca809b0cae007c026818f04e2025402981f302fe06342dd82df29861914278808280a70c2c0b6925d009f530c32240038006063c001813900b20b9c739898f0329000e00180a5009e007c026876d166606ec1868ac514ea008e12a8585042204aa001c0030046034417381048047000c027802310d2191409f895280070a5407782e7003e01348bb94190f821d6418680ad0d421b6c3c6800300d64ddc03f404f809e273c043829510d224aa011c1ef0ca6164c7dc845d02ce2ccc01194f30eaa174430085590111013e04881ef003e013408780e908c209b4001827102fe04046c280ee803f088c026804f00a613d400f817b002a01640f482e30732140c0bb4053809e013427a8065002a00e40be404f803e025c00580750caa013404d8065002a034417183990b2a033200fc04d002a007c12680a4803f0054002804d009e1914029801f00b2117c8c784830eb21d6c362868d00ca13d404586810a6a49e411c405385c6540200fc92b009a0054088895300b201946cc80bb003e06a2027c04f0eda014c02682e300b6019e09f892a80b70134171895280a70054026809100a60b8ca61897680a70054027804d03e2198403284f50475013e00a818f027e065404894c30311013602789a9009a28a40058a2f1412076c07191b907322884511830d0f3d013e0ed81e101c60134514800b145e194400a91670732316c511404d802a0074434893e808b01540048044805709d413c8277018214e406540098056002404780aa80570374015801f048a013c105809302e60132027c0dd0056007c12284df0012013c110898f00a61b54054807080a7012c4118c7f0859013e027898f0e3d013e00f82110012046409a831d0079013609690f6805709c4116801f04d200ac13f820d05e218f2015c271045a0c7400f82eb0012046401e401f8012005400f8a6d0072004408a810b022200ac23a814b035a506418582c900020762015c00900220b1c00f8115056a09c4116803f0c36053c1798293026d007e0048011022a196c08c800b029e00e4050810b02220b1c00f80671c0e06940b2401f8012045400a80a10232042c17a81110072002c00881df084a028c3f092bf059202da008c28f052a038a004c0dd0022002423a824501e2007a004c01100560ad4002800924763ccc2fa801f04ba0e0c157837d1c4a3c7479381ff0ade143c5fa82fb070e44e4792402b80120044067804d19b9007e06e801120463cbc0048475003e33347fa83ff1b260f4c77a9014803f016c81591ed1fe900469e18011086e014c00f804f0055014e9e1800502e648ec00480691012051c03b401f886e0dfc9e1800502e60214004801f1fba368402981612021007e9e18173000a10dc1bf801f010b3cb47918f331e4e0f7c166935a802305cc5138021002101a600294e900d248ec11582830c0a482a008c43709124f0c00880bd00120a940968ce504e209a48bf939f09ba18f420b8084817b10dc0058173144e4f0c03b8147028a20241628aa280ef05cc9e19203003e3392008c01102e6289c21b800527861c7ca3f807700120abc6b28f2d1e463ccc7e28fba80ef00e400581452802084403b40b590d252fc92182d905b60b9405e8311061602d40ac8942817301940338058816f009c0a480f08157041c0bc81090dde058a051c0a30235004e009878a814f041c12780ea814700fc08a814f102e042a046c13f020d022e03280e4810733cc84c40819aae0d8c779404f85f2013a03dc399159901663d08081014e020c07e805902b6002c09494c3040642643ac87550e7e1b840e0808b011a028c0d3812700f6049417581588117022c06f8143058e4f72051c00b0252020c07e81c121321d8437d87550dc2020405380df011a069c9bb8555024a1ecc09d408d86164a2c123826880b31e84041831d0102029c07e831100b2086c8b3880501de030c0854059810603f41888081014e178c3d0831d0116164c14d80591e05022e04080a7010603f422a845b0252002c0ad40818382037c046815b0ca2022c09d85390866020c07e81e703d6028c094831d01de0c448b3920d0a661be437885250a461ca48e886e107320574064827925a6091c0408c53259e069c2f081c90ae20bda051c08b011a056c04180fd01de0242046c08301fa) (ReplayFast.packedGroup 6 0xcc111802507fe00240794045847e003c01282eb003e09c400480588067088c01694630d7e1dcc00782b5004a00240198043045a0dfc07980450fe2435c85f815527c901160009033211a30a44264033804a003c1388009056a0bac842861b00663a6c0b8400f808a007c111802501ae518c007804f00b603140b986bd235e0ffc1e8837f00a628f41ed80b11be606c46fc40538102070c6ae404f808a003c00f80251aa6031400f837f1ba2066c6e5404580b605cc02b8027008a003c111801f004a035c0298a3d009d016e00082be80af0d8c022404f804a088c1ff9121009e02ba029c01f06fe3c245ae8080808b00040228173057d0116022802500a6434c0128027001e066c1954053804a088c00f80d728c6003c35e8053235e015c2ad807329660dfc85c4057808a003c0128ff303360dfc7f640539fbe0d84840913906fe0e1c1839082808b00944de8001057e05cc77083611db2007c7518e5100f2156c04f8269131e029a007c001057e05cc111801f004a01140078053147a09c4700810680a7007c6ad83ff07a22e74216832708223562007c04500020afc0b9822305d609c40078a3d06c602ac811404f87a210b420880ec808b009400082bf02e60bac1388107021a011414281ce808b02ac7514025804a24bc002803585d602aa012c383004a0ad400f82eb04e200d4055801a806b01e4019c61b008900961c1823305d60b6400082bf04e2162c083865f02c6042497281788037098c02e400180020e0c00d800104c6007c012801b055e072a012c4750039006e00083830002098c00f824504e20abc16580ab0309000600d82230072000400d803304460b2c01293c514da016a012c01f003609940a4803301ea0ac46128607055e322c0f186bf0ee6097c1118025044e08a46fa40338446007c23a804f0066329c26f92c324b6007c18b805f2895006e00e801b047e00d200dc0350002083c1058057056615f426484b100a64f6ca6691e50035015e01a82c100ae013c000820b0399015e000820d00ad013e004804e806b00d400e405b802e009201ac001003e0914158820f099e00d4029c2a709621f1c12d90010bed00d6000801f048a0ac4157820b278a014c055917b0069016605594e680a7007c12282af0562000410584cf041a083c961826909c606bc15490df2431012601c8021803e539a000c00100420054012c01f007247546c9402180020bac15782b10532008401284eb00265292012c01f1ca2475a010c00105d6088c00f82af01ae0ac414c802109d6004c01a4021803e39446c98de316160ccc009855b0049004e07780e90202196ca9f40018026007c000898f194e002401e40018026014c159898f021e000451380208003004c029898f021e002400f800127d2512a000c01300a6263c08781070566002400080032afa3f8402a804905463b32029c01f048a013e0b982c08027007c0098015009e0b040048bd9289500f602782c08027007c07c82c10232007c12284df0026088438f83d1063a088c01e803480270b0400480032afa084402b8107021e004c00586a2802700a416b80131d99013e00f801d08ea375c92d4033803e00ca026c0a1022900ce11382250065010600f8d6128be0102007c271030a003c03c81d2808b289c0a0401f81ba007a01ac3ff000a3fe43f88e548063041c0b1810902f213c441b40238dae09c200fc01f142a027400e820b0156062c0c2401f831602740878184803b008c00e8031003e00e4050803503ca03541648026806b00740118031014200e41698026803f007c00e82e703d2038c00a90ad26c900c600e801f114a038a011c00100460b64005801f01c60074176803113661db40ec403185b2038c01a82d90016038c0a587d129861bd437c8a490d421aac08f8bfb036600c43148a350c360ad44de40318016285ca5081168047007c0718023003a00c40ec94f50ec21bec3e84031804600c400f80e3006b039c3b694c302ae20cc91780150aaa05d2018c01f05ce0072011c00b003e26cca618a49023e3d04022401f803e252c02c80e3021624f400e856303a202d200fc0e300b2007c3cf83991289007e49e800b12a20c4401a4013a3c653d2001c003003e013c4b84003803e008c009895300ce007c02c80030016018c4bb4023803e25d2009c01f0006004c2b18058802706ec32280230b26007c001805912a613c4018892b0b1a25bc22b806f12da16e400987b68063197c3c783110b261bd4379878d0f06175431184008047002c4bb801f8006007c035800b03122294576401f809e000c02980030cbe00c414a804d00461e3c188845b02de1ddc37c80d3206a025438b88a508b6178c0b7843b02320c4400f806d2169008e01180030062229453a813f139d01360018031009a00c4001878f052a07a432f88a518b601ea011c00300620a540f4864500d219140018031004601364528a75139e16345704023800600c414a865f00b6273c01194fd1581008e53a8003052a007c026806f15b601c4011806480e3061c3ca406f803e01341758003052a4ddc336806505320c34245858e80b7000c452803183d2063c09c82e70062191440b8593032a16340cf85e308ae3c0c18691b903e500c609c82e7000601bc78086f90de61bdc35587830ef201c40ca80311042016a018c071032a)) (q (ReplayFast.packedGroup 5 0xac4034805b000e156c4c78002803b027402c824519d2015c2a0885b04e2100c30d805b003702ec4ec4015905e125c0234011802224bc0324011925e008c033400d818a0034008801b003a00bc2b6882f0029004e13980128007029c0014001800248ea034c09f0005019e0008cdc80cb000412e406380022de202ec0011769016e000827c80b300043d5405794da000a029c001249d013e139820880970004a27404980023c8a022c0011e55010e0008f6880830004796403f80023c8201ec0011ac900ee0008f1e806f00047994033800235da016c0011ae500ae0008f36804f00047c6402580023e4a010c20b000500760008f56803700047b0401580023d7a008c0011eb50036000800c801f00047c8400780023db40008e97004e3ce45c28f948003000400f8007001236a400e4007801e00f4000c00f000e005c08380050022002400e800104c6430a000c2b50012000400f8d8b184a15bc0a480210c0e0e0c00d89c509e6436a008c025003a001c083800f002e007c00a83830021005613293e109ea539c6c985412991004600781ca800f003c000801f003a09c405d8007002a089c18080110189001e00382710706003c0048048800f09c405d801d001e000400f82bf02e6052400380150602004601f801105220c2c06d4007803a000400f82bf02e6362c07a8269048e003c01582ef14da000c5ec8d4d006e03ec03e86b90da60a7424b85710ae6001c32f81bc8057007c00e8001057e05cc0a4858b04d209c405d92c305b2138c01582bd01d61cac37a878d1076215c487402b801e000415f8269048e09c405d82d9001616ac2d28b07023a1bc48e8825300062f6413a802b017e03fa012c00f00710076007801c803302e400e400f801e007c12284df0002006415c400f844600b400782eb003e0ffc1e88033000a00c44c7802502e63424020804b17010096007801f004a00b411183ff07a2305c58590fb086100ce016822309321b0438383ff07a200ec007802506c600cc0b9804322560dd48914043825a0f4400f80091bba216c898812f28be3222019c01f182e2c2c0d8911b2a2a44b2016c033004a007c0078dd5005a088c10086bf0ee6000481b804502e643740278043045a002484590d501e6360a027c04502e6016a022c00f004a007c0228ee30012305a022c00f004a007c6ea822321aa436494e94150322211c86390cf0a823b92019c00f000a009400f8dd51cda0384016822304021b043428877217a08fc012801f061e003e111801f001e0ad4019804f008a010c116800907fe0f445c08df0809f003c0198025003e00246e74033801e0ad4022822d0086) (q (ReplayFast.packedGroup 3 0x84006824500020184018803a801b0004003802123c9001e0008107009e00ec001c001020e013c16b805101821a3c36486dd12c1000600380010072027400140078002013400080390021000e00c80328003000c0b9800304c60004004800700a64b0c00682af005a0094007802b00862124013400d80be0c5a003c4370007000c0008009000d000e0008009019e24bc02e4001800605cc16082eb0006098c00e80d704e213ac30d8001057e0a64009805718c64f1442d801b001900060248037000a52940208001002900761218003813a000c003c92f00c5000e497809d048a0bac0088059253a012c67491fb003a) (ReplayFast.packedGroup 2 0x6000400f803d00060062000c001002d000e0008005006a000a002c00305d6000400282d90052002c0a080410c1600fa001c003000e0154000800d23c9001e02280038002001c001803b02c60424083865f001205cc275800d02f22fe4a9f400d8002023a001c00123ca000c0104007800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32019 : (runProg 6 (evenMask 217) (s32019,get4 s32019 0) p32019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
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
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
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
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h44 h76 h82 h83 h88 h90 h94 h96 h100 h102 h104 h110 h118 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s32019 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4168,(R Z7536 u88 88),(R u1 Z4 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z5189,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2185 u110 110),(R Z6196 u82 82),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3186,(R Z6878 u110 110),Z3186,Z3186⟩⟩,⟨⟨(R u1 Z213 1),(R Z4724 u124 124),(R Z7688 u94 94),(R u1 Z213 1)⟩,⟨(R u83 Z1168 83),(R Z5349 u22 22),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨(R Z2477 u44 44),(R Z6494 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3375,(R Z7031 u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z423 1),Z4837,(R (R Z7808 u44 44) u110 110),(R u1 Z423 1)⟩,⟨(R Z1494 u94 94),Z5683,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2695 u124 124),Z6670,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3633,(R (R Z7163 u44 44) u110 110),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z659 79),(R Z4998 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1957 102),Z6018,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2953 113),Z6784,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3842,(R (R Z7270 u82 82) u118 118),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4300 u22 22),(R (R Z7560 u44 44) u88 88),(R u65 Z30 65)⟩,⟨(R u83 (R Z969 u81 81) 83),Z5210,(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨Z2240,(R (R Z6226 u82 82) u118 118),Z2240,Z2240⟩,⟨(R u63 Z3235 63),(R Z6899 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z275,(R Z4750 u76 76),(R (R Z7726 u44 44) u94 94),Z275⟩,⟨(R u90 Z1264 90),(R (R Z5401 u22 22) u124 124),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2527 113),(R Z6552 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,(R (R Z7084 u88 88) u94 94),Z3434,Z3434⟩⟩,⟨⟨Z481,(R Z4901 u124 124),(R (R Z7843 u44 44) u110 110),Z481⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5830 u124 124),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2750 u118 118),(R (R Z6695 u110 110) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3670,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3670,Z3670⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5054 u76 76) u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u104 Z2065 104),Z6067,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2991 u26 26),(R Z6805 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3879,(R Z7401 u88 88),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4488,(R Z7640 u94 94),(R u65 Z65 65)⟩,⟨(R u83 Z1006 83),Z5288,(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨Z2339,(R Z6363 u88 88),Z2339,Z2339⟩,⟨(R u127 Z3257 127),(R Z6949 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4777,(R Z7754 u44 44),(R u15 Z308 15)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5441 u124 124),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u49 Z2548 49),(R Z6584 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,Z7115,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z524 15),(R Z4924 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u102 Z1757 102),Z5867,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2826 63),(R Z6726 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3722,(R Z7229 u82 82),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z742 79),(R Z5081 u22 22),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2113,(R Z6116 u88 88),Z2113,Z2113⟩,⟨(R u63 Z3037 63),(R (R Z6834 u44 44) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3981,(R Z7486 u118 118),Z3981,Z3981⟩⟩⟩,⟨⟨⟨Z141,Z4664,Z7664,Z141⟩,⟨(R Z1072 u81 81),(R Z5310 u124 124),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2364,(R Z6435 u110 110),Z2364,Z2364⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6981,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z365,(R (R Z4797 u22 22) u124 124),Z7773,Z365⟩,⟨Z1404,(R Z5501 u124 124),Z1404,Z1404⟩,⟨(R u113 Z2632 113),(R Z6615 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,Z7134,Z3589,Z3589⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4950 u22 22) u76 76) u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u36 Z1828 36),(R Z5986 u94 94),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2883 u40 40),(R Z6746 u118 118),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3764,(R (R Z7247 u82 82) u94 94),Z3764,Z3764⟩⟩,⟨⟨(R u15 Z760 15),Z5165,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2154,(R Z6155 u110 110),Z2154,Z2154⟩,⟨(R u63 Z3125 63),(R Z6854 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨(R Z4072 u76 76),(R (R (R Z7517 u44 44) u88 88) u94 94),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4188,(R (R Z7541 u44 44) u88 88),(R u1 Z9 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5193 u22 22),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2203,(R Z6203 u82 82),Z2203,Z2203⟩,⟨Z3196,Z6882,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z227 65),(R Z4734 u76 76),(R Z7694 u94 94),(R u65 Z227 65)⟩,⟨(R u32 Z1190 32),(R Z5360 u22 22),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u104 Z2498 104),(R Z6512 u94 94),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3392,(R (R Z7039 u82 82) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z440 65),Z4878,(R Z7815 u118 118),(R u65 Z440 65)⟩,⟨Z1499,Z5706,Z1499,Z1499⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6676 u44 44) u110 110),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3641,(R Z7167 u110 110),Z3641,Z3641⟩⟩,⟨⟨Z676,(R Z5030 u76 76),Z676,Z676⟩,⟨Z1989,Z6026,Z1989,Z1989⟩,⟨Z2961,(R Z6791 u118 118),Z2961,Z2961⟩,⟨Z3854,(R (R Z7281 u82 82) u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4356,(R (R Z7564 u88 88) u118 118),(R u1 Z36 1)⟩,⟨Z983,Z5218,Z983,Z983⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6232 u82 82),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3241 63),(R (R Z6906 u82 82) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u102 Z283 102),Z4756,(R Z7731 u94 94),(R u102 Z283 102)⟩,⟨(R u90 Z1271 90),(R (R Z5406 u22 22) u124 124),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2532 113),Z6558,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R Z7089 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4905 u22 22) u76 76),(R Z7847 u44 44),(R Z485 u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5834,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2775 u22 22),(R Z6702 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3686,(R (R Z7209 u82 82) u88 88),Z3686,Z3686⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z5058,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R u104 Z2076 104),(R Z6083 u44 44),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3008,Z6820,Z3008,Z3008⟩,⟨Z3884,Z7424,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4508 u124 124),Z7646,(R Z87 u82 82)⟩,⟨(R Z1044 u22 22),Z5294,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2343 u110 110),(R Z6370 u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3262 127),(R (R Z6955 u88 88) u110 110),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4781,Z7758,(R u15 Z320 15)⟩,⟨(R (R Z1366 u19 19) u31 31),Z5484,(R (R Z1366 u19 19) u31 31),(R (R Z1366 u19 19) u31 31)⟩,⟨(R u113 Z2569 113),Z6590,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3536,(R Z7119 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z531 15),(R Z4932 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u36 Z1771 36),(R Z5871 u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u127 Z2841 127),Z6730,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3739,(R (R Z7234 u82 82) u110 110),Z3739,Z3739⟩⟩,⟨⟨(R u79 Z746 79),(R Z5087 u22 22),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2131,Z6131,Z2131,Z2131⟩,⟨(R u127 Z3062 127),(R Z6838 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z4020,(R Z7498 u88 88),Z4020,Z4020⟩⟩⟩,⟨⟨⟨Z162,Z4680,(R Z7676 u118 118),Z162⟩,⟨(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),(R Z5315 u22 22),(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118)⟩,⟨(R Z2372 u38 38),(R Z6451 u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z6996 u44 44),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R Z378 u40 40),Z4805,Z7784,(R Z378 u40 40)⟩,⟨Z1414,(R Z5506 u124 124),Z1414,Z1414⟩,⟨(R u113 (R u83 Z2636 83) 113),(R Z6622 u118 118),(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,⟨Z3598,(R Z7141 u110 110),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z619 15),(R Z4958 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1871,Z5994,Z1871,Z1871⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z6753 u82 82) u94 94),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3794,(R (R Z7252 u44 44) u82 82),Z3794,Z3794⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5171,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2164,(R Z6163 u118 118),Z2164,Z2164⟩,⟨(R u127 Z3151 127),(R Z6859 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R Z4100 u76 76),(R (R Z7521 u88 88) u94 94),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4247 u124 124),(R Z7545 u88 88),(R u65 Z19 65)⟩,⟨(R u83 Z951 83),(R Z5201 u22 22),(R u83 Z951 83),(R u83 Z951 83)⟩,⟨Z2217,(R (R Z6214 u44 44) u82 82),Z2217,Z2217⟩,⟨Z3201,Z6889,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z238 65),(R Z4739 u76 76),(R Z7702 u94 94),(R u65 Z238 65)⟩,⟨(R u32 Z1200 32),(R Z5392 u22 22),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u49 Z2511 49),(R (R Z6527 u94 94) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,(R Z7047 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z449 65),Z4886,(R Z7834 u44 44),(R u65 Z449 65)⟩,⟨(R u32 Z1516 32),Z5819,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2707 49),(R (R Z6683 u44 44) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3652,Z7171,Z3652,Z3652⟩⟩,⟨⟨Z690,(R Z5035 u76 76),Z690,Z690⟩,⟨(R u104 Z2004 104),(R Z6034 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2976,(R Z6796 u88 88),Z2976,Z2976⟩,⟨Z3863,(R (R (R Z7285 u44 44) u82 82) u118 118),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4440,(R Z7573 u44 44),(R u1 Z40 1)⟩,⟨Z987,Z5244,Z987,Z987⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6312,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3249 127),(R (R Z6915 u82 82) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4765,Z7738,(R u102 Z288 102)⟩,⟨(R u90 Z1318 90),(R Z5412 u22 22),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6564 u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3462,(R (R Z7093 u88 88) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u90 Z502 90),(R Z4913 u76 76),(R (R Z7851 u110 110) u118 118),(R u90 Z502 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5845 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6713,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3701,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z730 15),Z5068,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2089,Z6090,Z2089,Z2089⟩,⟨(R Z3012 u124 124),(R Z6825 u110 110),(R Z3012 u124 124),(R Z3012 u124 124)⟩,⟨Z3946,(R Z7434 u94 94),Z3946,Z3946⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4632,(R Z7650 u118 118),(R u65 Z116 65)⟩,⟨Z1052,Z5302,Z1052,Z1052⟩,⟨Z2349,(R Z6390 u88 88),Z2349,Z2349⟩,⟨(R u63 Z3266 63),(R Z6971 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4786 u22 22),(R Z7762 u44 44),(R u79 Z335 79)⟩,⟨(R u83 Z1376 83),Z5490,(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨Z2594,(R Z6596 u118 118),Z2594,Z2594⟩,⟨Z3547,(R (R Z7124 u94 94) u110 110),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z556 79),(R Z4936 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1811,Z5958,Z1811,Z1811⟩,⟨(R u127 Z2850 127),(R Z6737 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3749,(R (R Z7238 u82 82) u94 94),Z3749,Z3749⟩⟩,⟨⟨(R u79 Z750 79),Z5119,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2136,Z6136,Z2136,Z2136⟩,⟨Z3080,(R Z6844 u110 110),Z3080,Z3080⟩,⟨Z4036,(R Z7504 u88 88),Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4696,(R (R Z7680 u44 44) u118 118),(R Z190 u100 100)⟩,⟨(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),(R Z5323 u22 22),(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6459,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R Z7007 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u104 Z392 104),Z4809,(R Z7790 u44 44),(R u104 Z392 104)⟩,⟨Z1452,Z5628,Z1452,Z1452⟩,⟨(R u36 Z2664 36),Z6627,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3614,(R Z7148 u110 110),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z634 15),(R Z4962 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1894 u38 38),Z6006,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2927 49),(R Z6758 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3817,(R Z7256 u82 82),Z3817,Z3817⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5178,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2171,(R Z6174 u82 82),Z2171,Z2171⟩,⟨(R u127 Z3162 127),(R Z6869 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z4112 u76 76),(R (R Z7526 u44 44) u88 88),(R Z4112 u76 76),(R Z4112 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4284 u22 22),(R Z7556 u88 88),(R u65 Z24 65)⟩,⟨(R u83 (R Z964 u81 81) 83),(R Z5205 u22 22),(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨Z2224,(R (R Z6219 u82 82) u110 110),Z2224,Z2224⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),Z6895,(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4746 u76 76),(R Z7722 u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨Z1235,(R Z5397 u22 22),Z1235,Z1235⟩,⟨(R u49 Z2519 49),Z6539,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3418,(R (R Z7051 u82 82) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z459,Z4897,(R Z7839 u110 110),Z459⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5825,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2739 113),(R Z6688 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3661,(R Z7192 u82 82),Z3661,Z3661⟩⟩,⟨⟨Z695,(R (R Z5049 u76 76) u124 124),Z695,Z695⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6047 u88 88),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2987 u26 26),(R (R Z6801 u44 44) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3873,(R (R Z7289 u82 82) u110 110),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4460,(R Z7633 u94 94),(R u1 Z44 1)⟩,⟨(R Z993 u19 19),(R Z5256 u124 124),(R Z993 u19 19),(R Z993 u19 19)⟩,⟨Z2304,(R Z6336 u110 110),Z2304,Z2304⟩,⟨(R u127 Z3253 127),Z6943,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4769,(R Z7744 u110 110),(R u102 Z292 102)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5416 u22 22),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u49 Z2544 49),Z6571,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,Z7109,Z3488,Z3488⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4919 u76 76) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1712,Z5853,Z1712,Z1712⟩,⟨(R u63 Z2815 63),Z6719,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3708,(R Z7224 u82 82),Z3708,Z3708⟩⟩,⟨⟨(R u15 Z735 15),Z5072,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2108,Z6099,Z2108,Z2108⟩,⟨(R u63 Z3024 63),(R Z6829 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z3973 u76 76),(R Z7456 u44 44),(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4648,(R Z7658 u118 118),(R u65 Z127 65)⟩,⟨Z1063,Z5306,Z1063,Z1063⟩,⟨Z2355,(R Z6399 u88 88),Z2355,Z2355⟩,⟨(R u63 Z3270 63),(R Z6977 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z349,(R Z4793 u22 22),(R Z7766 u118 118),Z349⟩,⟨Z1394,Z5496,Z1394,Z1394⟩,⟨(R u113 Z2621 113),(R Z6610 u44 44),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3572,Z7128,Z3572,Z3572⟩⟩,⟨⟨Z573,(R (R Z4944 u22 22) u76 76),Z573,Z573⟩,⟨(R Z1815 u100 100),(R Z5963 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2860,Z6742,Z2860,Z2860⟩,⟨Z3760,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z754 79),Z5131,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2144,Z6148,Z2144,Z2144⟩,⟨(R Z3095 u44 44),Z6848,(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨(R Z4052 u76 76),(R Z7509 u88 88),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨Z194,Z4708,(R Z7684 u110 110),Z194⟩,⟨(R Z1153 u31 31),(R Z5340 u22 22),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6482,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,(R Z7025 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z406,Z4831,(R Z7794 u118 118),Z406⟩,⟨(R Z1471 u31 31),(R Z5648 u124 124),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2669,(R Z6660 u110 110),Z2669,Z2669⟩,⟨Z3618,(R Z7159 u110 110),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z648 79),(R Z4979 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1906 102),(R Z6012 u44 44),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2943 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3829,(R (R Z7263 u82 82) u118 118),Z3829,Z3829⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5185 u124 124),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2178,(R Z6184 u82 82),Z2178,Z2178⟩,⟨(R u127 Z3166 127),(R (R Z6874 u44 44) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨Z4140,(R Z7530 u88 88),Z4140,Z4140⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4172,(R (R Z7537 u88 88) u118 118),(R u1 Z5 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5190 u124 124),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z2187 u110 110),(R Z6198 u82 82),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3189,(R (R Z6879 u110 110) u118 118),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z221 65),Z4728,(R Z7689 u94 94),(R u65 Z221 65)⟩,⟨(R u83 Z1174 83),(R (R Z5350 u22 22) u124 124),(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨(R Z2478 u40 40),(R Z6495 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3376,(R (R Z7032 u110 110) u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z426 1),Z4846,(R Z7809 u44 44),(R u1 Z426 1)⟩,⟨(R Z1495 u94 94),Z5686,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2696 u100 100),Z6672,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3635,(R Z7164 u44 44),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5000 u76 76) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6019,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2955 113),Z6785,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3847,(R Z7271 u82 82),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4304 u22 22),(R (R Z7561 u88 88) u110 110),(R u65 Z32 65)⟩,⟨Z970,Z5214,Z970,Z970⟩,⟨Z2241,(R (R Z6227 u82 82) u118 118),Z2241,Z2241⟩,⟨(R u63 Z3237 63),Z6900,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u102 Z277 102),Z4751,(R (R Z7727 u94 94) u110 110),(R u102 Z277 102)⟩,⟨(R u90 Z1265 90),(R Z5402 u22 22),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2528 113),(R Z6554 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,(R Z7085 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z482 u26 26),Z4902,(R (R (R Z7844 u44 44) u110 110) u118 118),(R Z482 u26 26)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5831,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2755,(R (R Z6696 u110 110) u118 118),Z2755,Z2755⟩,⟨Z3680,(R (R Z7205 u82 82) u88 88),Z3680,Z3680⟩⟩,⟨⟨(R Z719 u110 110),(R Z5055 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6070,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2997,Z6806,Z2997,Z2997⟩,⟨Z3880,(R (R Z7406 u44 44) u88 88),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4496,(R (R Z7641 u94 94) u118 118),(R u65 Z66 65)⟩,⟨Z1016,Z5289,Z1016,Z1016⟩,⟨Z2340,(R Z6364 u88 88),Z2340,Z2340⟩,⟨(R u127 Z3259 127),(R Z6950 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4778,(R Z7755 u110 110),(R u15 Z309 15)⟩,⟨(R (R Z1362 u19 19) u31 31),Z5451,(R (R Z1362 u19 19) u31 31),(R (R Z1362 u19 19) u31 31)⟩,⟨(R u49 Z2549 49),(R Z6586 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,(R Z7116 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z525 15),(R Z4925 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1762 u100 100),(R Z5868 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2834 127),(R Z6727 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3724,(R Z7230 u82 82),Z3724,Z3724⟩⟩,⟨⟨(R u79 Z743 79),(R Z5084 u22 22),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2121,(R Z6127 u94 94),Z2121,Z2121⟩,⟨(R u127 Z3056 127),(R (R Z6835 u94 94) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z3988 u22 22),(R Z7491 u88 88),(R Z3988 u22 22),(R Z3988 u22 22)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4668 u124 124),(R Z7665 u118 118),(R u36 Z159 36)⟩,⟨(R Z1074 u81 81),Z5311,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2367,(R Z6436 u110 110),Z2367,Z2367⟩,⟨(R u127 Z3292 127),(R (R Z6987 u44 44) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4798 u22 22),(R Z7774 u118 118),(R Z375 u40 40)⟩,⟨(R u32 Z1411 32),Z5503,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 (R u83 Z2633 83) 113),(R Z6616 u110 110),(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,⟨Z3591,(R Z7135 u118 118),Z3591,Z3591⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4951 u22 22) u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u36 Z1834 36),(R Z5987 u94 94),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2884 u40 40),Z6747,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3765,(R Z7248 u82 82),Z3765,Z3765⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5166,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2155,(R Z6156 u110 110),Z2155,Z2155⟩,⟨(R u63 Z3127 63),Z6855,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4076 u76 76),(R (R (R Z7518 u88 88) u94 94) u110 110),(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4191 u22 22),(R (R Z7542 u88 88) u110 110),(R u1 Z12 1)⟩,⟨(R u83 Z948 83),(R Z5195 u22 22),(R u83 Z948 83),(R u83 Z948 83)⟩,⟨Z2204,(R Z6204 u82 82),Z2204,Z2204⟩,⟨Z3197,(R Z6883 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4735 u22 22) u76 76),(R (R Z7695 u94 94) u118 118),(R u65 Z232 65)⟩,⟨(R u32 Z1191 32),(R (R Z5361 u22 22) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2503 u110 110),(R (R Z6516 u44 44) u94 94),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3394,(R Z7041 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u65 Z441 65),Z4880,Z7816,(R u65 Z441 65)⟩,⟨(R u32 Z1503 32),(R Z5707 u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2700,(R Z6679 u44 44),Z2700,Z2700⟩,⟨Z3642,(R (R Z7168 u110 110) u118 118),Z3642,Z3642⟩⟩,⟨⟨Z677,(R Z5031 u76 76),Z677,Z677⟩,⟨Z1990,Z6027,Z1990,Z1990⟩,⟨Z2965,(R Z6793 u88 88),Z2965,Z2965⟩,⟨Z3858,(R Z7282 u82 82),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4360,(R Z7565 u88 88),(R u1 Z37 1)⟩,⟨Z984,Z5219,Z984,Z984⟩,⟨(R (R Z2291 u76 76) u124 124),Z6302,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u63 Z3244 63),(R Z6911 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z284,Z4760,Z7733,Z284⟩,⟨Z1274,(R Z5408 u22 22),Z1274,Z1274⟩,⟨(R u113 Z2534 113),Z6559,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3456,(R (R Z7090 u44 44) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u90 Z491 90),(R Z4906 u76 76),(R (R Z7848 u44 44) u118 118),(R u90 Z491 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5837 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6703 u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3688,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3688,Z3688⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z5061,(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6084 u44 44),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u90 Z3009 90),Z6821,(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3885,(R Z7429 u44 44),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z88,Z4512,(R Z7647 u44 44),Z88⟩,⟨(R Z1046 u22 22),Z5295,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2344 u110 110),(R (R Z6386 u88 88) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3263 127),(R Z6956 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4782 u124 124),(R (R Z7759 u44 44) u110 110),(R u79 Z328 79)⟩,⟨(R u83 Z1369 83),Z5485,(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨(R u113 Z2570 113),Z6591,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3542,(R Z7120 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z550 79),(R Z4933 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1783,(R Z5872 u124 124),Z1783,Z1783⟩,⟨(R u127 Z2846 127),(R Z6731 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3742,(R Z7235 u82 82),Z3742,Z3742⟩⟩,⟨⟨(R u79 Z747 79),Z5098,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2133,Z6132,Z2133,Z2133⟩,⟨(R u127 Z3063 127),Z6840,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4024,(R (R Z7499 u88 88) u118 118),Z4024,Z4024⟩⟩⟩,⟨⟨⟨Z173,Z4684,Z7677,Z173⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z5319 u22 22),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2401,Z6454,Z2401,Z2401⟩,⟨Z3317,Z6998,Z3317,Z3317⟩⟩,⟨⟨(R Z379 u40 40),Z4806,(R (R Z7787 u44 44) u110 110),(R Z379 u40 40)⟩,⟨(R u90 Z1422 90),Z5507,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2647,(R Z6623 u118 118),Z2647,Z2647⟩,⟨Z3601,Z7142,Z3601,Z3601⟩⟩,⟨⟨(R u15 Z620 15),(R Z4959 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1885,Z5995,Z1885,Z1885⟩,⟨Z2912,(R Z6754 u82 82),Z2912,Z2912⟩,⟨Z3810,(R (R Z7253 u82 82) u110 110),Z3810,Z3810⟩⟩,⟨⟨(R u15 Z765 15),Z5173,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2165,(R Z6164 u118 118),Z2165,Z2165⟩,⟨(R u127 Z3152 127),Z6860,(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4104 u76 76),(R Z7522 u88 88),(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4256 u22 22),(R (R Z7553 u88 88) u110 110),(R u65 Z20 65)⟩,⟨(R u83 Z952 83),(R Z5202 u22 22),(R u83 Z952 83),(R u83 Z952 83)⟩,⟨Z2218,(R (R Z6215 u44 44) u82 82),Z2218,Z2218⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6890 u94 94),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4743 u76 76),(R Z7709 u94 94),(R u65 Z239 65)⟩,⟨Z1201,(R Z5393 u22 22),Z1201,Z1201⟩,⟨(R u49 Z2513 49),Z6534,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3412,(R (R Z7048 u44 44) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z450 65),Z4890,(R Z7836 u44 44),(R u65 Z450 65)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5820,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2712 49),(R (R Z6684 u44 44) u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3654,(R Z7172 u118 118),Z3654,Z3654⟩⟩,⟨⟨Z691,(R Z5038 u76 76),Z691,Z691⟩,⟨(R u104 Z2009 104),(R Z6035 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2977,(R Z6797 u88 88),Z2977,Z2977⟩,⟨Z3864,(R (R Z7286 u44 44) u82 82),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4444,(R Z7578 u94 94),(R u1 Z41 1)⟩,⟨Z988,(R Z5245 u124 124),Z988,Z988⟩,⟨Z2295,Z6314,Z2295,Z2295⟩,⟨(R u127 Z3250 127),(R Z6916 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4766 u124 124),(R Z7739 u118 118),(R u102 Z289 102)⟩,⟨(R u90 Z1324 90),(R (R Z5413 u22 22) u124 124),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2541,Z6566,Z2541,Z2541⟩,⟨Z3463,(R Z7094 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z503,(R Z4916 u76 76),(R Z7852 u118 118),Z503⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5846,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,(R Z6714 u82 82),Z2806,Z2806⟩,⟨Z3703,(R (R Z7214 u82 82) u88 88),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z731 15),Z5069,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2104,Z6091,Z2104,Z2104⟩,⟨Z3018,Z6826,Z3018,Z3018⟩,⟨Z3958,Z7444,Z3958,Z3958⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4636,Z7651,(R u83 (R u65 Z117 65) 83)⟩,⟨Z1053,Z5303,Z1053,Z1053⟩,⟨Z2351,(R (R Z6394 u88 88) u118 118),Z2351,Z2351⟩,⟨(R u63 Z3267 63),Z6972,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4787 u22 22),(R Z7763 u110 110),(R u79 Z340 79)⟩,⟨(R u83 Z1381 83),Z5491,(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨(R u49 Z2595 49),Z6598,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3553,(R Z7125 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4937 u22 22) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1812 u100 100),Z5959,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2852 127),Z6738,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3756,(R (R Z7239 u82 82) u94 94),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z751 79),Z5124,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2141,Z6139,Z2141,Z2141⟩,⟨Z3086,Z6845,Z3086,Z3086⟩,⟨Z4040,(R Z7506 u88 88),Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4700,(R Z7681 u44 44),(R (R Z191 u76 76) u100 100)⟩,⟨Z1129,(R Z5324 u22 22),Z1129,Z1129⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6474 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,Z7013,Z3322,Z3322⟩⟩,⟨⟨(R u104 Z394 104),Z4810,(R Z7791 u110 110),(R u104 Z394 104)⟩,⟨Z1453,Z5631,Z1453,Z1453⟩,⟨Z2665,(R Z6654 u44 44),Z2665,Z2665⟩,⟨Z3615,Z7149,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z645 79),(R Z4963 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1896 u38 38),Z6007,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2930 49),(R (R Z6759 u44 44) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3823,(R (R Z7260 u44 44) u82 82),Z3823,Z3823⟩⟩,⟨⟨(R u79 Z786 79),Z5182,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2172,(R Z6176 u82 82),Z2172,Z2172⟩,⟨(R u127 Z3163 127),(R Z6870 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R (R Z4116 u76 76) u124 124),(R (R Z7527 u88 88) u110 110),(R (R Z4116 u76 76) u124 124),(R (R Z4116 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4288 u22 22),(R (R (R Z7557 u44 44) u88 88) u110 110),(R u65 Z25 65)⟩,⟨(R u83 (R Z965 u81 81) 83),(R (R Z5206 u22 22) u124 124),(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨Z2236,(R (R Z6220 u82 82) u110 110),Z2236,Z2236⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z6896 u44 44),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4747 u76 76),(R (R (R Z7723 u44 44) u94 94) u110 110),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1259 u26 26),(R Z5398 u22 22),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2524 49),Z6547,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R Z7052 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z460,Z4898,(R Z7840 u118 118),Z460⟩,⟨(R u32 Z1617 32),Z5827,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2743 113),(R Z6690 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3665,(R (R Z7200 u82 82) u118 118),Z3665,Z3665⟩⟩,⟨⟨Z697,(R Z5050 u76 76),Z697,Z697⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6054,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2988 u26 26),(R (R Z6802 u88 88) u110 110),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3874,(R (R Z7290 u82 82) u118 118),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4464 u124 124),(R Z7634 u94 94),(R u1 Z45 1)⟩,⟨(R Z995 u19 19),Z5257,(R Z995 u19 19),(R Z995 u19 19)⟩,⟨Z2318,Z6338,Z2318,Z2318⟩,⟨(R u127 Z3254 127),(R Z6946 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u102 Z293 102),Z4771,Z7745,(R u102 Z293 102)⟩,⟨(R (R u90 Z1337 90) u94 94),(R (R Z5417 u22 22) u124 124),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u49 Z2545 49),Z6578,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,Z7110,Z3489,Z3489⟩⟩,⟨⟨Z512,(R Z4920 u76 76),Z512,Z512⟩,⟨(R Z1737 u38 38),Z5863,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2820 63),(R Z6720 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3716,(R (R Z7225 u82 82) u118 118),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z737 15),(R Z5073 u22 22),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2109,(R Z6102 u82 82),Z2109,Z2109⟩,⟨(R u63 Z3025 63),(R Z6830 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z3975 u76 76),Z7458,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z4652,Z7659,(R u83 (R u65 Z128 65) 83)⟩,⟨Z1064,Z5307,Z1064,Z1064⟩,⟨Z2358,Z6402,Z2358,Z2358⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6978 u110 110),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z353,(R Z4794 u22 22),Z7767,Z353⟩,⟨(R u32 Z1399 32),(R Z5497 u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2622 113),(R Z6611 u44 44),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3575,Z7131,Z3575,Z3575⟩⟩,⟨⟨Z579,(R (R Z4945 u22 22) u76 76),Z579,Z579⟩,⟨Z1817,(R Z5974 u88 88),Z1817,Z1817⟩,⟨Z2872,(R Z6743 u44 44),Z2872,Z2872⟩,⟨Z3761,(R (R (R Z7244 u82 82) u94 94) u110 110),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z755 79),Z5134,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2145,(R Z6150 u44 44),Z2145,Z2145⟩,⟨(R Z3096 u44 44),Z6850,(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨(R (R Z4060 u22 22) u76 76),(R (R Z7510 u88 88) u118 118),(R (R Z4060 u22 22) u76 76),(R (R Z4060 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4712,(R Z7685 u118 118),(R u1 Z195 1)⟩,⟨(R (R Z1154 u19 19) u31 31),(R Z5345 u22 22),(R (R Z1154 u19 19) u31 31),(R (R Z1154 u19 19) u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6483,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3355,(R (R Z7027 u44 44) u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z414 1),Z4832,Z7795,(R u1 Z414 1)⟩,⟨Z1490,(R Z5650 u124 124),Z1490,Z1490⟩,⟨Z2680,Z6663,Z2680,Z2680⟩,⟨Z3619,Z7160,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z656 79),(R Z4987 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1923,(R Z6014 u110 110),Z1923,Z1923⟩,⟨(R u113 Z2946 113),(R Z6763 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3830,(R Z7264 u82 82),Z3830,Z3830⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5186,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2182,(R Z6186 u82 82),Z2182,Z2182⟩,⟨Z3177,(R Z6875 u44 44),Z3177,Z3177⟩,⟨Z4144,(R Z7531 u88 88),Z4144,Z4144⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4176,(R Z7538 u88 88),(R u1 Z6 1)⟩,⟨(R Z887 u22 22),Z5191,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2188 u110 110),(R Z6199 u82 82),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3194,(R Z6880 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z225 65),(R Z4732 u124 124),(R (R Z7692 u44 44) u94 94),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),(R Z5351 u22 22),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6496 u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3378,(R Z7034 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z434 65),Z4848,(R Z7812 u110 110),(R u65 Z434 65)⟩,⟨(R Z1496 u94 94),Z5692,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6674 u44 44) u110 110),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3637,(R (R Z7165 u44 44) u118 118),Z3637,Z3637⟩⟩,⟨⟨Z669,(R Z5001 u76 76),Z669,Z669⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6022 u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u113 Z2956 113),(R Z6788 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3848,(R (R Z7278 u44 44) u82 82),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4308 u22 22) u124 124),(R (R (R Z7562 u88 88) u110 110) u118 118),(R (R u65 Z34 65) u81 81)⟩,⟨Z981,Z5215,Z981,Z981⟩,⟨Z2269,(R Z6230 u82 82),Z2269,Z2269⟩,⟨(R u63 Z3238 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z281,(R Z4752 u22 22),(R (R (R Z7728 u94 94) u110 110) u118 118),Z281⟩,⟨(R u90 Z1267 90),(R Z5404 u22 22),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2530 113),(R Z6555 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3439,(R Z7086 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R Z483 u26 26),(R Z4903 u124 124),(R (R Z7845 u44 44) u110 110),(R Z483 u26 26)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5832,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2764,(R Z6699 u110 110),Z2764,Z2764⟩,⟨Z3683,(R (R Z7206 u82 82) u88 88),Z3683,Z3683⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z5056 u76 76) u124 124),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6071,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u90 Z2998 90),(R Z6818 u94 94),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3881,(R (R Z7407 u88 88) u110 110),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4500,(R Z7642 u94 94),(R u65 Z68 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5290 u124 124),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2341,(R Z6366 u88 88),Z2341,Z2341⟩,⟨(R u127 Z3260 127),(R Z6951 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4779,Z7756,(R u15 Z315 15)⟩,⟨(R (R Z1363 u19 19) u31 31),(R Z5452 u124 124),(R (R Z1363 u19 19) u31 31),(R (R Z1363 u19 19) u31 31)⟩,⟨(R u49 Z2550 49),(R Z6587 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3510,Z7117,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z529 15),(R Z4929 u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1765,(R Z5869 u124 124),Z1765,Z1765⟩,⟨(R u127 Z2837 127),Z6728,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3733,(R Z7232 u82 82),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z744 79),(R Z5085 u22 22),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2122,(R Z6128 u94 94),Z2122,Z2122⟩,⟨(R u127 Z3057 127),(R Z6836 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3992,(R Z7495 u88 88),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4672,Z7666,(R u36 Z160 36)⟩,⟨(R Z1075 u81 81),(R Z5312 u124 124),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2369 u38 38),Z6439,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3293 127),(R Z6989 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z376 u40 40),Z4800,(R Z7782 u44 44),(R Z376 u40 40)⟩,⟨(R u32 Z1412 32),(R Z5504 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2634 113),Z6618,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3595,Z7136,Z3595,Z3595⟩⟩,⟨⟨(R Z591 u44 44),(R Z4953 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5990,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u104 Z2891 104),(R (R Z6750 u82 82) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3773,(R Z7249 u82 82),Z3773,Z3773⟩⟩,⟨⟨(R u15 Z762 15),Z5167,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2156,Z6159,Z2156,Z2156⟩,⟨(R u63 Z3128 63),Z6857,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z4092 u76 76),(R (R Z7519 u88 88) u94 94),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4241,(R Z7543 u88 88),(R u1 Z15 1)⟩,⟨(R u83 Z949 83),(R Z5196 u22 22),(R u83 Z949 83),(R u83 Z949 83)⟩,⟨(R Z2212 u44 44),(R Z6210 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3198,(R Z6884 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z233 65),(R Z4736 u76 76),(R Z7696 u94 94),(R u65 Z233 65)⟩,⟨Z1192,(R Z5362 u22 22),Z1192,Z1192⟩,⟨(R u49 Z2509 49),(R (R Z6519 u94 94) u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R (R Z7042 u82 82) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z446 65),Z4882,(R Z7817 u118 118),(R u65 Z446 65)⟩,⟨(R u32 Z1504 32),Z5817,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2705 49),(R Z6680 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3644,(R Z7169 u110 110),Z3644,Z3644⟩⟩,⟨⟨Z688,(R Z5032 u76 76),Z688,Z688⟩,⟨(R Z2001 u40 40),Z6031,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2966,(R Z6794 u88 88),Z2966,Z2966⟩,⟨Z3860,(R (R (R Z7283 u44 44) u82 82) u110 110),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4364 u124 124),(R (R Z7566 u88 88) u118 118),(R u1 Z38 1)⟩,⟨Z985,(R Z5220 u124 124),Z985,Z985⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6310,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z6912 u44 44) u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u102 Z286 102),Z4763,(R Z7736 u44 44),(R u102 Z286 102)⟩,⟨(R Z1287 u81 81),(R Z5409 u22 22),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u113 Z2535 113),(R Z6562 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3458,(R (R Z7091 u88 88) u110 110),Z3458,Z3458⟩⟩,⟨⟨Z492,(R Z4908 u76 76),(R (R Z7849 u110 110) u118 118),Z492⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5839,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6707,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3697,(R (R (R Z7211 u82 82) u88 88) u110 110),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z727 15),Z5065,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2083,(R Z6087 u110 110),Z2083,Z2083⟩,⟨(R u90 Z3010 90),Z6823,(R u90 Z3010 90),(R u90 Z3010 90)⟩,⟨Z3886,Z7431,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4624,(R Z7648 u110 110),(R u1 Z92 1)⟩,⟨(R Z1048 u22 22),(R Z5296 u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2345 u110 110),(R (R Z6387 u88 88) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3264,(R (R Z6957 u88 88) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z331 79),Z4783,(R Z7760 u44 44),(R u79 Z331 79)⟩,⟨Z1370,(R Z5486 u124 124),Z1370,Z1370⟩,⟨(R u113 Z2575 113),(R Z6594 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3543,(R Z7122 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z551 79),(R Z4934 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1785,Z5954,Z1785,Z1785⟩,⟨(R u127 Z2847 127),(R Z6734 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3745,(R (R Z7236 u82 82) u118 118),Z3745,Z3745⟩⟩,⟨⟨(R u79 Z748 79),Z5099,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2134,Z6134,Z2134,Z2134⟩,⟨(R Z3068 u124 124),Z6842,(R Z3068 u124 124),(R Z3068 u124 124)⟩,⟨Z4028,(R Z7502 u88 88),Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z179,(R Z4688 u124 124),(R (R Z7678 u44 44) u110 110),Z179⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z5320 u22 22),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6455,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3318,(R Z6999 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u104 Z383 104),Z4807,(R Z7788 u44 44),(R u104 Z383 104)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z5508 u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u36 Z2655 36),(R Z6624 u118 118),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3602,(R Z7143 u118 118),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z621 15),(R Z4960 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1892 u38 38),Z5998,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6755 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3813,(R Z7254 u82 82),Z3813,Z3813⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5174,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2166,Z6166,Z2166,Z2166⟩,⟨(R u127 Z3153 127),(R Z6861 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R Z4107 u76 76),(R Z7523 u88 88),(R Z4107 u76 76),(R Z4107 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4264 u22 22),(R Z7554 u88 88),(R u65 Z21 65)⟩,⟨(R u83 Z960 83),(R Z5203 u22 22),(R u83 Z960 83),(R u83 Z960 83)⟩,⟨Z2219,(R (R Z6216 u44 44) u82 82),Z2219,Z2219⟩,⟨(R (R Z3225 u94 94) u118 118),Z6892,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z247,(R Z4744 u76 76),(R (R Z7718 u44 44) u94 94),Z247⟩,⟨(R u32 Z1202 32),(R Z5394 u22 22),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u49 Z2514 49),Z6535,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3415,(R (R Z7049 u82 82) u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z452 65),Z4891,(R Z7837 u110 110),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5823,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),(R Z6686 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3656,(R (R Z7188 u82 82) u88 88),Z3656,Z3656⟩⟩,⟨⟨Z693,(R Z5043 u76 76),Z693,Z693⟩,⟨(R u104 Z2010 104),Z6042,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2979,(R Z6798 u88 88),Z2979,Z2979⟩,⟨Z3866,(R (R Z7287 u82 82) u110 110),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4452,(R Z7592 u44 44),(R u1 Z42 1)⟩,⟨Z989,Z5254,Z989,Z989⟩,⟨Z2300,(R Z6332 u44 44),Z2300,Z2300⟩,⟨(R u127 Z3251 127),Z6934,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z290,Z4767,Z7740,Z290⟩,⟨(R u90 Z1330 90),(R Z5414 u22 22),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2542 49),Z6567,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3465,(R Z7107 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u90 Z504 90),(R Z4917 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5848 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2808 63),Z6716,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3704,(R (R Z7216 u82 82) u94 94),Z3704,Z3704⟩⟩,⟨⟨(R u15 Z732 15),Z5070,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2105,(R Z6094 u118 118),Z2105,Z2105⟩,⟨(R u63 Z3019 63),(R Z6827 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R Z3966 u124 124),Z7450,(R Z3966 u124 124),(R Z3966 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4640,(R Z7655 u44 44),(R u65 Z118 65)⟩,⟨Z1057,Z5304,Z1057,Z1057⟩,⟨Z2352,(R (R Z6395 u88 88) u118 118),Z2352,Z2352⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6973,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4791 u22 22),(R (R Z7764 u110 110) u118 118),(R u79 Z343 79)⟩,⟨(R u83 Z1382 83),(R Z5492 u124 124),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨(R u49 Z2596 49),Z6599,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3560,(R (R Z7126 u94 94) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4939 u22 22) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1813 u100 100),Z5960,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2855,Z6739,Z2855,Z2855⟩,⟨Z3758,(R (R Z7240 u82 82) u94 94),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z752 79),(R Z5125 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2142,Z6140,Z2142,Z2142⟩,⟨(R Z3092 u44 44),(R Z6846 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z4044 u124 124),(R (R Z7507 u44 44) u88 88),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4701 u124 124),(R Z7682 u110 110),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1150 u19 19) u31 31),(R (R Z5325 u22 22) u124 124),(R (R Z1150 u19 19) u31 31),(R (R Z1150 u19 19) u31 31)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6476 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,Z7015,Z3324,Z3324⟩⟩,⟨⟨(R u104 Z397 104),(R Z4811 u124 124),(R (R Z7792 u110 110) u118 118),(R u104 Z397 104)⟩,⟨Z1454,Z5643,Z1454,Z1454⟩,⟨(R u36 Z2666 36),(R Z6656 u44 44),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3616,Z7151,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4964 u76 76) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1899 102),(R Z6010 u44 44),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2932 49),(R (R Z6760 u82 82) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3826,(R (R Z7261 u82 82) u110 110),Z3826,Z3826⟩⟩,⟨⟨(R u79 Z788 79),Z5183,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2176,(R (R Z6178 u82 82) u88 88),Z2176,Z2176⟩,⟨(R u127 Z3164 127),Z6871,(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R Z4120 u76 76),(R Z7528 u88 88),(R Z4120 u76 76),(R Z4120 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4292 u22 22),(R (R Z7558 u44 44) u88 88),(R u65 Z27 65)⟩,⟨(R u83 (R Z966 u81 81) 83),(R Z5207 u22 22),(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨Z2237,(R Z6222 u82 82),Z2237,Z2237⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),(R Z6897 u110 110),(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4748 u76 76),(R (R Z7724 u44 44) u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1260 u26 26),(R Z5399 u22 22),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2525 113),Z6548,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,Z7081,Z3432,Z3432⟩⟩,⟨⟨Z470,(R Z4899 u124 124),Z7841,Z470⟩,⟨(R u32 Z1620 32),Z5828,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u113 Z2744 113),(R Z6691 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3666,(R (R Z7202 u82 82) u88 88),Z3666,Z3666⟩⟩,⟨⟨Z702,(R (R Z5052 u76 76) u124 124),Z702,Z702⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6062,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2989 u26 26),(R Z6803 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3875,(R Z7291 u82 82),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4468,(R (R Z7638 u44 44) u94 94),(R u65 Z62 65)⟩,⟨(R u83 Z1004 83),Z5286,(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨Z2319,Z6347,Z2319,Z2319⟩,⟨(R u127 Z3255 127),(R Z6947 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z294,Z4772,(R Z7746 u118 118),Z294⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5436,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u49 Z2546 49),Z6579,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3491,(R Z7113 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4921 u22 22) u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u102 Z1755 102),(R Z5864 u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u63 Z2823 63),Z6721,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3718,(R (R Z7227 u82 82) u94 94),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z739 15),(R Z5075 u22 22),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2110,(R Z6103 u82 82),Z2110,Z2110⟩,⟨(R u63 Z3035 63),(R Z6831 u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨(R Z3976 u76 76),(R Z7459 u118 118),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4656,(R Z7662 u44 44),(R u65 Z129 65)⟩,⟨(R Z1070 u81 81),(R Z5308 u124 124),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2360,Z6411,Z2360,Z2360⟩,⟨(R u63 Z3272 63),Z6979,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z356,(R Z4795 u22 22),(R Z7768 u118 118),Z356⟩,⟨(R u32 Z1400 32),Z5499,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2623 113),(R Z6612 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3578,(R Z7132 u44 44),Z3578,Z3578⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4948 u22 22) u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u36 Z1821 36),Z5982,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2874,(R Z6744 u110 110),Z2874,Z2874⟩,⟨Z3762,(R (R Z7245 u82 82) u94 94),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z757 79),Z5135,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2146,(R Z6151 u44 44),Z2146,Z2146⟩,⟨(R Z3097 u44 44),(R Z6851 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨(R Z4069 u76 76),(R Z7511 u88 88),(R Z4069 u76 76),(R Z4069 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4716 u124 124),Z7686,(R u1 Z200 1)⟩,⟨(R (R Z1155 u19 19) u31 31),(R Z5346 u22 22),(R (R Z1155 u19 19) u31 31),(R (R Z1155 u19 19) u31 31)⟩,⟨Z2454,(R Z6487 u118 118),Z2454,Z2454⟩,⟨Z3357,(R Z7028 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z415 1),Z4835,(R Z7796 u118 118),(R u1 Z415 1)⟩,⟨Z1491,Z5651,Z1491,Z1491⟩,⟨Z2686,(R Z6667 u118 118),Z2686,Z2686⟩,⟨Z3620,(R Z7161 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4989 u76 76) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6015 u110 110),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2947 113),(R Z6779 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3831,(R (R Z7267 u44 44) u82 82),Z3831,Z3831⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5187,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2183 u110 110),(R Z6194 u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3183,(R (R Z6876 u44 44) u118 118),Z3183,Z3183⟩,⟨Z4160,(R (R Z7534 u44 44) u88 88),Z4160,Z4160⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4184 u124 124),(R Z7540 u88 88),(R u1 Z7 1)⟩,⟨(R Z888 u26 26),(R Z5192 u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2189,(R Z6202 u82 82),Z2189,Z2189⟩,⟨Z3195,(R Z6881 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z226 65),(R Z4733 u76 76),(R (R Z7693 u94 94) u110 110),(R u65 Z226 65)⟩,⟨(R u32 Z1187 32),(R Z5359 u22 22),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u104 Z2497 104),(R Z6498 u94 94),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3380,(R Z7036 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z437 65),Z4877,(R Z7814 u110 110),(R u65 Z437 65)⟩,⟨(R Z1497 u94 94),Z5704,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6675 u44 44) u110 110),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3639,(R Z7166 u44 44),Z3639,Z3639⟩⟩,⟨⟨Z671,(R Z5029 u76 76),Z671,Z671⟩,⟨Z1977,(R Z6023 u118 118),Z1977,Z1977⟩,⟨(R u113 Z2958 113),Z6790,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3849,(R (R Z7279 u82 82) u110 110),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z35,Z4344,(R (R Z7563 u88 88) u110 110),Z35⟩,⟨Z982,Z5216,Z982,Z982⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6231 u82 82),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u63 Z3239 63),(R Z6905 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u102 Z282 102),Z4753,(R (R Z7730 u94 94) u118 118),(R u102 Z282 102)⟩,⟨(R u90 Z1268 90),(R Z5405 u22 22),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2531 113),(R Z6556 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,(R Z7087 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z484 u26 26),(R Z4904 u76 76),(R (R Z7846 u44 44) u118 118),(R Z484 u26 26)⟩,⟨Z1659,(R Z5833 u124 124),Z1659,Z1659⟩,⟨(R Z2774 u38 38),(R Z6700 u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3684,(R (R Z7207 u82 82) u88 88),Z3684,Z3684⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z5057 u22 22),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6079,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u90 Z3001 90),Z6819,(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨Z3883,(R Z7408 u88 88),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4504,Z7643,(R u65 Z70 65)⟩,⟨Z1023,Z5291,Z1023,Z1023⟩,⟨(R Z2342 u110 110),(R Z6368 u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3261 127),(R (R Z6954 u44 44) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4780,(R Z7757 u118 118),(R u15 Z318 15)⟩,⟨(R Z1364 u31 31),Z5481,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2551 49),(R Z6588 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,(R Z7118 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z530 15),(R Z4930 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u36 Z1770 36),Z5870,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2840 127),(R Z6729 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3735,(R (R Z7233 u44 44) u82 82),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5086 u22 22) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2130,Z6130,Z2130,Z2130⟩,⟨(R u127 Z3061 127),(R (R Z6837 u94 94) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4004,(R (R Z7497 u88 88) u110 110),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4676,(R Z7673 u44 44),(R u36 Z161 36)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z5314 u22 22),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R Z2370 u38 38),(R Z6450 u94 94),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3298 127),(R (R Z6990 u94 94) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z377 u40 40),Z4801,(R Z7783 u110 110),(R Z377 u40 40)⟩,⟨(R u32 Z1413 32),Z5505,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 (R u83 Z2635 83) 113),Z6619,(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,⟨Z3596,(R Z7140 u44 44),Z3596,Z3596⟩⟩,⟨⟨Z618,(R Z4954 u76 76),Z618,Z618⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5991,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u104 Z2902 104),(R Z6752 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3774,(R Z7251 u82 82),Z3774,Z3774⟩⟩,⟨⟨(R u15 Z763 15),Z5168,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2162 u44 44),(R Z6162 u118 118),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3140 63),(R Z6858 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4096 u76 76),(R (R (R Z7520 u88 88) u94 94) u118 118),(R Z4096 u76 76),(R Z4096 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4245 u124 124),(R (R Z7544 u88 88) u118 118),(R u1 Z18 1)⟩,⟨(R u83 Z950 83),(R Z5200 u22 22),(R u83 Z950 83),(R u83 Z950 83)⟩,⟨(R Z2214 u44 44),(R Z6212 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3200,(R Z6887 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z237 65),(R Z4738 u76 76),(R (R Z7700 u44 44) u94 94),(R u65 Z237 65)⟩,⟨(R u32 Z1199 32),(R Z5390 u22 22),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u49 Z2510 49),(R Z6522 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3397,(R Z7043 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z447 65),Z4885,(R (R Z7833 u44 44) u110 110),(R u65 Z447 65)⟩,⟨Z1510,Z5818,Z1510,Z1510⟩,⟨(R u49 Z2706 49),(R (R Z6682 u44 44) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,(R Z7170 u118 118),Z3649,Z3649⟩⟩,⟨⟨Z689,(R (R Z5034 u76 76) u124 124),Z689,Z689⟩,⟨(R Z2002 u40 40),Z6032,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2968,(R (R Z6795 u88 88) u94 94),Z2968,Z2968⟩,⟨Z3861,(R (R Z7284 u44 44) u82 82),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4368,Z7568,(R u1 Z39 1)⟩,⟨Z986,Z5221,Z986,Z986⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6311,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3248 127),(R (R Z6913 u82 82) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z287,Z4764,(R Z7737 u110 110),Z287⟩,⟨(R u90 Z1317 90),(R Z5411 u22 22),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2537 113),(R Z6563 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,(R Z7092 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u90 Z495 90),(R Z4909 u76 76),(R Z7850 u110 110),(R u90 Z495 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5843,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6711 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3699,(R (R Z7212 u82 82) u88 88),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z728 15),Z5067,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2084,(R Z6088 u110 110),Z2084,Z2084⟩,⟨(R u90 Z3011 90),(R Z6824 u44 44),(R u90 Z3011 90),(R u90 Z3011 90)⟩,⟨(R Z3898 u76 76),(R Z7432 u118 118),(R Z3898 u76 76),(R Z3898 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4628,Z7649,(R u65 Z115 65)⟩,⟨Z1051,Z5300,Z1051,Z1051⟩,⟨Z2347,(R (R Z6388 u88 88) u110 110),Z2347,Z2347⟩,⟨(R u63 Z3265 63),(R Z6958 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4784 u22 22),(R (R Z7761 u44 44) u118 118),(R u79 Z334 79)⟩,⟨(R u83 Z1375 83),Z5488,(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6595 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3546,(R (R Z7123 u44 44) u94 94),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4935 u76 76) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1791,Z5955,Z1791,Z1791⟩,⟨(R u127 Z2849 127),Z6736,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3746,(R Z7237 u82 82),Z3746,Z3746⟩⟩,⟨⟨(R u79 Z749 79),(R Z5100 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2135,Z6135,Z2135,Z2135⟩,⟨Z3073,(R Z6843 u44 44),Z3073,Z3073⟩,⟨Z4032,(R Z7503 u88 88),Z4032,Z4032⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4692,(R Z7679 u44 44),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z5321 u22 22),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6458,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z7004 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u104 Z386 104),Z4808,(R (R Z7789 u44 44) u118 118),(R u104 Z386 104)⟩,⟨Z1447,Z5625,Z1447,Z1447⟩,⟨(R u36 Z2661 36),Z6626,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3613,Z7144,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z622 15),(R Z4961 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1893 u38 38),Z5999,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6756 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3816,(R (R Z7255 u82 82) u118 118),Z3816,Z3816⟩⟩,⟨⟨(R u15 Z767 15),Z5177,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2170,Z6168,Z2170,Z2170⟩,⟨(R u127 Z3154 127),Z6862,(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R Z4108 u76 76),(R Z7525 u88 88),(R Z4108 u76 76),(R Z4108 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4268 u22 22),(R (R Z7555 u88 88) u118 118),(R u65 Z23 65)⟩,⟨(R u83 Z961 83),(R Z5204 u22 22),(R u83 Z961 83),(R u83 Z961 83)⟩,⟨Z2223,(R (R Z6218 u82 82) u110 110),Z2223,Z2223⟩,⟨(R (R Z3226 u94 94) u110 110),Z6893,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4745 u76 76),(R Z7720 u94 94),(R Z269 u38 38)⟩,⟨(R Z1205 u22 22),(R (R Z5395 u22 22) u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u49 Z2518 49),Z6538,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,(R Z7050 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z455,Z4894,(R (R Z7838 u110 110) u118 118),Z455⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5824,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2738 113),(R Z6687 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3658,(R (R Z7191 u82 82) u94 94),Z3658,Z3658⟩⟩,⟨⟨Z694,(R Z5047 u76 76),Z694,Z694⟩,⟨Z2029,(R Z6046 u88 88),Z2029,Z2029⟩,⟨Z2986,(R Z6800 u88 88),Z2986,Z2986⟩,⟨Z3868,(R (R (R Z7288 u82 82) u110 110) u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4456,(R Z7595 u118 118),(R u1 Z43 1)⟩,⟨Z990,Z5255,Z990,Z990⟩,⟨Z2303,(R Z6335 u110 110),Z2303,Z2303⟩,⟨(R u127 Z3252 127),Z6937,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4768 u22 22),(R Z7743 u44 44),(R u102 Z291 102)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R Z5415 u22 22) u124 124),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u49 Z2543 49),Z6570,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3467,Z7108,Z3467,Z3467⟩⟩,⟨⟨(R u90 Z505 90),(R Z4918 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5849,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),(R Z6717 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3706,(R (R Z7222 u44 44) u82 82),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z734 15),(R Z5071 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2107,(R Z6095 u118 118),Z2107,Z2107⟩,⟨(R u63 Z3023 63),Z6828,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3970,(R Z7451 u118 118),Z3970,Z3970⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R Z4644 u124 124),Z7657,(R u83 (R u65 Z126 65) 83)⟩,⟨Z1058,(R Z5305 u124 124),Z1058,Z1058⟩,⟨Z2354,(R Z6398 u88 88),Z2354,Z2354⟩,⟨(R u63 Z3269 63),Z6974,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4792 u22 22),(R Z7765 u110 110),(R u79 Z346 79)⟩,⟨Z1390,Z5495,Z1390,Z1390⟩,⟨(R u49 Z2597 49),Z6607,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3561,(R Z7127 u94 94),Z3561,Z3561⟩⟩,⟨⟨Z568,(R (R Z4940 u22 22) u76 76),Z568,Z568⟩,⟨(R Z1814 u100 100),(R Z5962 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2859,Z6740,Z2859,Z2859⟩,⟨Z3759,(R (R Z7242 u82 82) u94 94),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z753 79),Z5130,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2143,Z6147,Z2143,Z2143⟩,⟨(R Z3094 u44 44),Z6847,(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨Z4048,(R (R Z7508 u88 88) u110 110),Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4704 u124 124),(R (R Z7683 u110 110) u118 118),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1151 u19 19) u31 31),(R Z5326 u22 22),(R (R Z1151 u19 19) u31 31),(R (R Z1151 u19 19) u31 31)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6479 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3326,(R Z7022 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R Z400 u88 88),Z4812,(R Z7793 u110 110),(R Z400 u88 88)⟩,⟨(R Z1470 u31 31),Z5647,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u36 Z2667 36),(R Z6659 u110 110),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3617,(R Z7158 u44 44),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z647 79),(R Z4965 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1905 102),(R Z6011 u44 44),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2940 113),(R Z6761 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3828,(R Z7262 u82 82),Z3828,Z3828⟩⟩,⟨⟨(R u79 Z793 79),Z5184,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2177,(R Z6182 u82 82),Z2177,Z2177⟩,⟨(R u127 Z3165 127),(R Z6872 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R Z4128 u22 22),(R (R Z7529 u88 88) u118 118),(R Z4128 u22 22),(R Z4128 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4296 u22 22),(R (R (R Z7559 u44 44) u88 88) u118 118),(R u65 Z28 65)⟩,⟨(R u83 (R Z967 u81 81) 83),Z5209,(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨Z2238,(R Z6223 u82 82),Z2238,Z2238⟩,⟨(R u63 Z3233 63),Z6898,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4749 u76 76) u124 124),(R (R (R Z7725 u44 44) u94 94) u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1262 90),(R Z5400 u22 22),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2526 113),(R Z6551 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3433,(R Z7083 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z472,Z4900,(R Z7842 u118 118),Z472⟩,⟨(R u32 Z1621 32),Z5829,(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u113 Z2745 113),(R (R Z6694 u110 110) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3668,(R (R Z7203 u82 82) u88 88),Z3668,Z3668⟩⟩,⟨⟨Z708,(R Z5053 u76 76),Z708,Z708⟩,⟨(R u104 Z2064 104),Z6063,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2990 u26 26),(R (R Z6804 u88 88) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3876,(R (R Z7292 u82 82) u118 118),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4484,(R (R Z7639 u94 94) u110 110),(R u65 Z63 65)⟩,⟨(R u83 Z1005 83),Z5287,(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨Z2338,(R Z6362 u88 88),Z2338,Z2338⟩,⟨(R u127 Z3256 127),(R (R Z6948 u88 88) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z300,Z4776,Z7747,Z300⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5440,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u49 Z2547 49),(R Z6583 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,(R Z7114 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z519 15),(R Z4922 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u102 Z1756 102),Z5865,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u63 Z2824 63),Z6725,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3719,(R Z7228 u82 82),Z3719,Z3719⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5080 u22 22),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2112,(R Z6104 u82 82),Z2112,Z2112⟩,⟨(R u63 Z3036 63),(R Z6833 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3980,Z7465,Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4660,(R Z7663 u110 110),(R u83 (R u65 Z130 65) 83)⟩,⟨(R Z1071 u81 81),Z5309,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2361,Z6415,Z2361,Z2361⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6980 u118 118),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z359,(R Z4796 u22 22),(R Z7771 u44 44),Z359⟩,⟨(R u32 Z1401 32),Z5500,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 (R u83 Z2624 83) 113),(R Z6614 u110 110),(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,⟨Z3579,(R Z7133 u110 110),Z3579,Z3579⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4949 u22 22) u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u36 Z1822 36),Z5983,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2880 u40 40),Z6745,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3763,(R (R (R Z7246 u82 82) u94 94) u118 118),Z3763,Z3763⟩⟩,⟨⟨(R u15 Z759 15),(R Z5136 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2153,(R Z6152 u44 44),Z2153,Z2153⟩,⟨Z3124,(R Z6852 u110 110),Z3124,Z3124⟩,⟨(R Z4071 u76 76),(R (R Z7512 u88 88) u94 94),(R Z4071 u76 76),(R Z4071 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4720,(R Z7687 u118 118),(R u1 Z201 1)⟩,⟨(R u83 Z1167 83),(R Z5348 u22 22),(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6490,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3372,(R (R Z7029 u44 44) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z421 1),(R Z4836 u124 124),(R Z7804 u110 110),(R u1 Z421 1)⟩,⟨Z1493,(R Z5652 u124 124),Z1493,Z1493⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6668 u118 118),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3632,Z7162,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z658 79),(R Z4990 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6016 u110 110),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2952 113),Z6783,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3832,(R (R Z7268 u82 82) u110 110),Z3832,Z3832⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5188 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2184 u110 110),(R Z6195 u82 82),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3185,(R Z6877 u44 44),Z3185,Z3185⟩,⟨Z4164,(R (R Z7535 u88 88) u110 110),Z4164,Z4164⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32019 ok32019)
