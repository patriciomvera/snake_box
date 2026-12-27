import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s40541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 8707628905994274553894) (lf 57349)) (node (lf 1237135) (lf 1135024766928781398) (lf 1237135) (lf 1237135)) (node (lf 112713499443340) (lf 112162400534582) (lf 112713499443340) (lf 112713499443340)) (node (lf 16309182643) (lf 9002641686692668473352) (lf 16309182643) (lf 16309182643))) (node (node (lf 1188963496369373188) (lf 3506553) (lf 891806191687614506) (lf 1188963496369373188)) (node (lf 11745452175) (lf 981896878617214992) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215052822) (lf 136347495596096) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1121531563521802424) (lf 882780299929878536) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9346855575561) (lf 109961632309276) (lf 8707809059874974351416) (lf 9346855575561)) (node (lf 66524279136281) (lf 136352864600088) (lf 66524279136281) (lf 66524279136281)) (node (lf 13060808272824844976194) (lf 1135020364117213262) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105473) (lf 9002776796880513089548) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252196339615170568) (lf 13691805760) (lf 8707809067571555745862) (lf 84628054252196339615170568)) (node (lf 1459212463387459588) (lf 963882480913006620) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16846250155) (lf 1062940778773078054) (lf 16846250155) (lf 16846250155)) (node (lf 3309863) (lf 6936741465019331723284) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3178841) (lf 7748515307749944885286) (lf 1335431)) (node (lf 19596607492) (lf 927820693310210064) (lf 19596607492) (lf 19596607492)) (node (lf 7583948817) (lf 112162668806202) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028069) (lf 7231871349203642138632) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9597722763) (lf 3506559) (lf 7969822200036403380274) (lf 9597722763)) (node (lf 1378133375436873746) (lf 819740897712504856) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 48934106603545) (lf 131955087179888) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846250203) (lf 945830695518486536) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 878304193596047406) (lf 9002893916859104002108) (lf 5570207763)) (node (lf 138001394393267) (lf 136347495596056) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 1117024657037197396) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 7231970430594467725324) (lf 3219847) (lf 3219847))) (node (node (lf 12550627467) (lf 13691846723) (lf 972892974407680082) (lf 12550627467)) (node (lf 12027736546106338197510) (lf 8855419025868775440412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127590605) (lf 882808887433527356) (lf 139104127590605) (lf 139104127590605)) (node (lf 3277107) (lf 828743701471100948) (lf 3277107) (lf 3277107)))) (node (node (node (lf 172037) (lf 3318163) (lf 1062940778773053478) (lf 172037)) (node (lf 1515657) (lf 900815592649768976) (lf 1515657) (lf 1515657)) (node (lf 1089990970954113218) (lf 9298086856935755857978) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880247) (lf 9002776794681489833992) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321394720907) (lf 927831143100301328) (lf 9003074055346641010738) (lf 86321394720907)) (node (lf 12685041813) (lf 1135002771930857496) (lf 12685041813) (lf 12685041813)) (node (lf 104576584825608357357961242) (lf 1117010368754810966) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719085) (lf 6936642381429482881036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15944596496389) (lf 837769597188259894) (lf 972880880585080892) (lf 15944596496389)) (node (lf 68723570860061) (lf 9297942725255005323292) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449944167) (lf 666607518017028104) (lf 7449944167) (lf 7449944167)) (node (lf 3490065) (lf 891789698207891468) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736230924) (lf 113263389204558) (lf 1099008059235991644) (lf 85837127663781805736230924)) (node (lf 119310502125705) (lf 1117002670428586030) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194319) (lf 972888576562495562) (lf 16175194319) (lf 16175194319)) (node (lf 3350935) (lf 882786896999645204) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3342701) (lf 828755796904312874) (lf 4764917767)) (node (lf 8633913991695749628042) (lf 79170474868752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672078421) (lf 113263388508224) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445950943320) (lf 7969822176946659196936) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3154255887) (lf 13691543576) (lf 9002893914660080746552) (lf 3154255887)) (node (lf 30239992635415) (lf 1116994970222805016) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567320846287716380) (lf 136353133035604) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1007711) (lf 7748380185467472363532) (lf 1007711) (lf 1007711))) (node (node (lf 12282159251) (lf 112162669617210) (lf 7969939303522319876164) (lf 12282159251)) (node (lf 1564847) (lf 112160655540252) (lf 1564847) (lf 1564847)) (node (lf 1621361843598311524) (lf 909804096918732812) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490077) (lf 1062926485121892364) (lf 3490077) (lf 3490077))) (node (node (lf 270351) (lf 981897979403911246) (lf 270351) (lf 270351)) (node (lf 129207314784459) (lf 9150422830154240180278) (lf 129207314784459) (lf 129207314784459)) (node (lf 140753663541484) (lf 134148204068959) (lf 140753663541484) (lf 140753663541484)) (node (lf 3227975) (lf 9002956945263654748180) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 90119) (lf 3277139) (lf 6936804525309719674918) (lf 90119)) (node (lf 2214830105) (lf 1135026965952036954) (lf 2214830105) (lf 2214830105)) (node (lf 129756131000460) (lf 927841584434233398) (lf 129756131000460) (lf 129756131000460)) (node (lf 68727329415253) (lf 6789068426640514777096) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 110510650499207) (lf 3375485) (lf 909820590197129258) (lf 110510650499207)) (node (lf 96218744414351) (lf 981863889644453904) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415303) (lf 1117010363385823296) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615731) (lf 7453376393276635529224) (lf 8389615731) (lf 8389615731))) (node (node (lf 10035172900632860393480) (lf 112163273539612) (lf 8707836081472738623544) (lf 10035172900632860393480)) (node (lf 1515703) (lf 117661435084824) (lf 1515703) (lf 1515703)) (node (lf 1876163) (lf 9298122896727891165262) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 8707664920497642422284) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946378259) (lf 13086916672) (lf 1062958370959097926) (lf 1946378259)) (node (lf 125907840344261) (lf 927827290783072284) (lf 125907840344261) (lf 125907840344261)) (node (lf 68727060930667) (lf 860290894329774122) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391789) (lf 765693307493105684) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3293529) (lf 8707745999584586399782) (lf 1597579)) (node (lf 1324114369164197927) (lf 1080943082922508304) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 184725470298128) (lf 1080966172667019322) (lf 184725470298128) (lf 184725470298128)) (node (lf 1135043461982863588) (lf 9002758780282980319240) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11476787339) (lf 138549404860483) (lf 8707709977384637136946) (lf 11476787339)) (node (lf 12550856883) (lf 112160655245336) (lf 12550856883) (lf 12550856883)) (node (lf 1549304248486510616) (lf 963883583377424462) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 68727732084845) (lf 8707836055084459556872) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10403094675) (lf 112161864310830) (lf 891816086486958140) (lf 10403094675)) (node (lf 138001260109995) (lf 1117010363385823256) (lf 138001260109995) (lf 138001260109995)) (node (lf 860261) (lf 9150566962934502342742) (lf 860261) (lf 860261)) (node (lf 3318163) (lf 7969840193544191967244) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 113263121031246) (lf 1062964968028864594) (lf 15944730714125)) (node (lf 113812943986823) (lf 819750795330633774) (lf 113812943986823) (lf 113812943986823)) (node (lf 1135039063399416012) (lf 945863680263340100) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3424567) (lf 7231970434992514236436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3228003) (lf 9003074048749571244070) (lf 10000343173)) (node (lf 3154468875) (lf 900819990696345616) (lf 3154468875) (lf 3154468875)) (node (lf 8929206034056095482002) (lf 8043744288718243676218) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 7453286321284087955464) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 112709673787525) (lf 981874338628845584) (lf 7969840217733447778360) (lf 112709673787525)) (node (lf 16443220153) (lf 112162400288792) (lf 16443220153) (lf 16443220153)) (node (lf 138003407790235) (lf 1135026966287581274) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975724) (lf 7748299120674179547148) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10182981046451145187346) (lf 112163273752630) (lf 1062952873400959036) (lf 10182981046451145187346)) (node (lf 8389107741) (lf 819740899725983772) (lf 8389107741) (lf 8389107741)) (node (lf 6912794663) (lf 945830694914506760) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 909804096717406220) (lf 3293461) (lf 3293461))) (node (node (lf 88521223348365) (lf 13691805780) (lf 88521223348365) (lf 88521223348365)) (node (lf 972888033719779464) (lf 1117004869451841582) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911055) (lf 1098989367538212938) (lf 16040911055) (lf 16040911055)) (node (lf 3473729) (lf 7748524305053594992660) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 7305757423382114566186) (lf 11208302727)) (node (lf 7315218445) (lf 1116971880478670864) (lf 7315218445) (lf 7315218445)) (node (lf 64327403610133) (lf 131955086458944) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445145505848) (lf 9002839845076273135624) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5301985295) (lf 119857706909720) (lf 891813888269008952) (lf 5301985295)) (node (lf 101717107957927) (lf 113254932676632) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 1117010369023246422) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 8707610877302113878028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429905047) (lf 102265520816186) (lf 9002956971651933814852) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 1116978477548437532) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742795) (lf 76972794044428) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 9003074034455920082956) (lf 3440927) (lf 3440927))) (node (node (lf 516123) (lf 1135020368882270286) (lf 516123) (lf 516123)) (node (lf 129206509461643) (lf 100061195796534) (lf 129206509461643) (lf 129206509461643)) (node (lf 7986896947) (lf 6272523563778688778248) (lf 7986896947) (lf 7986896947)) (node (lf 3162443) (lf 9002983966861419020308) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 9518817189505810874372) (lf 3424597) (lf 7231970444888118886438) (lf 9518817189505810874372)) (node (lf 4362346521) (lf 1135043456478969976) (lf 4362346521) (lf 4362346521)) (node (lf 131405532717255) (lf 1116992771199762486) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250681444) (lf 7453151213295266594824) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13490069641) (lf 3473789) (lf 8707836073776157229098) (lf 13490069641)) (node (lf 1433745) (lf 8043744265628499492880) (lf 1433745) (lf 1433745)) (node (lf 118211661586583) (lf 1135026961187029056) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255266875) (lf 8707754990291166740488) (lf 8255266875) (lf 8255266875))) (node (node (lf 88520417976457) (lf 963877533110681628) (lf 1098979471933538360) (lf 88520417976457)) (node (lf 1531963) (lf 138552156323864) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 9150666037728258162766) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 7305739392490930634764) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107389979) (lf 119859854393408) (lf 9003074066341757288518) (lf 6107389979)) (node (lf 1026932878649893058) (lf 9150512887853136592924) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8389501029) (lf 93465468461098) (lf 8389501029) (lf 8389501029)) (node (lf 3359023) (lf 8707664924895688933396) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3490139) (lf 9002902911963730853926) (lf 1089541)) (node (lf 11745419399) (lf 702640711002193936) (lf 11745419399) (lf 11745419399)) (node (lf 50033483997203) (lf 109963645714490) (lf 50033483997203) (lf 50033483997203)) (node (lf 8121147479) (lf 7231889363602151653384) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624500363) (lf 819744752043212816) (lf 9002893911361545863218) (lf 13624500363)) (node (lf 16308986035) (lf 1116978477548142616) (lf 16308986035) (lf 16308986035)) (node (lf 136903762043081) (lf 1135020369217814606) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792889672658419772) (lf 1098953083654471688) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161207443) (lf 95663149309998) (lf 7969903270327254335548) (lf 14161207443)) (node (lf 9224227824150619963546) (lf 1135026961187029016) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 9298276023513268551766) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 9002857861673805905932) (lf 3227913) (lf 3227913))) (node (node (lf 51129237020685) (lf 119860189937731) (lf 9003074072938827055186) (lf 51129237020685)) (node (lf 118211393151111) (lf 112161863499822) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211051) (lf 1062957271447494724) (lf 7584211051) (lf 7584211051)) (node (lf 3211577) (lf 7969840197942238478356) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 8707664936990316838954) (lf 13221666949)) (node (lf 102816082649227) (lf 9150404794865009737744) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972369429) (lf 13691846720) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528440295513) (lf 801715507442368520) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7526974222789667537028) (lf 1135014318145765392) (lf 9002857885863061717048) (lf 7526974222789667537028)) (node (lf 134153036562610) (lf 981884780365135896) (lf 134153036562610) (lf 134153036562610)) (node (lf 137453651968154) (lf 113263388557390) (lf 137453651968154) (lf 137453651968154)) (node (lf 1139548161054703804) (lf 8707529812508821061644) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10537312403) (lf 1080963977066709046) (lf 9003074060844199149628) (lf 10537312403)) (node (lf 16980091037) (lf 900822190524940316) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 1062924286098661384) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 945832893736435724) (lf 3424537) (lf 3424537))) (node (node (lf 6936696433977169445004) (lf 131955086458947) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328519692063694914) (lf 981880382318870574) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974385) (lf 118753631895640) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 7748542319452104507412) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 3228021) (lf 846770195413827626) (lf 11208417415)) (node (lf 7315365901) (lf 109960827142160) (lf 7315365901) (lf 7315365901)) (node (lf 64327135043605) (lf 963883575726948416) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775325369) (lf 7748479262460251439112) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13892722831) (lf 138549404860440) (lf 7969903268128231079992) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 131948912050200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17181638816) (lf 1135026966556016730) (lf 17181638816) (lf 17181638816)) (node (lf 2105535) (lf 6936741460621285212172) (lf 2105535) (lf 2105535))) (node (node (lf 31337759301641) (lf 1080966176089964602) (lf 9002983993249698086980) (lf 31337759301641)) (node (lf 614467) (lf 109961632448540) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 891794096455729172) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 7305658332095684329492) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614215221262) (lf 131952334995540) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634004080183119200394) (lf 1135007169977516086) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577896691) (lf 7231754255613330292744) (lf 16577896691) (lf 16577896691)) (node (lf 3293515) (lf 1062930883168501780) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 846767996390572070) (lf 1335429)) (node (lf 1319057) (lf 837748699420622864) (lf 1319057) (lf 1319057)) (node (lf 113813011087502) (lf 9298140897932261146678) (lf 113813011087502) (lf 113813011087502)) (node (lf 13724936103172250566740) (lf 666607518621007880) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5033271307) (lf 3383707) (lf 1098971775352143914) (lf 5033271307)) (node (lf 16107552912) (lf 8855419019271705673744) (lf 16107552912) (lf 16107552912)) (node (lf 1108004270018969750) (lf 113263389507662) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980599003) (lf 909801898499457032) (lf 16980599003) (lf 16980599003))) (node (node (lf 720655664502898824) (lf 1116982328255512604) (lf 7748515319844572790844) (lf 720655664502898824)) (node (lf 94905178124558541550665754) (lf 1080977167783411736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 1080981565829988436) (lf 1925283) (lf 1925283)) (node (lf 2105585) (lf 828739303424589836) (lf 2105585) (lf 2105585))) (node (node (lf 12550643867) (lf 136352529055808) (lf 1098989367538188362) (lf 12550643867)) (node (lf 1026932878448541828) (lf 1116978477548601372) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104127639757) (lf 972882535221231672) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506479) (lf 7305739396888977145876) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630585349) (lf 3244381) (lf 972868785151868966) (lf 4630585349)) (node (lf 15503515783) (lf 7895909104260166680592) (lf 15503515783) (lf 15503515783)) (node (lf 102158438020456222074355730) (lf 1135017069743407162) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 7969759126551875895304) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957189) (lf 109962102702096) (lf 972875383026942002) (lf 1140957189)) (node (lf 8929061901273685835922) (lf 109962840096792) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 136352864600148) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792886373586534460) (lf 6124985642184786214924) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7748434236364146507923) (lf 1080959579020197934) (lf 9002920938456868274236) (lf 7748434236364146507923)) (node (lf 35738222026781) (lf 900815593455075356) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676933) (lf 107764958093380) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 882782498953134092) (lf 3293453) (lf 3293453))) (node (node (lf 85837127537679366701088780) (lf 131954818703472) (lf 1098997064119681112) (lf 85837127537679366701088780)) (node (lf 8486466154191170060422) (lf 927851486078681134) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960527) (lf 108858027245638) (lf 7449960527) (lf 7449960527)) (node (lf 3440955) (lf 9002857866071852417044) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 7305739408983605051434) (lf 1543577607)) (node (lf 837765199679471754) (lf 837748701165731856) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327135158341) (lf 119860189937728) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 7231952413996934955016) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 918820095555379332) (lf 102265520603160) (lf 7969876246530466807864) (lf 918820095555379332)) (node (lf 1499191) (lf 102258876825624) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 1135020369486250062) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 6936723446222775697420) (lf 1056879) (lf 1056879))) (node (node (lf 1677910023) (lf 102265520652346) (lf 9002902928456405270596) (lf 1677910023)) (node (lf 516151) (lf 8855274910680699322396) (lf 516151) (lf 516151)) (node (lf 66528037642341) (lf 765688908842614796) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375389) (lf 972854492306014220) (lf 3375389) (lf 3375389))) (node (node (lf 846763051944411276) (lf 138552156905596) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 99740291233317385788735498) (lf 8043744282121173909550) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8657969257) (lf 6980100188) (lf 8657969257) (lf 8657969257)) (node (lf 3293509) (lf 7969939277134040809492) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 3252619) (lf 882798992432857130) (lf 1122313)) (node (lf 11142328850567594852390) (lf 1135017066924834832) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 1135020364117164096) (lf 1761367) (lf 1761367)) (node (lf 141303956054201) (lf 8707709954294892953608) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 9002920936257845018680) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 13422460952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 963883575726997582) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 7969759128750899150860) (lf 2023663) (lf 2023663))) (node (node (lf 31338296188937) (lf 13423108160) (lf 1062957271447568452) (lf 31338296188937)) (node (lf 1663171) (lf 1117002669220626460) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 81370840555540) (lf 15906726059) (lf 15906726059)) (node (lf 3309861) (lf 747678908983590932) (lf 3309861) (lf 3309861))) (node (node (lf 1564833) (lf 138551552344148) (lf 1564833) (lf 1564833)) (node (lf 112713566560397) (lf 963880283634581558) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 7969624018563054534664) (lf 16577880275) (lf 16577880275)) (node (lf 3211601) (lf 6789167522324991524902) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90117) (lf 3162451) (lf 9002776811174164250662) (lf 90117)) (node (lf 1564815) (lf 1080983768276009050) (lf 1564815) (lf 1564815)) (node (lf 1062962225558880396) (lf 963882482657837110) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224480056519836713138) (lf 6124985639985762959368) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1188963496839159814) (lf 3539321) (lf 8707755008982864412714) (lf 1188963496839159814)) (node (lf 16040452267) (lf 1117004867438575632) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 138546787287104) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315055288) (lf 882780300735184904) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1140973581) (lf 109964250284060) (lf 9002956965054864048184) (lf 1140973581)) (node (lf 66524816023577) (lf 138551887888408) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 8043744299713359953998) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 6789203536828359393292) (lf 8658067577) (lf 8658067577))) (node (node (lf 84628054252200188107210760) (lf 113260637044800) (lf 9002956972751445442630) (lf 84628054252200188107210760)) (node (lf 1459221259480481796) (lf 1080976071224852508) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 1098969576328912934) (lf 15772246187) (lf 15772246187)) (node (lf 3326247) (lf 7231889370199221420052) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3211609) (lf 7969876236634862157862) (lf 1597575)) (node (lf 1368103) (lf 79170474541072) (lf 1368103) (lf 1368103)) (node (lf 22549495886) (lf 927843783054721082) (lf 22549495886) (lf 22549495886)) (node (lf 16980582645) (lf 7748380183268449107976) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403029131) (lf 3539327) (lf 8707691962986127622194) (lf 10403029131)) (node (lf 1378164162030911539) (lf 837755296490422296) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 66526426882073) (lf 136353133691000) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250171) (lf 8707809033486695284744) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422773267) (lf 95668450885678) (lf 7453376421863937851452) (lf 3422773267)) (node (lf 103916399583387) (lf 138546787287064) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315726437) (lf 1135039055815114836) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 7305757406889440149516) (lf 3227907) (lf 3227907))) (node (node (lf 14698111115) (lf 13691846851) (lf 8707836095766389784658) (lf 14698111115)) (node (lf 12027736550504384708614) (lf 9298239962830412316700) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9298240007368016167116) (lf 972880879981101116) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3309875) (lf 828743702276407316) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 1098969576328888358) (lf 4630683653)) (node (lf 12349390984) (lf 918829991159250960) (lf 12349390984) (lf 12349390984)) (node (lf 981902380672499858) (lf 963872580610719802) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781975) (lf 6789203534629336137736) (lf 16577781975) (lf 16577781975))) (node (node (lf 112709673787531) (lf 89619862028304) (lf 7231970454783723536440) (lf 112709673787531)) (node (lf 16443220147) (lf 837769590141796376) (lf 16443220147) (lf 16443220147)) (node (lf 104576584825608357357895706) (lf 1135024767264325718) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719037) (lf 7231790286609372577804) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 46731190542357) (lf 100066497396790) (lf 8707836083671761879100) (lf 46731190542357)) (node (lf 4362575901) (lf 819740898383806492) (lf 4362575901) (lf 4362575901)) (node (lf 7986815079) (lf 882780300131205128) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 891789699013197836) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 113263389466702) (lf 1099008059235991656) (lf 86322065875085)) (node (lf 119310502109321) (lf 1135017068938100782) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194287) (lf 111057050501194) (lf 16175194287) (lf 16175194287)) (node (lf 3375425) (lf 882786897804951572) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 8707691958588081111082) (lf 4765048839)) (node (lf 499755) (lf 963849490866372624) (lf 499755) (lf 499755)) (node (lf 51133264076821) (lf 13690896448) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955258445950943288) (lf 828737104401334280) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301739535) (lf 13691805720) (lf 7748524324844804292664) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 1135009369000722456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846287667228) (lf 138552156323924) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 974959) (lf 7969741114352389636108) (lf 974959) (lf 974959))) (node (node (lf 14429642899) (lf 112163273785402) (lf 945863680062013508) (lf 14429642899)) (node (lf 11806208975238779568160) (lf 927827290380304412) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1621361844068098150) (lf 945832893937762316) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3522845) (lf 1098955282677727244) (lf 3522845) (lf 3522845))) (node (node (lf 778273) (lf 981897981551394894) (lf 778273) (lf 778273)) (node (lf 120410282221707) (lf 109963377115190) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990771) (lf 1099008059235991647) (lf 1990771) (lf 1990771)) (node (lf 3260743) (lf 972858889547218964) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3293523) (lf 7231952430489609371686) (lf 155655)) (node (lf 2214830097) (lf 1117024659922944112) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 9150512902146787754038) (lf 1695823) (lf 1695823)) (node (lf 68727597867109) (lf 6936642379230459625480) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13490004103) (lf 3391869) (lf 945849387216158762) (lf 13490004103)) (node (lf 131403384971431) (lf 1080943082922999824) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441649815) (lf 1135024762163740736) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615723) (lf 7748524298456525225992) (lf 8389615723) (lf 8389615723))) (node (node (lf 79724190736521) (lf 927831143905607708) (lf 9002983986652628320312) (lf 79724190736521)) (node (lf 16711622839) (lf 119860458373144) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 8855419053356566134862) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 9002812825677532119052) (lf 8658034753) (lf 8658034753))) (node (node (lf 1946378251) (lf 117658683621440) (lf 1098987168514932806) (lf 1946378251)) (node (lf 112713432342661) (lf 7896134290838605381660) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389501035) (lf 882798991828877354) (lf 8389501035) (lf 8389501035)) (node (lf 3440941) (lf 8707628896098669903892) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3342681) (lf 9002893904764476096550) (lf 1335443)) (node (lf 1324114368627269638) (lf 1116971880478343184) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 22549495824) (lf 1116994970222854202) (lf 22549495824) (lf 22549495824)) (node (lf 2023543) (lf 6567806576947399835656) (lf 2023543) (lf 2023543))) (node (node (lf 13624270987) (lf 89619861536784) (lf 9002857882564526833714) (lf 13624270987)) (node (lf 12282388627) (lf 927827290380009496) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248486494232) (lf 981897981886939214) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 68727329366109) (lf 9002983960264349253640) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013707411) (lf 112163273687086) (lf 891816087292264508) (lf 12013707411)) (node (lf 7010609527555859234970) (lf 1135024762163740696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 9298140915524447191126) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 846753701934104588) (lf 3350935) (lf 3350935))) (node (node (lf 51129237069845) (lf 13423370324) (lf 1098993765584699474) (lf 51129237069845)) (node (lf 127008023060679) (lf 9150404811357684154414) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135037413930598604) (lf 972885278027612228) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3473719) (lf 7305757411287486660628) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 6789203553321033809962) (lf 13221568645)) (node (lf 7181033515) (lf 918834389205827600) (lf 7181033515) (lf 7181033515)) (node (lf 51133264076883) (lf 9150566947541339553850) (lf 51133264076883) (lf 51133264076883)) (node (lf 2039929) (lf 7748434226463977652232) (lf 2039929) (lf 2039929))) (node (node (lf 112710479126669) (lf 1080953530431176720) (lf 846777891189915704) (lf 112710479126669)) (node (lf 16443187349) (lf 927841584031383576) (lf 16443187349) (lf 16443187349)) (node (lf 137453652033738) (lf 1117024662405972080) (lf 137453652033738) (lf 137453652033738)) (node (lf 9445872513900345131196) (lf 7969660049559096819724) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10182981044251920580612) (lf 927841589735833654) (lf 1098981670956793916) (lf 10182981044251920580612)) (node (lf 12685107357) (lf 8043600157037493141532) (lf 12685107357) (lf 12685107357)) (node (lf 16040911047) (lf 972852292678778888) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 909804097522712588) (lf 3326229) (lf 3326229))) (node (node (lf 103914654638229) (lf 117661435977814) (lf 103914654638229) (lf 103914654638229)) (node (lf 118760746303624) (lf 927837186387722286) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040911023) (lf 115455097012306) (lf 16040911023) (lf 16040911023)) (node (lf 3506497) (lf 891794096254402580) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 7453331375972059414570) (lf 13355786375)) (node (lf 499725) (lf 1134986279256588304) (lf 499725) (lf 499725)) (node (lf 64327672045637) (lf 136353133035584) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955257345633878072) (lf 7231970428395444469768) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9731956875) (lf 131952334995480) (lf 8707755016679445807160) (lf 9731956875)) (node (lf 100617327796375) (lf 5637668888) (lf 100617327796375) (lf 100617327796375)) (node (lf 17248755873) (lf 1135024767532761174) (lf 17248755873) (lf 17248755873)) (node (lf 2105595) (lf 9002758782482003574796) (lf 2105595) (lf 2105595))) (node (node (lf 963870385950048390) (lf 107214866645050) (lf 972885277826285636) (lf 963870385950048390)) (node (lf 11806492703664705568800) (lf 1134992876326354972) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 1062926485121916940) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 6789149498030877360148) (lf 3473695) (lf 3473695))) (node (node (lf 778267) (lf 117660831105108) (lf 778267) (lf 778267)) (node (lf 129207314768011) (lf 981884780365217846) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255332435) (lf 6567671468958578475016) (lf 8255332435) (lf 8255332435)) (node (lf 3195211) (lf 81370840530964) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 7305757421183091310630) (lf 1106053)) (node (lf 4362346513) (lf 702640708586242064) (lf 4362346513) (lf 4362346513)) (node (lf 113813078204559) (lf 1135007169977679926) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250681428) (lf 7748299118475156291592) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 900799099506311300) (lf 3506557) (lf 9002983978956046925866) (lf 900799099506311300)) (node (lf 1974447) (lf 8855401004873196158992) (lf 1974447) (lf 1974447)) (node (lf 1108004270019068102) (lf 1117024657037197376) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8255135803) (lf 9002902895471056437256) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731940489) (lf 981874339434151964) (lf 1062950674377801784) (lf 9731940489)) (node (lf 32439015923739) (lf 113255335444504) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 9298239990318203011150) (lf 1892515) (lf 1892515)) (node (lf 2105597) (lf 7453313345080875483148) (lf 2105597) (lf 2105597))) (node (node (lf 85232590957988797898440714) (lf 131952334995520) (lf 945866978596896842) (lf 85232590957988797898440714)) (node (lf 918844288368394372) (lf 9298086840443081441308) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13429788193594314408036) (lf 1062942977796333610) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408175) (lf 9002812830075578630164) (lf 3408175) (lf 3408175)))) (node (node (node (lf 872488965) (lf 3539291) (lf 909818390368567334) (lf 872488965)) (node (lf 15503581351) (lf 900805697044971536) (lf 15503581351) (lf 15503581351)) (node (lf 102158438020456222141603906) (lf 981894682412531770) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 7305676339897124077576) (lf 8121147447) (lf 8121147447))) (node (node (lf 7453250302387237781643) (lf 837759150552727568) (lf 9002902918560800620594) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 1134992876326060056) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711885001) (lf 117661166649428) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658288700) (lf 1062924286098735112) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013756563) (lf 107214061338670) (lf 909830484996472892) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 1117024657037197336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 958565) (lf 9150666044325327929434) (lf 958565) (lf 958565)) (node (lf 3293449) (lf 7305793435686459179020) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569877) (lf 119860190797914) (lf 118754235875416) (lf 51131384569877)) (node (lf 8486466157489772093634) (lf 95663149285422) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211047) (lf 1098986069003329604) (lf 7584211047) (lf 7584211047)) (node (lf 3277113) (lf 846758099980615700) (lf 3277113) (lf 3277113)))) (node (node (node (lf 882786900221427845) (lf 3228009) (lf 9002812842170206535722) (lf 882786900221427845)) (node (lf 129205167055019) (lf 9297978747454954586128) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995625029) (lf 113263120072768) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440295481) (lf 8707664918298619166728) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 918813498284261508) (lf 107212852920344) (lf 7305793459875714990136) (lf 918813498284261508)) (node (lf 134152768077972) (lf 1080963973643681816) (lf 134152768077972) (lf 134152768077972)) (node (lf 1126020317460381850) (lf 981897982155374670) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609204256956) (lf 9002677717688710758412) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10537312389) (lf 1116999922186387510) (lf 7453376426261984362564) (lf 10537312389)) (node (lf 138551150198940) (lf 918836589034422300) (lf 138551150198940) (lf 138551150198940)) (node (lf 15503777959) (lf 1098953083654496264) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 945832894541742092) (lf 3490073) (lf 3490073))) (node (node (lf 720662262378037388) (lf 136353133035587) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175256455500754599946) (lf 1080959575597416494) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856946281) (lf 118754235899992) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195205) (lf 909808495569223700) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 8707709972986590625834) (lf 13355901063)) (node (lf 1351139265865924620) (lf 981894679593959440) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 102762974726248130400632900) (lf 981897974504865856) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956283609) (lf 7969840191345168711688) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11745222795) (lf 138551552344088) (lf 909828285973217336) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 138546787123224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2097312) (lf 1117024662674407536) (lf 2097312) (lf 2097312)) (node (lf 2056439) (lf 7231889365801174908940) (lf 2056439) (lf 2056439))) (node (node (lf 31337759285257) (lf 1116994973108994106) (lf 107759119597636) (lf 31337759285257)) (node (lf 680003) (lf 963880281889751068) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 909808494965243924) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 7748380189865518874644) (lf 3195173) (lf 3195173))) (node (node (lf 1319067) (lf 131948912214083) (lf 1319067) (lf 1319067)) (node (lf 8634058123378647646346) (lf 112163609296950) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846332147) (lf 7305541231908302716936) (lf 16846332147) (lf 16846332147)) (node (lf 3342667) (lf 1098959680724336660) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 8707709970787567370278) (lf 1597573)) (node (lf 1368227) (lf 79169132363792) (lf 1368227) (lf 1368227)) (node (lf 130855776895118) (lf 9150666024534118629430) (lf 130855776895118) (lf 130855776895118)) (node (lf 139104933028083) (lf 8707529810309797806088) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033287691) (lf 3408255) (lf 1062942977796407338) (lf 5033287691)) (node (lf 1466419) (lf 9150566924451595370512) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 13691846740) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980598971) (lf 8707773004689676255240) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 1134996726765027356) (lf 882808887232200764) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 1117005965339246616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 1135024762163740756) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 828739304229896204) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 138549404860480) (lf 1062960569982451786) (lf 14698127515)) (node (lf 1630279) (lf 1134992876326518812) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 972878680957845560) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522863) (lf 7453313349478921994260) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 8707836071577133973542) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 8043483056850111528976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 112162668970042) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 765686709618032648) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946296333) (lf 109964250185744) (lf 9002983983354093436978) (lf 1946296333)) (node (lf 12685090995) (lf 112161863352344) (lf 12685090995) (lf 12685090995)) (node (lf 67626072694859) (lf 138551887888468) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245805) (lf 6272559594774731063308) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1220629) (lf 1116988376039227438) (lf 945859282820808764) (lf 1220629)) (node (lf 68723839311931) (lf 918829991964557340) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 129755190755423) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 882782499758440460) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280084) (lf 138551888207996) (lf 9003074076237361938520) (lf 85837127663781805736280084)) (node (lf 8486466157489704943750) (lf 109962840408110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 1062958370959122502) (lf 7449731119) (lf 7449731119)) (node (lf 3473723) (lf 7305793440084505690132) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617319431) (lf 3195245) (lf 7748461266753439596586) (lf 2617319431)) (node (lf 1053944579064422562) (lf 9297996761853464100880) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 46734814781461) (lf 131954818023488) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528305946681) (lf 7305739390291907379208) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1171471) (lf 10939269144) (lf 882806688208945208) (lf 1171471)) (node (lf 31339772796967) (lf 109963645501464) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 117661435084884) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 7231871351402665394188) (lf 1056863) (lf 1056863))) (node (node (lf 3691192343) (lf 107214866481210) (lf 7748542345840383574084) (lf 3691192343)) (node (lf 516143) (lf 9150422815860589019164) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 860290892316508172) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 8707836057283482812428) (lf 3391773) (lf 3391773))) (node (node (lf 846764701413179532) (lf 113260637093966) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 120410416455883) (lf 9298140893534214635566) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132323242088) (lf 129749620613212) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342661) (lf 945837291782946836) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13745036271623) (lf 3375481) (lf 8707746001783609655338) (lf 13745036271623)) (node (lf 11142328850567594852366) (lf 927853683088670736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 117653516222528) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284696) (lf 9002857859474782650376) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13892968591) (lf 89620667170844) (lf 7969939296925250109496) (lf 13892968591)) (node (lf 1515577) (lf 117661166649368) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 981897974504915022) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 765688908641288204) (lf 2023615) (lf 2023615))) (node (node (lf 48932092846089) (lf 13422321728) (lf 1098986069003403332) (lf 48932092846089)) (node (lf 1728707) (lf 1135017067730141212) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 1062930883168428052) (lf 16040943819) (lf 16040943819)) (node (lf 3326245) (lf 8707610881700160389140) (lf 3326245) (lf 3326245))) (node (node (lf 1269911) (lf 981902379597906006) (lf 1269911) (lf 1269911)) (node (lf 130305886871693) (lf 1080973873946427446) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880243) (lf 630578720796672008) (lf 16577880243) (lf 16577880243)) (node (lf 3244369) (lf 6936741474914936373286) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3195219) (lf 7231925408891845099558) (lf 155653)) (node (lf 855771900466610318) (lf 1117012565295038554) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 129756131049612) (lf 1117004869988712502) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007157) (lf 6272559592575707807752) (lf 2007157) (lf 2007157))) (node (node (lf 1188963496839159812) (lf 3187075) (lf 9002902914162754109482) (lf 1188963496839159812)) (node (lf 11745419407) (lf 7896134284241535614992) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415315) (lf 981902372551442496) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410180837560) (lf 8707745983091911983112) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1140973577) (lf 112161126055964) (lf 972878680756518968) (lf 1140973577)) (node (lf 1405189058262908952) (lf 113263388508184) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1925349) (lf 8855401038958056620110) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 6936777489418304241676) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054252200188107194376) (lf 113262784528448) (lf 9002983994349209714758) (lf 84628054252200188107194376)) (node (lf 11953940565910645915652) (lf 1117004868243882012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9224444023324234301610) (lf 801734198536060970) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 7969759133148945661972) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3227993) (lf 882796792604295206) (lf 1204363)) (node (lf 30239724199943) (lf 963849490866044944) (lf 30239724199943) (lf 30239724199943)) (node (lf 22549217296) (lf 102260219052090) (lf 22549217296) (lf 22549217296)) (node (lf 16712114405) (lf 747672311108517896) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476770955) (lf 89619861889040) (lf 9002839868166017318962) (lf 11476770955)) (node (lf 1378164161762451474) (lf 85766202163224) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 66526426865689) (lf 138552156946556) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846119099) (lf 9002956938666584981512) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 107214061174830) (lf 7748524327043827548220) (lf 5570453523)) (node (lf 138001394393259) (lf 981902372551442456) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852597349) (lf 1135043453861691476) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 7453331359479384997900) (lf 3285391) (lf 3285391))) (node (node (lf 14698373275) (lf 113263120769102) (lf 9002984000946279481426) (lf 14698373275)) (node (lf 118211393167559) (lf 9298275991627431346204) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399416036) (lf 891820484734795844) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3326259) (lf 8707691946493453205524) (lf 3326259) (lf 3326259)))) (node (node (node (lf 565253) (lf 3162467) (lf 1062940778773151782) (lf 565253)) (node (lf 1400875) (lf 783705505637187600) (lf 1400875) (lf 1400875)) (node (lf 1089988771729391762) (lf 1080966172667183162) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781943) (lf 7231925392399170682888) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479093899) (lf 107212048072720) (lf 7305757431078695960632) (lf 112710479093899)) (node (lf 16443138197) (lf 100059853537304) (lf 16443138197) (lf 16443138197)) (node (lf 138003407855819) (lf 1080983770759037018) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653501) (lf 7305577262904345001996) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 46731190509573) (lf 107214598045750) (lf 9002983988851651575868) (lf 46731190509573)) (node (lf 8389140541) (lf 900819991501651996) (lf 8389140541) (lf 8389140541)) (node (lf 7047274567) (lf 891787499385962504) (lf 7047274567) (lf 7047274567)) (node (lf 3195157) (lf 8707754992490189996044) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186389) (lf 13691543636) (lf 103914386186389) (lf 103914386186389)) (node (lf 118760746303684) (lf 927853685101936686) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943823) (lf 111057654505546) (lf 16040943823) (lf 16040943823)) (node (lf 3408193) (lf 8707745989688981749780) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9002839863767970807850) (lf 9597689991)) (node (lf 352269) (lf 981863889644290064) (lf 352269) (lf 352269)) (node (lf 64327403610181) (lf 117661435084864) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950812216) (lf 828737105206640648) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3154239499) (lf 113260637044760) (lf 7969885253729721565240) (lf 3154239499)) (node (lf 93696104730989123407757334) (lf 13422297112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 981902380201885782) (lf 778331) (lf 778331)) (node (lf 974943) (lf 747674510131773452) (lf 974943) (lf 974943))) (node (node (lf 12282159239) (lf 927843788759089210) (lf 945863680867319876) (lf 12282159239)) (node (lf 11806492703664705601592) (lf 85767544635420) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1621361844068098148) (lf 972854491702034444) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359007) (lf 1062926485121990668) (lf 3359007) (lf 3359007))) (node (node (lf 221207) (lf 1117005968225271886) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 112162400370742) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 5460866824533992112136) (lf 7852679251) (lf 7852679251)) (node (lf 3293511) (lf 972858890352525332) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548871) (lf 3342675) (lf 7969822193439333613606) (lf 548871)) (node (lf 4362346525) (lf 1135039058432458864) (lf 4362346525) (lf 4362346525)) (node (lf 5302214727) (lf 963870381587464246) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867093) (lf 7231790284410349322248) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731907717) (lf 3416479) (lf 8707809052178392956970) (lf 9731907717)) (node (lf 131403384971407) (lf 1116971880478834704) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415255) (lf 1080983764853276736) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389615707) (lf 891787499184635912) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956877) (lf 89620667334684) (lf 101162049830968) (lf 9731956877)) (node (lf 16711622839) (lf 131955086458904) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 9150566958536455831630) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 6936804511016068513804) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959660571) (lf 117660831105088) (lf 1062958370959196230) (lf 3959660571)) (node (lf 125907571875973) (lf 8043708243428550230044) (lf 125907571875973) (lf 125907571875973)) (node (lf 68727060930661) (lf 972870984376451114) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457325) (lf 9002776801278559600660) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3359067) (lf 891803991859052582) (lf 1597587)) (node (lf 1324114369164140550) (lf 1134986279256260624) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1728595) (lf 1135009369000771642) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 6789167505832317108232) (lf 8121147507) (lf 8121147507))) (node (node (lf 11476885643) (lf 734172510832263184) (lf 882803390479368242) (lf 11476885643)) (node (lf 16308953267) (lf 85767544340504) (lf 16308953267) (lf 16308953267)) (node (lf 14564384969) (lf 1080977173689270350) (lf 14564384969) (lf 14564384969)) (node (lf 68727329235005) (lf 74773770764296) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161191059) (lf 927837191689322542) (lf 8707755018878469062716) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 1080983764853276696) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 9150666042126304673878) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 846753702739410956) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 117661167542358) (lf 1062964968028962898) (lf 18143888187405)) (node (lf 118210990497927) (lf 837765193840148526) (lf 118210990497927) (lf 118210990497927)) (node (lf 1135039063399366860) (lf 107758515617860) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3506487) (lf 7453331363877431509012) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 6936777505910978658346) (lf 10000375941)) (node (lf 7181131819) (lf 819734302656217104) (lf 7181131819) (lf 7181131819)) (node (lf 48933972369477) (lf 9298239979323086733370) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528440393833) (lf 7969795155348894924808) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 112710479093893) (lf 1116982327450206224) (lf 846777891995222072) (lf 112710479093893)) (node (lf 16443220117) (lf 100061195714584) (lf 16443220117) (lf 16443220117)) (node (lf 120410617757850) (lf 1135039060915486832) (lf 120410617757850) (lf 120410617757850)) (node (lf 1153060609606975676) (lf 666609716838957068) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10182981046450943836164) (lf 100066497560630) (lf 1062952873401057340) (lf 10182981046450943836164)) (node (lf 16980091067) (lf 9150404801462079504412) (lf 16980091067) (lf 16980091067)) (node (lf 16040911015) (lf 74772965220360) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 9002920912068589207564) (lf 3375385) (lf 3375385))) (node (node (lf 103914654638221) (lf 119860459233370) (lf 103914654638221) (lf 103914654638221)) (node (lf 118760746287240) (lf 9150512897748741242926) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040714415) (lf 1062964968028889170) (lf 16040714415) (lf 16040714415)) (node (lf 3522881) (lf 8707754996888236507156) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 7969840210036866383914) (lf 11208351879)) (node (lf 892989) (lf 112163608985616) (lf 892989) (lf 892989)) (node (lf 51132995510293) (lf 138552156323904) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554777) (lf 7305757404690416893960) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731956871) (lf 131948912074776) (lf 9002902921859335503928) (lf 9731956871)) (node (lf 135801968418983) (lf 117653516058648) (lf 135801968418983) (lf 135801968418983)) (node (lf 2097368) (lf 1080983771027472474) (lf 2097368) (lf 2097368)) (node (lf 2105591) (lf 6567806579146423091212) (lf 2105591) (lf 2105591))) (node (node (lf 13745439023113) (lf 981886984287633466) (lf 972885278631592004) (lf 13745439023113)) (node (lf 565315) (lf 112163609083932) (lf 565315) (lf 565315)) (node (lf 7449960523) (lf 1098955282677751820) (lf 7449960523) (lf 7449960523)) (node (lf 3490079) (lf 6936723450620822208532) (lf 3490079) (lf 3490079))) (node (node (lf 188431) (lf 119857706909780) (lf 188431) (lf 188431)) (node (lf 8634058124478226456770) (lf 1080963973643763766) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255332403) (lf 6789032397843495747592) (lf 8255332403) (lf 8255332403)) (node (lf 3244363) (lf 1062930883168403476) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 7969840207837843128358) (lf 1138821)) (node (lf 10805813393) (lf 783705503086870544) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717199) (lf 8855401025763917086774) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724918087124272316500) (lf 7969660047360073564168) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1138699) (lf 3539325) (lf 93465468436522) (lf 1138699)) (node (lf 16174669969) (lf 9150548910053085855760) (lf 16174669969) (lf 16174669969)) (node (lf 972895731106496662) (lf 1135039055815114816) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980599027) (lf 7748542312855034740744) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805715085) (lf 981891931620196380) (lf 1098979471933636664) (lf 10805715085)) (node (lf 94902964506261946789871642) (lf 963883575726948376) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990891) (lf 9298276019115222040654) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 7748461250260765179916) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361555) (lf 131954482479168) (lf 9002956974950468698186) (lf 10537361555)) (node (lf 8412634141899923931268) (lf 963856087936303132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091627) (lf 1062947375842844722) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440943) (lf 6936804515414115024916) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1409359877) (lf 3178845) (lf 909818391173873702) (lf 1409359877)) (node (lf 12282290311) (lf 918820095554453520) (lf 12282290311) (lf 12282290311)) (node (lf 102158438002440724053245970) (lf 1080973874214862906) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 7453250292487068925960) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 89619861864464) (lf 909824988243640370) (lf 1155085)) (node (lf 133603213631667) (lf 819750793317302296) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354006221000) (lf 119860189937748) (lf 136354006221000) (lf 136354006221000)) (node (lf 114852675792889672121417788) (lf 1098953083654569992) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161240211) (lf 963865988708352046) (lf 909830485801779260) (lf 14161240211)) (node (lf 1548349) (lf 1135039055815114776) (lf 1548349) (lf 1548349)) (node (lf 827461) (lf 9298276025712291807322) (lf 827461) (lf 827461)) (node (lf 3326217) (lf 7748515293456293724172) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569869) (lf 131954818441328) (lf 1098997064119582808) (lf 51131384569869)) (node (lf 7896134315035445444742) (lf 1116988373153087534) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211023) (lf 909835982755938374) (lf 7584211023) (lf 7584211023)) (node (lf 3359035) (lf 846758100785922068) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3260777) (lf 6936804527508742930474) (lf 1105927)) (node (lf 129204361715851) (lf 837748699823554576) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327672045651) (lf 13422460992) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621122617) (lf 9002812823478508863496) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 918820095555379338) (lf 95668450738200) (lf 7453367412465659838520) (lf 918820095555379338)) (node (lf 134153036513428) (lf 1116992771199516696) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725718605909) (lf 1080977173957705806) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 6272640659568023879692) (lf 1056891) (lf 1056891))) (node (node (lf 85771907383428) (lf 1135007172595253302) (lf 891820484533469252) (lf 85771907383428)) (node (lf 532543) (lf 7600896313666168111132) (lf 532543) (lf 532543)) (node (lf 1108016365720617126) (lf 666609717040283660) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522841) (lf 8707809035685718540300) (lf 3522841) (lf 3522841))) (node (node (lf 846764701413228692) (lf 136353133650040) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12175328513094792527882) (lf 1116988373153251374) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211049) (lf 1062968266563772504) (lf 7584211049) (lf 7584211049)) (node (lf 3227973) (lf 8707773011286746021908) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 3309941) (lf 9002857878166480322602) (lf 13356032135)) (node (lf 1433647) (lf 1080973871396290576) (lf 1433647) (lf 1433647)) (node (lf 102762089264516544363790356) (lf 1080977167783411776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303956283577) (lf 846751502910849032) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892706443) (lf 783715955829489692) (lf 909828286778523704) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 13691846680) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17181638816) (lf 1135039061183922288) (lf 17181638816) (lf 17181638816)) (node (lf 2056431) (lf 7305676342096147333132) (lf 2056431) (lf 2056431))) (node (node (lf 48929945329673) (lf 1135009371618508858) (lf 1062957271447470148) (lf 48929945329673)) (node (lf 1614019) (lf 981894680399265820) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 972858889748545556) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 7969741118750436147220) (lf 3227941) (lf 3227941))) (node (node (lf 1319063) (lf 131954482479188) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 927851486615552054) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 7453115184498247565320) (lf 16443662547) (lf 16443662547)) (node (lf 3490127) (lf 9003074038853966594068) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 9002857875967457067046) (lf 1138823)) (node (lf 1400995) (lf 109960826650640) (lf 1400995) (lf 1400995)) (node (lf 130855776862350) (lf 9298276005921082507318) (lf 130855776862350) (lf 130855776862350)) (node (lf 16712114419) (lf 9002677715489687502856) (lf 16712114419) (lf 16712114419))) (node (node (lf 2885902347) (lf 3441023) (lf 1098971775352242218) (lf 2885902347)) (node (lf 32439284424723) (lf 9298140877041540218896) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777753) (lf 117661436018774) (lf 1777753) (lf 1777753)) (node (lf 16846315739) (lf 9002920909869565952008) (lf 16846315739) (lf 16846315739))) (node (node (lf 1812111379) (lf 1135014318951071772) (lf 882808888037507132) (lf 1812111379)) (node (lf 103916399648939) (lf 1135020364117164056) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 1080983764853276756) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 8707691942095406694412) (lf 3187075) (lf 3187075))) (node (node (lf 12550627475) (lf 138551552344128) (lf 1098989367538286666) (lf 12550627475)) (node (lf 47834057990151) (lf 8043744272225569259548) (lf 47834057990151) (lf 47834057990151)) (node (lf 132507057823949) (lf 1062950674377728056) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162419) (lf 7748461254658811691028) (lf 3162419) (lf 3162419)))) (node (node (node (lf 106501) (lf 3293533) (lf 9002983976757023670310) (lf 106501)) (node (lf 1515687) (lf 9150287701274697891856) (lf 1515687) (lf 1515687)) (node (lf 120410953375891) (lf 1117004870257147962) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 765686710423339016) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946263557) (lf 112161125957648) (lf 1062947375842918450) (lf 1946263557)) (node (lf 12416606357) (lf 95663149137944) (lf 12416606357) (lf 12416606357)) (node (lf 67626072694811) (lf 981902379933450326) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245757) (lf 6567707499954620760076) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15944596496403) (lf 1135002774548742190) (lf 8707809062073997606972) (lf 15944596496403)) (node (lf 4094124061) (lf 783712102706954268) (lf 4094124061) (lf 4094124061)) (node (lf 134156258156740) (lf 134153237332063) (lf 134156258156740) (lf 134156258156740)) (node (lf 3408145) (lf 8707745985290935238668) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736280076) (lf 138551887888451) (lf 129749620686940) (lf 85837127663781805736280076)) (node (lf 119310502125765) (lf 981894681607225390) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194347) (lf 1098987168514957382) (lf 16175194347) (lf 16175194347)) (node (lf 3506491) (lf 7748515297854340235284) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 7969822195638356869162) (lf 4764803079)) (node (lf 1053937981793255562) (lf 109960826978320) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327135158293) (lf 136352864600128) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621024313) (lf 7453313342881852227592) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1140973579) (lf 13086752792) (lf 882806689014251576) (lf 1140973579)) (node (lf 31339772796951) (lf 112162668757016) (lf 31339772796951) (lf 31339772796951)) (node (lf 1567320846287716436) (lf 119860458373204) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1007735) (lf 7305658327697637818380) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 109963646361658) (lf 909834883042984004) (lf 5838675991)) (node (lf 1564859) (lf 9297996768450533867548) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 882782499154460684) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440925) (lf 9002983962463372509196) (lf 3440925) (lf 3440925))) (node (node (lf 270363) (lf 113262784577614) (lf 270363) (lf 270363)) (node (lf 129206509478091) (lf 837769590544482358) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194349) (lf 134148203995228) (lf 16175194349) (lf 16175194349)) (node (lf 3162439) (lf 945837292588253204) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13745036271621) (lf 3424633) (lf 9002893906963499352106) (lf 13745036271621)) (node (lf 11142328850567594819598) (lf 112159850397712) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103366625961301253300994070) (lf 119852807913536) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410315284664) (lf 7453367386077380771848) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7600842263877932630150) (lf 107212853215260) (lf 945857082992246840) (lf 7600842263877932630150)) (node (lf 35737953558553) (lf 119860189937688) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 1080977167783460942) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 765688909446594572) (lf 1958079) (lf 1958079))) (node (node (lf 84628054144109948558278664) (lf 13423370304) (lf 9003074065242245660740) (lf 84628054144109948558278664)) (node (lf 1613893) (lf 927853683893977116) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 1098959680724262932) (lf 16040943787) (lf 16040943787)) (node (lf 3162407) (lf 9002758786880050085908) (lf 3162407) (lf 3162407))) (node (node (lf 1269903) (lf 1080981569252753494) (lf 1269903) (lf 1269903)) (node (lf 130305886822541) (lf 1117002670965456950) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315731) (lf 630578721601978376) (lf 16846315731) (lf 16846315731)) (node (lf 3260753) (lf 7231889380094826070054) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 548869) (lf 3227987) (lf 9002812839971183280166) (lf 548869)) (node (lf 1318945) (lf 1135026963804553306) (lf 1318945) (lf 1318945)) (node (lf 1062962225558880396) (lf 1135019268498227254) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727597867123) (lf 6567707497755597504520) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731907719) (lf 3219847) (lf 909820589391822890) (lf 9731907719)) (node (lf 16040452263) (lf 963849490866536464) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 1080981565829988416) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 9002893888271801679880) (lf 2056315) (lf 2056315))) (node (node (lf 1140957193) (lf 112160655564828) (lf 972878681561825336) (lf 1140957193)) (node (lf 1405189058732695576) (lf 13690896408) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1990885) (lf 9150548944137946316878) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 7231925394598193938444) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269787) (lf 10939433024) (lf 108858631225414) (lf 1269787)) (node (lf 11953940565910645915652) (lf 1135019266753396764) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 828755796300333098) (lf 1941613) (lf 1941613)) (node (lf 3375405) (lf 765693306687799316) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3277145) (lf 882796793409601574) (lf 1335435)) (node (lf 56628540203047) (lf 981863889643962384) (lf 56628540203047) (lf 56628540203047)) (node (lf 184725470298128) (lf 981886979388473402) (lf 184725470298128) (lf 184725470298128)) (node (lf 16980549861) (lf 8707610875103090622472) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624254603) (lf 95668450910254) (lf 846774593460338738) (lf 13624254603)) (node (lf 1378164162030886930) (lf 109961631989784) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1549304248486510676) (lf 113263120121934) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2072701) (lf 972852292477452296) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 109964250431534) (lf 7969885255928744820796) (lf 10134659219)) (node (lf 102816351084699) (lf 1080981565829988376) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 8855419057754612645974) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 7748479264659274694668) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 113263120072771) (lf 115455700992082) (lf 1286173)) (node (lf 127007486189767) (lf 819750793988456494) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080994218402152652) (lf 909834883244310596) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3359031) (lf 9002839851673342902292) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3195235) (lf 1098969576328986662) (lf 9463472261)) (node (lf 3959808043) (lf 819734301314039824) (lf 3959808043) (lf 3959808043)) (node (lf 1089990970752647314) (lf 1135009369000935482) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577650871) (lf 7305712368694143107080) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321394720901) (lf 963859940119330832) (lf 7453331383668640809016) (lf 86321394720901)) (node (lf 12685090965) (lf 109963377033240) (lf 12685090965) (lf 12685090965)) (node (lf 120410684874907) (lf 1117012567778066522) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527037) (lf 7453151215494289850380) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10182728842672787832836) (lf 109964250497078) (lf 103361073086524) (lf 10182728842672787832836)) (node (lf 68723839311901) (lf 918834390011133980) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 909801897895477256) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 9002902897670079692812) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186381) (lf 13690896451) (lf 103914386186381) (lf 103914386186381)) (node (lf 110514207752328) (lf 112161863663662) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943791) (lf 1062960569982378058) (lf 16040943791) (lf 16040943791)) (node (lf 3440961) (lf 9002893894868871446548) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 3441009) (lf 7231970447087142141994) (lf 10134560903)) (node (lf 892971) (lf 1080943082922835984) (lf 892971) (lf 892971)) (node (lf 48933972254741) (lf 119860458373184) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643491687329514818043960) (lf 8707691939896383438856) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3154239495) (lf 13086916632) (lf 891813887463702584) (lf 3154239495)) (node (lf 93696104730988573316399126) (lf 13690732568) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778327) (lf 1080981572004216918) (lf 778327) (lf 778327)) (node (lf 909407) (lf 747674510937079820) (lf 909407) (lf 909407))) (node (node (lf 14429642887) (lf 927848738104918074) (lf 8707809066472044118084) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 1080949679992602652) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 76972190040076) (lf 1925227) (lf 1925227)) (node (lf 3408159) (lf 1098955282677825548) (lf 3408159) (lf 3408159))) (node (node (lf 221199) (lf 1135020366734786638) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 927841584031465526) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679219) (lf 6124949611188743929864) (lf 7852679219) (lf 7852679219)) (node (lf 3342663) (lf 8707836061681529323540) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3391829) (lf 8707691956389057855526) (lf 155659)) (node (lf 2214797329) (lf 1135039060579942512) (lf 2214797329) (lf 2214797329)) (node (lf 100949364644899552838074382) (lf 1080963973643927606) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 112434676557187077582389332) (lf 7305577260705321746440) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13490004101) (lf 3441021) (lf 972870984980430890) (lf 13490004101)) (node (lf 8781505959233624260750) (lf 1134986279256752144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 1117012562409111616) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 891787499989942280) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956873) (lf 107212853379100) (lf 1062950674377703480) (lf 9731956873)) (node (lf 2039993) (lf 136353133035544) (lf 2039993) (lf 2039993)) (node (lf 1990887) (lf 9298140911126400680014) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 7231952416195958210572) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107144219) (lf 119857706909760) (lf 1098987168515031110) (lf 6107144219)) (node (lf 125907840311429) (lf 8855364982673246896156) (lf 125907840311429) (lf 125907840311429)) (node (lf 8389533805) (lf 93464864456746) (lf 8389533805) (lf 8389533805)) (node (lf 3522861) (lf 801722104512135188) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 8707755006783841157158) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 6862891436130552741904) (lf 12282355879) (lf 12282355879)) (node (lf 50033618231379) (lf 927851486883987514) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147495) (lf 6936741458422261956616) (lf 8121147495) (lf 8121147495))) (node (node (lf 13624369291) (lf 783715955024183312) (lf 8707746006181656166450) (lf 13624369291)) (node (lf 12550824083) (lf 1080949679992307736) (lf 12550824083) (lf 12550824083)) (node (lf 16711885015) (lf 1117005970708299854) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419804) (lf 1062924286098636808) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013723795) (lf 95668451049518) (lf 9002902924058358759484) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 1117012562409111576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 893029) (lf 9298239994716249522262) (lf 893029) (lf 893029)) (node (lf 3211529) (lf 8707709956493916209164) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 119860190535770) (lf 1098993765584797778) (lf 33537050976269)) (node (lf 127008023109831) (lf 109962840244270) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 107759119622212) (lf 1957999) (lf 1957999)) (node (lf 3522871) (lf 7748479269057321205780) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 801734199140040746) (lf 13221601413)) (node (lf 10994736881380318601226) (lf 7896026197850478526480) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 64327403610195) (lf 9298276008120105762874) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440393785) (lf 801715506637062152) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 702640716170477700) (lf 1134996725959720976) (lf 8707709980683172020280) (lf 702640716170477700)) (node (lf 103366442500244) (lf 963870381587218456) (lf 103366442500244) (lf 103366442500244)) (node (lf 137453652033690) (lf 1135043458961997944) (lf 137453652033690) (lf 137453652033690)) (node (lf 1153060609606910140) (lf 666609717644263436) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10182981046451145187332) (lf 107214598209590) (lf 1098981670956892220) (lf 10182981046451145187332)) (node (lf 139100906021021) (lf 837755296893321244) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781959) (lf 74773166784520) (lf 16577781959) (lf 16577781959)) (node (lf 3408153) (lf 7969939272735994298380) (lf 3408153) (lf 3408153))) (node (node (lf 103914386137229) (lf 131955086876784) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663051) (lf 963865983540953134) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 1098993765584724050) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3547567) (lf 9002902902068126203924) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 846770194608521258) (lf 13355835527)) (node (lf 892941) (lf 927851484065415184) (lf 892941) (lf 892941)) (node (lf 64327672045589) (lf 113255335444544) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554745) (lf 7453331357280361742344) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745239183) (lf 136352529055768) (lf 7748542339243313807416) (lf 11745239183)) (node (lf 135801968320663) (lf 119852807749656) (lf 135801968320663) (lf 135801968320663)) (node (lf 1769632) (lf 1117012568046501978) (lf 1769632) (lf 1769632)) (node (lf 2105583) (lf 6789167508031340363788) (lf 2105583) (lf 2105583))) (node (node (lf 31337759301653) (lf 981891933633462330) (lf 8707836088069808390212) (lf 31337759301653)) (node (lf 581699) (lf 927851484870721564) (lf 581699) (lf 581699)) (node (lf 8255266891) (lf 882786897200971796) (lf 8255266891) (lf 8255266891)) (node (lf 3522847) (lf 7231871355800711905300) (lf 3522847) (lf 3522847))) (node (node (lf 778263) (lf 119859854393428) (lf 778263) (lf 778263)) (node (lf 8043708269824413548682) (lf 1116992771199598646) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7718199347) (lf 6936606350433440595976) (lf 7718199347) (lf 7718199347)) (node (lf 3260747) (lf 1098959680724238356) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 846767995585265702) (lf 1204357)) (node (lf 1319069) (lf 819734300642705424) (lf 1319069) (lf 1319069)) (node (lf 130855776895174) (lf 9298122883533751631926) (lf 130855776895174) (lf 130855776895174)) (node (lf 13724936101522781798484) (lf 666607517815701512) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2885787659) (lf 3359103) (lf 1062942977796309034) (lf 2885787659)) (node (lf 1974417) (lf 9298122862643030704144) (lf 1974417) (lf 1974417)) (node (lf 1108004270019068054) (lf 1135043453861691456) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980599019) (lf 909801897694150664) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805715081) (lf 1080953531236483100) (lf 9003074058645175894072) (lf 10805715081)) (node (lf 94905178124558541550665770) (lf 981897974504865816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925315) (lf 981902372551442516) (lf 1925315) (lf 1925315)) (node (lf 2105593) (lf 7969822179145682452492) (lf 2105593) (lf 2105593))) (node (node (lf 10537361547) (lf 136350381572160) (lf 111057654480970) (lf 10537361547)) (node (lf 1026930679425286276) (lf 1080949679992766492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507057873101) (lf 1098983324385181746) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457327) (lf 7231952420594004721684) (lf 3457327) (lf 3457327)))) (node (node (node (lf 73733) (lf 3195229) (lf 9002956955159259398182) (lf 73733)) (node (lf 15503646887) (lf 702640712344371216) (lf 15503646887) (lf 15503646887)) (node (lf 102158438020455122562727954) (lf 1117002671233892410) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 7748398197666958622728) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140957195) (lf 107212047908880) (lf 9002920932959310135346) (lf 1140957195)) (node (lf 133603213598867) (lf 95661806960664) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 131954818023508) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 9003074032256896827400) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161436819) (lf 981880387217866798) (lf 8707773033276978577468) (lf 14161436819)) (node (lf 4362575931) (lf 1135043453861691416) (lf 4362575931) (lf 4362575931)) (node (lf 16443613413) (lf 9298276037806919712880) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 7969876222341210996748) (lf 3244301) (lf 3244301))) (node (node (lf 85835946946058649289785356) (lf 131954818023491) (lf 1062968266563846232) (lf 85835946946058649289785356)) (node (lf 8486430125394151096454) (lf 112163609231406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584210991) (lf 972886377539240006) (lf 7584210991) (lf 7584210991)) (node (lf 3391803) (lf 8707709960891962720276) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 7231952432688632627242) (lf 1006706695)) (node (lf 129205167022219) (lf 900822189719633936) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132995624981) (lf 117661166649408) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306077785) (lf 6936804508817045258248) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 918820095354028164) (lf 107214597963800) (lf 7748515317645549535288) (lf 918820095354028164)) (node (lf 134153036562580) (lf 1135007169977434136) (lf 134153036562580) (lf 134153036562580)) (node (lf 51133398294557) (lf 1117005970976735310) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056887) (lf 6789149493632830849036) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 1135014320695902262) (lf 8707755023276515573828) (lf 1237015)) (node (lf 516155) (lf 837755298235498524) (lf 516155) (lf 516155)) (node (lf 66528037642343) (lf 747674510333100044) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244315) (lf 9002956940865608237068) (lf 3244315) (lf 3244315))) (node (node (lf 846764701413228684) (lf 138552156323907) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12175328519691862294538) (lf 1135002771931168814) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584194665) (lf 1098997064119607384) (lf 7584194665) (lf 7584194665)) (node (lf 3260741) (lf 9002920916466635718676) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 3342709) (lf 882798991627550762) (lf 7305658333200028598407)) (node (lf 11142112669538808283150) (lf 1117002668415320080) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762974726248130400632852) (lf 1117005965339246656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641107641) (lf 846751503716155400) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11745222791) (lf 878301993364799516) (lf 8707773031077955321912) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 113263120072728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 1135043459230433400) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 7748398199865981878284) (lf 2056383) (lf 2056383))) (node (node (lf 48932092846101) (lf 1135014320964337722) (lf 1098986069003305028) (lf 48932092846101)) (node (lf 1630403) (lf 1080973872201596956) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 81370236551188) (lf 15906726091) (lf 15906726091)) (node (lf 3260709) (lf 747678908178284564) (lf 3260709) (lf 3260709))) (node (node (lf 1319055) (lf 138549404860500) (lf 1319055) (lf 1319055)) (node (lf 130305886871749) (lf 109963377279030) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662515) (lf 7748263089678137262088) (lf 16443662515) (lf 16443662515)) (node (lf 3178833) (lf 6567806593440074252326) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 7305793449980110340134) (lf 1204359)) (node (lf 1466531) (lf 112159849906192) (lf 1466531) (lf 1466531)) (node (lf 1071970524325265550) (lf 109963645550650) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980549875) (lf 6936723444023752441864) (lf 16980549875) (lf 16980549875))) (node (node (lf 5033517067) (lf 3473791) (lf 9003074050948594499626) (lf 5033517067)) (node (lf 63225878470707) (lf 9298275985030361579536) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526426882133) (lf 119860459274330) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315707) (lf 945830694713180168) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 837765199141748782) (lf 8707746011679214305340) (lf 3422724115)) (node (lf 103916399648923) (lf 131948912214040) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 1117012562409111636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 9002839847275296391180) (lf 3195139) (lf 3195139))) (node (node (lf 14698111123) (lf 13691846819) (lf 9003074068540780544074) (lf 14698111123)) (node (lf 12027736550504854511682) (lf 9298122869240100470812) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091597) (lf 1098979471933562936) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195187) (lf 7969822183543728963604) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630618117) (lf 3342685) (lf 91266445180966) (lf 4630618117)) (node (lf 1368201) (lf 9297861653864642740240) (lf 1368201) (lf 1368201)) (node (lf 133605092909203) (lf 1135019268766662714) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 8707628889501600137224) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887580933094851559428) (lf 112163273441296) (lf 1098976173398753330) (lf 9887580933094851559428)) (node (lf 16443187379) (lf 1116988373152940056) (lf 16443187379) (lf 16443187379)) (node (lf 67626072629275) (lf 1080981571735781462) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067180221) (lf 6789068428839538032652) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 46731190509587) (lf 1135014320159031342) (lf 9002956967253887303740) (lf 46731190509587)) (node (lf 8389107771) (lf 8043564128240474112028) (lf 8389107771) (lf 8389107771)) (node (lf 1892455) (lf 630578720997998600) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 9002893890470824935436) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663780156267462668) (lf 138551888470140) (lf 134148204068956) (lf 85837127663780156267462668)) (node (lf 110514274869385) (lf 1080973873409556526) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194343) (lf 945866978798223434) (lf 16175194343) (lf 16175194343)) (node (lf 3522875) (lf 7969876226739257507860) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764852231) (lf 3260781) (lf 828755796099006506) (lf 4764852231)) (node (lf 1053944578863022218) (lf 112159850233872) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133264076869) (lf 138551887888448) (lf 51133264076869) (lf 51133264076869)) (node (lf 66527500640313) (lf 7748461248061741924360) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1140973575) (lf 13423370264) (lf 8707746009480191049784) (lf 1140973575)) (node (lf 31339772698647) (lf 1080966172666970136) (lf 31339772698647) (lf 31339772698647)) (node (lf 1567303803656110108) (lf 131955086458964) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1007727) (lf 7453232280287582666764) (lf 1007727) (lf 1007727))) (node (node (lf 5838921751) (lf 109964250529850) (lf 9002920942854914785348) (lf 5838921751)) (node (lf 1564855) (lf 109961632284700) (lf 1564855) (lf 1564855)) (node (lf 1621357445551800420) (lf 891789698409218060) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3473693) (lf 76972794019852) (lf 3473693) (lf 3473693))) (node (node (lf 270359) (lf 963883580894396494) (lf 270359) (lf 270359)) (node (lf 113813212455051) (lf 8043618185729653817398) (lf 113813212455051) (lf 113813212455051)) (node (lf 17248952557) (lf 129749620686943) (lf 17248952557) (lf 17248952557)) (node (lf 3211591) (lf 8707809040083765051412) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188959098322862084) (lf 3449251) (lf 891806190882308138) (lf 1188959098322862084)) (node (lf 11745452199) (lf 963882480107700240) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 131948912214080) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 7748515291257270468616) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1187857) (lf 109962102800412) (lf 945857083797553208) (lf 1187857)) (node (lf 66524816023607) (lf 131954818023448) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 1117005965339295822) (lf 942187) (lf 942187)) (node (lf 1153058960071049406) (lf 8707628891700623392780) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 84628054252200188107210772) (lf 13691543616) (lf 945864779573641286) (lf 84628054252200188107210772)) (node (lf 1459221260487139394) (lf 112160655704092) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846250187) (lf 765703202493775910) (lf 16846250187) (lf 16846250187)) (node (lf 3211559) (lf 6789167512429386874900) (lf 3211559) (lf 3211559))) (node (node (lf 1564827) (lf 1135024764781297750) (lf 1564827) (lf 1564827)) (node (lf 129756131049668) (lf 1135017069474971702) (lf 129756131049668) (lf 129756131049668)) (node (lf 16846315699) (lf 8707493781512778776584) (lf 16846315699) (lf 16846315699)) (node (lf 3293521) (lf 765703203097755686) (lf 3293521) (lf 3293521)))))))
set_option maxRecDepth 524288 in
private def p40541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ad62a8867ca56716542cd851ea563068c90b52af80ea154c1dd52ad843e1a6c34a82b8a55703dc079802e870b0db41c252a9a552113c23484651f794aa6954845d08b23efa954cfd908e24582222c37b08893dd6954902308e23dd2954c46908ca3dba7b9d2a91ee611c481052a988ba11647b752a7841a0ce4952c18d03754a8e22e91628ec711c422e916484e31f3c3b141b9837609c40dc52a183221a4c21784c0a53f1a6c196529d84a60cb21cbc04b072d4a6e2df85bd0a3d21f643f887c990f31fc643842f19194a6694c929b036606d46f2529b9c2e06bc6fd52999c1637bc0d88e74a52f09fc12d52959f8e45c42289168a5273fbc8bb845b23554a4637686f30d9111163008444a50b4a145b4833716b54a3e32183ab093140de7be903708b640aa89fcfb9227e116c8904445826e1112946c3790b06147a945c04d24290cbe1ae832ea51304b422352878aa2153437f5285867a0d0c615528386f604b422252818d360cba882c711220949fe1bd8444a4fb151402e8561010249ee42b873390821cca93ccf47081a3d328acd159081a457a93bc0e104f90cc61ae8330a4eb0d7434d8330a4e706640eb52718b0602c412f526f8a4e1582936c5cb0b8e147a1c0c36d070149ae38c84f4a4d329b405d8b6ca4cf38b47bf817520b9499637986eb0d05498e38286b28fb321043ec474990821d223a5c7c10e95498610b925f8dd613ca92ece9f1d621164740525ba4b611bc22b8ea4a4b73a7c22e8eb0a4b303c420d52578e0e0d9a92ac36d0a5a0e0a929c17508d2052a3cec8850f3949460788118a49f14cc297917c85c70d64171524d8e3a1f4a925c039070549261bb806f01f60eea923c19b032e0fba922c5ad005e065410252438f861e4644c8790a48307e410181188eb722343ad523d8d2e1a5428f40d98af6173a06ac0d5002a0362916c0a707e11e0e07d8782a457029c1f95225809a481c017520986ba1a8c882c5bd0dfd076e1ae86a50dfd07660ec81f303b5275e294822093a3152403183a28e5f01fc394c7730e3b221c397410ba20e042c121871d0a724424285850504ce4894904905c8e3b042c73080370a4208840858e6121b200dc38e90f106e214843bc87290fb20e0a390c77104411a1634d86fe8d031a1437686808e3b1c74916910b0a121414390836d06e6436487d8539221248ac1f984c5220a1aac2eb89d713a2488e38886c88e43148491190d90a724424915826f1e2e013c11085d70a12141438e83f108161dcc39087f9084e48be07f80d2a4570fe491f5223a4561f643948779245d48369068592a14305fc392c81511321d3238ec0a71e2e02c41c3c26520b9042e08591090a4248b4885853921b2488c3ec87290ef248f4110410ba44a48b488585210a16142438e838721b214e40259109005e042c7cf8041214248bc3bb872510e6366488250a18bca179c87d813721413666355846f0c2d042e38e850b0a120e1c86c804b005e14e48848d9904de3c5c136810b219148fe1378f16a477011c08980d2870f01141b6922d221614841c380491f3e48d49104387808a1c74916910b0a42142c284802f070e48d63ec87290ef208821c3c36d24420e1c7cf8459025a43ea085c111039e481c08580ce8e3b1c7401e8f17247648d4864523d8a72011486c523b8e3a011486c853904da442291cc0cf0386072410252378646081242ec87910b91c7638e922ea46b019c03280131b3248d2088c1cd0222033a91ac113019e1df60e681c704091c7600f805500d6439438e90d90a7244243be87dd84ce417238ec7790e521f643b8871d0fba15141b7922d22161484284850707460e1423c8459088a43ea3bec06b21ca1514034900d0ee21c743be8055045609d4285850504b948ce2a292318bae157a916d22d0a764364022922f8a420882916c7790e521f6429d90d9008a0db4915c521070548a639288730c2d489e323816905e91fa63f488850fa14896133826f20ba029478b522386da0dfc2359104a44314c40218471070d487e22e8121029948763238169092d486e3bb874790c61d1a90cc04f072922063a988431101485e34c84cea42b0294067521386f2160c05883f0a423185427e8560a41f1a8c196520d89f6157a905c0a5241309fc12e52078252049c10251f98a8e47fc2b091f7a3f21df2003c54523ee001a3c1c5cd08351b4e2e6841e87270dd41c946d18da21bac369472b8e561e0a902c7810fcb21043f25203910a1fa21ccc3750731480638e87dca3ff00048fec547045547ee3ee91f9910a213a8f5c37523d51e164428784a3ef1f942b0872910ad47d63ef87ea90131c944044007800e00048f9c545074147c62b088518e4221423d0c7250f411f7e39087dea3df1fb443c88068f3f0dd41cb477f8efe221c3cf51ed910e1dfa8f5c53b07311fc639487f0a3d322143be51e78a8e158239fc86b0e7d16b60b18167005d16a62d685050b5147960b28161005d478e0cd84cea3c30f6c20d51df8f6a2264444436986aa0da28eec087011a00ba8edc0bb0211476610d828904b1475e0cb819b07e547560fb81fd03ad474e235845322050ad610d850f056a08ea8e8c65f02f62c3a8e7c42f1395473637886eb03320cba8e5d0cd0bae433a8e4c06d00e208128e2c04f2389471e01b8041007a37928e2c3f90731) (q (ReplayFast.packedGroup 6 0x4dec0dd538f8092024a9c6c16105e14e2e0b48498a7131ebc44b4bcd81c603845e6538786f60de42665385833207529c1c63505c54e061f181a309a14dfe1ed937c8e9f1d3c0db537d8dd61bbc26881fd08354bb697681bca6f71d843de53798ea21d5a9bbc52707054dd697686b2a6e70134067537186ae1ed4393831902ae0a6c17a536f83fa13429b6c85110894dae39d87daa6d315849b3c8510fa54d960ec91d503ae0464024808926714bf697e836aa6570d749955363809236640175361874a105a9afc04b07254d763a8935b8f8e0daa9acc58308354d5e388859f26914b4634c92d0a6ab1d6c0de53538b3e17829a8c19b03ad4d3e0d2832ea5e3097412c858325e14d3614b85a8a6970ea420e53498d9e4d1e37a85e0a68b085c98c534386d206f49a0c7610f954c069808384a67f01e41e3533d832a065c8ee533b818e491298dc18d26354ce60ca8197005d4c6e1a0931aa66f056c0c153358bea4a0a999c19924e94cc637686f30d9d4cbe389869b0d9d4cb631f86fea6571a7c19785fb8bf61bfa994c5bb04f54c9e2b0932590a21dca991c6a306614c8634c86cea5bb0d1c96e531f8df20a3a98ec18d26371a3c18d53198e3213ca98bc57904b54c5629d879ea6271c1c988c369261f1ad4986c8730f894c2e123831aa6131c4c96d5307809e0e4a982c713259d4c0e0fe9216a6031dec3ed52ff86ce4bf63a98182a5f7479417b52f98d4a134a97bc14302fd4bd631a815f09014bce1e78404856f1a7c0ce82b706654bc60d284d0a5df1d6c3b352ed84e22252975c1910d260c6a974cef904de4242973c2b305e14b962e185e0a5c714e41c852e1a5420da296fc15d03054b763838368a5b7085c27952d98336134296bc55307714b560fe81188987063c26c868d09854b4e3e08892a5a30f6c26852cf843213ca966c3db0f0549de43287910f6a49dc13d52cb834a1a9426852c9828606ea963c3a5083a1be424c52c5841a4b0e3868368a58316bc13d52a18e821f2a94ec18f03794a5e05380d6a52b1b541b4486d8f9a21b23a7c75b0e9d1d4e3a987caa4ef079c18d5257831e1a3421784c0a4a716ec13e524b90121f5a91cc68d0981482e43986b4a3e7032c0e951db87760f1a882c0a90162106a6ccc06500ce0812451c1f1109522862e085e0913f0e9424c47218a621c8244ec04d2471226e9549294913300d4929488d8a563662445c20b23b5221e27292a0910b0d8494e487f8d2e441243cc21b252d21ae1ad927690870d5492b484186da492a418c36f23e5044602381108f9f0874905436b86aa0daa13dc35b04f50f661b883d8873f0dbc1cf43a386de0e8a172c35905c909f61ad827c84ef0d6c13b43d586e20f52173c35905cd0c5e1ab831684f30d6c13c436786aa0d9a1b2c35506c90d8e1aa836287070db41c1437f86da0dfa21ac37308690e861b783a088670dcc219443986e610e2261c4e509851d963e787648f9b1f3c3e647bf8f9e1efa3d7c7cf0f5d1e6e3e7879a8f1f1f3c3c747558f9e1d520f8c84303e11d8642187608feb210c3fa47c1908620c23a0c8430e811d4e42187528ef71f043bd473b8f821cea39ac7c10e691e963e087a480232104008483d908220f2414c84110511ffe42087fe8e73210439c480b9082202a434c86b10d11e5e43587968f1b21ac3c6481190fe204240cc87f103121ce446888a905f2234417480f911a203a3dbc88d0f6d1e264468788908f2264423472791321c9a416c8991059205644c88148f6b22643da47a791321e9a431c86310e520ee431883a904f218c41347b390c61eca0c9c879032520e643c88388ff721e43fd47ed90f21fb239bc8790e6d208e44388228ff3221c3fc47b1910e1ec23b7c8850edd1c6e442871a9007221440146e9913e1ba244bc8a30dd1213644d86e8909722843744849913a1ba2423c8970dd114064248500908b211c280476f908a14023b6c84d0a011dae425850083e31db40f847698ed607c23b2c76f03e11d5e3b481f08e4f1d940f841938eae064a008c72700211c8e39180108e3f1c7c008471b8e36004295fc05107310c561ab831486330d5c18c431b86ae0c6a260c4e5098111fe273847e88fb139c23e448189ce1202207c4e9081d0f4e1b883d287af0dc41eb43d186e20f4221bc373086d4ade10e92b6a53f0d7494f439786ea0e5a946c21d25194a061ae9280a5130dec944524786f2491a915c379245548861b69220a45b0de491649d186de274290cc3752431483e1ae920e851f0d841474259843a096212ec21d04b9096e10e825aa38b0de48e2439586ea0e521c8c37507210fd61bc83f487df0de41f743ed86f20fb2179c35f05e50bde1af82f685f30d7c17c444186f61102199c35d06650cb61ae832c86570d74195423b843608ea12fc21d04bd476605491d888930dec224444386f6110a1dcc37707710bc61af82f085eb0d7c17a42b9843e0ae2130c21d04c10eee1bb83ba876f0ddc1db43b386ee0eca1dac37707690fc61bc83f087e70de41f9444786f6111a8f0c5c123c1475e1bc91d6a55f0ddc9575271843a49c2913c35f244d4af602891ea8ea321fc3a852bb841602ec8ed81e7036d1d9e3b381f09eeb3dd47be903d08ce40aa95cc7ad103b210c40e47a990fe1ea281bc3850fb221d27b9cf73206d4ade14080a904b9) (ReplayFast.packedGroup 6 0x9ac13285ab1cf63904758825f03620d3c5bf55138aee0fc2a85c04b00620054a89950aaa2b1c642f0551384de3abc22e85e5024206c490f8743100610dc25b84b904ca3a6c71f95118b060fcaa85c04b29e709bc75b4439809e012c028853b0a720e3c1c68c9b00260054018843908ba542c7b4845d0a421414090826704da3c04798825f06220c74a798f0aaa1f5394153550b80260054018843908ba1414290826f024200c400a826b04ca454484f825f06220c7486094f38bde53cc1535507a38609bc7b3443988723f567f8826f1d9d10e621c8f919c3609bc6f244398a0a148428195071f2209bc7fa8fd50bca51841f983f10ee21de425b840b2402200c39995031f9a0ee423c8439020e002c03f4f9186e602641378ff50bca51843b8879d2a1613ec2b88f8b2a1e3e4409282a70e360c4402d826104fe3deaa87d4610ee621447fa85610cb23e9415d826b1f6d543638986caaa1751843b892030bca02641b9876f0a8a3f341db840b07a9542613f825caa0f141476889d70ee247a41338ebb04ba09d413f8eb92a0b151c02d822aa8c71794092946328c1540604c9500aa07151402e83a0aa0315a41ea549b8a8a526aa7fc547272953f62a28560a3db47b438f54fb88f2192c25a54f98e96052a9dfc647277d53de1d983bb00d60f32a7ac03d006e37c2a79d4e5044153c68f68772a9df14d4a76c045044153ae38594e986ce539ea678664a9cb1e743b854e3a5ba538639387c2a9bf0f040495343841a4d0a114c29f04514c0629a9300a81b50340a654dd824a17bc21b54dba89a212aa6cc09504c1535e0ba8080a9ab003c15354d38aee16aaa37c0450a6a51baa68c535008a0e0aa67c7cd11055336153876d8f4a1db2a65c70b2993199444187cd06d5531e385836aa06f40dc30b54c5825a0552a61c5052983145431454bf897210daa5ec341184952ee38d8742a973005c01280d2a96f011c04994b5803a034aa59c017004a035aa58c30106062fa2a57d43910ed2ad617f8303156951de2839476a95b016c04054ab8cb21852a54c223294f01e41215301808a4c044eb544187f65102a52c4b907ad528e3b887790ee64804399885128cd526e02e949aa94301fc93d855ea93f1d9440f93cea93b197c2b0549b881a0e82a4cc5450abd47d68fa83d4a8cf01742a29466a92f17d493f5495839e035aa49cbe306023172a48c51504c1523e01c8385249a01faa46c7e50ed5522e28685aaa8870d741af836104b6510c12c54758e6651d2a44c7a90ead521e2e885a8a90b14dc31485150b45520e281850d0b4d520609582b8a8ff05749de947d910205faa3dc3c7096951e62bb922ca8ef14542d5547580ba0202a39c04102e64f92a38d3250ab951bea1b8220a8db1f64420546b8fb651a63bd89d6a8cf20c403f84210abd51962c180b104c1518ea238434a8c300dc4eb53fda7fa22329b6d36d0ac1517e992855ea8bb15c41ea545b961e515ea2b8c04a8b349fc00b8398a8af0bf41808c6aa8ab214440254498a4a5122a29c8090fc54c9e294932713ad51469148776a89f14cc110544d89d203a40f8544b942e0bfc50d54498bce509aa23c80b0ef151162a980750475504e02081732825510e286801d047551062bb922aa87f14e41cc543d877e0e5aa1dc0450a6a48d41c254398ef60882a1bc7790fb20e0aa1ad341037550ce2a2839ea8631bc4a17c1f909e550b6241942b80d60ee2a14c09f0ae20f5a623c339068e311aa13c65708d218525d3c77710c6184255bcba706022adaa12c3fd0731508e2fa8628a84304dc30082b8a83f15dc2d1439580960e52a0ec04f0731506e1808af299270ff41ca4bed99260c045f6479b8f36225aa0cc35d06c25052a0bc35d06c24c5aa0ac0a504b1504e0a5921b13ad0e8e2a2805d0745504629d8396a81f01040a5940da4360882a05d405048550262419282a80f17bc0928434a80b14eca01c3c3072d500637886fb0cf94ffe30a93fd90c61dda9fdc5f525114f3e25193cea7f30d5c3478846a7ef1e9c3e153f58f9a225a9f9c04500823e0a2ffc43f093517ee2ff85faa7e31a3c35a53ef8e324b3a9f6c6ed09314fae06593e9842a075a9f3c0370a664f96040872904414f8e1cd83c6a7c3069435284cea7bf1c5c33f53dd81d603b401753db8e2e4f4a9ecc71309e54f5e44592a1a5420daa9eac18d0d1e0c629e9c21709e14f4610c84f4a63b0d24123931ca79f0574318847ea79b1ea43dc53cb85364f2630282d4a78f479401782ab05e94896052821d24494f16180815b0c660b929e1d3c32226196c8e153c38cae197c88b53c18b1e1ae29dfc16909354ef63188664a77704d40988204832f075c939819704bd300e0ad815d1805498e34684d524c54ee61ae819904094d2e07c85c126954ede0cc8330a76b29dc6658421195d4ece00f80210046007410a80cb23ba03b408c53b1845e0a3a9acc25d0b8a4d629d7c5cd01f610729c1c15f27054eb619b824725d54eae1ef8400a753072c90353a786364e8c1b453a586364e8e3db87c4a74302949cf5369a6d20e0a9cfc57904b94e76921827aa6670d3c99946d9848e0cdc13987870f1a1e443e4827b0db20da29cdc19925014e669c081a525e20cc23d6c15f0c6a07c43d682e2a72f011c067539580b608b29c9c58104bd4e4634686b4a6f7))) (q (ReplayFast.packedGroup 6 0x35a97fc21125fd57d605195f4ac17012c049560999be163c67156078b1e31b2b02c58f19494fd631993f4ac0706941995601a99e0d9aaeec05b2bb957fe2a3950523ef47dc2af55eb8e160844af555fda99e19a2afdc07309160ee2646cc7f191a135464a55f98e5a01faafbcfc32b4e3fcaaa3c0132a8d57d60e380ceabe71e043f289d0abe3128c96f55ef8146071c06b55d5802a5752af6c64f108d57ae9e293f706cd57a637786f90c4a19f2af3c32304bd49ee93d807eabcb19648dd55e3804a033aaf0c22f05ed577e3198668abbb00e403f924da49a2102aedc199065d5546aa88668abb31f64ae055d78516173aae5c0a501a51e9e3d395caa97752ec0a655d5803a024aae9c331276e068406b557180b65414ab8807eaba301ac1db55cf8bce047c15355cdaa160e0aae5c87b0cc95726056825caacb0dccab253698a4e4da29ebc21327ad51fe251947e8f5b139c3d655bd8c7e56f2a55c525295556ae10995aaa7831c149e053998d4a4e62ae3c113272d55ee29b957aa97f115ca5f468586ba1a12a79c54729e548ce2919232a89b0d6ca26525789ae495aad7c1652b5d57161a192c4a9eb0114a7a45ff8c7e17fa9eac34127a94b7610692dca6a3085c9a848858d462212ae1d5c32b8a25d419c891aab8b0cec1a388f8ab8725644cd834111f557062938840a52f013c1fc9296ab7f14c41c255bd8a3a146c2d6802f075a12629b2c21526c956ee1ef80f5083153b629394eca717191c9c542e38c660b8aadcc21709dd56de03983b4ab6b07ec0fa81d2ab6715ec1fa55b180de0812ad7c23505ed56b607485bb081d56ae1b1924310d556a610a80ed0409569e23584711fd5569608f940cab4703c410255a1842205faacfc21b06ee154c91e559d841a084c1088a12ab3720e44035599885e135c7ed55978b8a147a9bfc3db26fe13cc0f981f709a21bd420d55958bee18a2ac9c0a504bd564637786f50d91484632c9210ab1f14eca0e558d8896345aa5fc121297d5036020940cab17073c94555898e6a01faac3c31d05e9561629b85792af5560e9de881510f510d625c84350e9556063f28778aaff041c05f54138a52504c0059472aafb517c110557b8d8e1692abcc1cf26e555de0208220aaeb117430a52998f3a1dbc153856725314c9699282208e8b1c743a2557390ba164aab8d1e90e5955be052825caadb15e43e7556b8e6a1f9a9f2c03700b64f92649c539009e324aa9cc04f0f3d157630a95390ab955a6427855aaacf0ef43cf5565824a17bca665563852e1692908c52708d60dfc3eb87d310c621449085561804a00540aa555f853208f4147555d824a0a9aaadc40d2a9d48c62919230aab3151c2af55578af2097aaaac5710edd47c620683d28e631cc405f486fa3e221baaa9c5790b49554643e88488e631cc403f554f80c615241d05425809e14e4a12554d8e461fb4a80405f80be1c6a914d2290fad522e281948aaa9714e495f54f9a9f21f6aaa4c0b10b060fd2aa3c01d019d551698686b0aa870bd417b82ad2a8308dc28f539d81d24ca2411c8230fa51cde07485bb27391cc639b8730aa7f1c341b2553da61a1acaa9dc12d089154e64318854aa6f04b422155358aee0fb2a99c06b076954c635281a5066154be1a3834115b14c46383868d26214b5e03a92d6aa4b0d34940551d8e2a1a0a342c7110d09545e1bf950ba6ce157aa79c527293953769dd927ea5ab07cc96a54a58e2e4b3aa13c525284d4a66188825e8f4b018c115474b81325292280c2651c7d10d627f84368297012c216850124b6012c0a58015086a17bc72a826b1cf609bc1328eb71c8215e4a8e44358096052c21a8e9d0a0204840188eb1036212e4a85814c886b012c0a5929907ee53ca0a5c50102424a641c5804b006200542f294dd07ee052c0d89517243e1d0c3ce826b04ca39bc71a857904be0c4418e82a71c91052e299845d0bca04843a5880d10ee10d430a87a502961d0c13582650f3a54bc73a47a58c9611e425184b51d4d1d2e2f281210e961e94a928e7504ca54be71d857904be0c4418e82a71c9d545e22e85e5024206c425c921f2a1710dc4018742a9bb140494c826f0716012c018853329ba1ddc11054dd88ba179409088630e8e202430a814b086a192c2518479096a3aa2280c04b00a2140470c480ba7c20fd2280c04b00a238742f2853325320e2c00a801306e609bc70d83f71c22385c04c84b908aa545c40583d70fda201c28084330a7e151423c83b91c1d202e2f285670ae2381412f8311063a381c09282a729ba202c3d152998096014494c950b1c3954b637c85e0aa17012c028950b04de386aa85c04b00a2542c22a8e16aa17012c028950b04ca3812a85c04b00a2005421685792a1638441f9857927c2097aa8ec31d04bd542e02580510872542ca8bc26b1c15542e1e7842d2a3e1afc265951d1c2d4a66a8592992a2d54ae3a5921eaa5312cc93555278cae129aa92c1af243d548e34c84caaa3b12e466e529988ba17940908439009600c42999299243e1d0c3a4880310ea10dc30b82650d4e16ac2bc85771c7612e471a52998872013c0258051002a06c494c951d2a3e54861328e3aaa3f15e42d5551d8362099471d8579069a097aa8dc5790b4d546613f939eaa2f012c216925b0096542c21c80152a2e15e41328e40aa2f) (q (ReplayFast.packedGroup 6 0x14f2bb8d77116be0cf460f577186860cdc5a8576f831a4d0a5f3c30117cd5db61a68330aed7450c1378f28aed309bc8894ab198d6318c5b08ae718d22f94384814304120c04b584aa195422ac2bb3c7bb0f2e4e72bb2c5d72ec709bc79657619e5e099483946678e16199c1b5575f867a3082baed3bb08855d6e1a1833716b12a861818aa095a70bfc1818ad2aeb3006401380d6ae07091c9ce4cc184320462477d7032e0a32e42508cc091af235c47757579fb611647e057558a6a5772ba9c70d06d55b0e17f83031591235e46b83032d852f7e0c7818d17bd5d46108817cae9f04ac0aa574d848e09e2ba5c21b04855d2610c9250ae8f21a42ed57458e1a176aba1c1751f295d06311867cae7f151c993573d8c4619fa301d4c50c055cee06180c923c9550e184969d2a855506184969d02d2589cb3e9540ad574a7cb559280ae7307d41008118ae6f119498057358dde4b3a627c211041a2a9a5a6c68d031e13642604ab1969a0bf45584be1842208345584ae185720b524a9cae105fa2f82477c95311dd2d6e627833b068e2d6a627cba50672313a60ecb3705fa3072517ca2f14d5199ea678666a593018c1164a5589b64b22517ca2f14620d0452a5733a51e147ab98cd9914a11eae3cb87aaad9b5b346364a2f86760d1c51753bda99e4ef2b97c211041228c2b96c68d184d5cae1db849aae375c6c01756e9826e111a354c8470d521982b0fc2a92dd20cbaa25d61f09e929460238092948f2944a2583030602291a528ca6914560bf4528572994d228ac51e8a9f2d662a32b93c1f309e55c96385870914cd5c8e3b08184ae4318c4527571f875201daaaec5e72ab95bee10483592df52a8655282ff15412b0e56c82ff1585235eb6182ff11ad5c7601e8eca92a7266417e8952ae371bf4b1ac12f2c6958460d09610ae331c341b35717808a01047df57158e160d9ab89c33918815c4619d8b50ae1f152c1dd570d81e21062b85c0ed00ed594656982ff15e12fb6b288becae13316c665830315fd3056318863318295c1ead793c6ae0b12942518cb2ae072be457d849f16015c062a583b2adff008400e8013046a479403b56a9992a2d9c1a08c28abbf0574a264bf982ba056c5fc46d789261b5a4a6c70b06ce1f1c43e95df0cce253430689549897063c0c68c4a8a231444b5456fd8af60fc2b7dc18d0f595be605180a104095bde02780ceadeb004c00a80fcade701bc1db56f18afa0972b77c0ad04095bb60e180d6add70aa4a9296e983f60bd2b73c013003a035ab72c04d01ae5b8e0128154ad970c04b6556e1843a087c4c7960312b15b7e38596dd86065b42b6dc3032db55adeb5b874cadb71294b5956d98b3e5642b6bc37b27c22822b6ac57d04b55b4e40e87caada30d0c0a184d703755b3e3959504a8fb51f433456cd89b2319ab65c703041212940a196c98c1a5ac2b63c3c307fd576e1a595daad8b10ec26755db8562576ab61c8dd06022512a7bd4f707895b0601083b6ad7f10ec30156bd841a0d1c42196bba99e5a32b5cc18706655ade0c78726837708240dd8366ad6b07d427956b3828608441a384db108606ee3e387cb0ea21d840dd56b182b618ccb3256af83ea125a9a7c2b1269d5ab60c68726ab930cb4ae4832ead57068412e537982ba4de2b54c5170b9d5a9e25993d0ad4b10b49e756a382865992b50c5730b495a7e0cc834b05520cbab4ec21b043e0bcab4dc57d2add06ee0dd817ead3312949e7880f88ee203c40b569791121acab4ac4e724ae1a34b49c82f10994dee26d93d5068206349bd56918ae6169aacbc5c92b2d5a3e158832ead1b1c0c3068664ad173f7c2268fc4ad13481c0aa53df861e18749ef488191025682b41c309045e5a0ab43c035108a1c7403f5685809a0552b41c2ad05e55a0637786f9061e187433e449386f60ddc249567f843e0dec300851eacfb0ab417a466b8c6a057c37a86f910321ea4335567b8d26064426046d78b5a1262335c47f270610b414d86028ccf19ac36b8666acf3004c11d56778336111ab3ac33b0d1e59ce30686b2ace302a412e566fa4fe134a97fc15d25fd0c5e3478316a7c701e49f1566d82425032b35c143030957a618795e8acd30c24b2f56678f6a4c72b32d47d0cc9598e18e825aacc312b4935565f8552489ab2ec16905f1596e0af847eac9f1bbc37c964eacb301741d1956baad601faaf9d5f30f49595e0f984ceacab10bc23f56539996129465b565186060bf460d564f896619eab26c30905ad592e256938aac930aa4a9242e382b60b8ab23c07f0e3f1c7438f564589a2132c0cf927eac8718c4240474f84121d3c0bf5641a55e0f1a172c7a905c958fe2a29326a4f7017493d9498ac7b0b4c1578352ac77481c0b55639864e0812b1bc633060219a29bcd37902fd58d60998204ac6703c405180a72b4657ec20c5631834a0674223562f83062204332562d909e47a43d2562b8f4a58a6a788220ac4f05a417b5625895e1a0ab11c01f0125588601b803d1bfd1e962a487a4ac3f07d424c561d83ea13d2b0dc20d068e210aa87c82f0f89077e0c792ed272107062f3950e837f0c741694185837e07740e04181830a077c0c041bb83ca06eab0cc8890d61226608f8898ac2f2bd462883031945585618e8352ac27316c5fd82fd15fd58460ce91dcac1f1c2c97f560d8696) (ReplayFast.packedGroup 6 0x204918810702ea378c6b68dd7077a324aa19c07f0e6a20026e7c4e909ce50ca6e4c4831965344e04c83d287633784a378db30762372468987f709d2373c6f18ddd8bae108a6e7d46f1b660ec46e48d130fee13a427284e70a7250946b684250132041c1e98d530fd650f43ef94331b7934f61fe80d49a2713a4272920307a20f4c2b480991a23378ca128d6c876351bc6d9805109d213946ee986b1bc60ec49d383990a0e37842eb84230fee48046888dd71a7a3374944844b1b9d344627383c3077a354c1d18dbc971f04b401743b1b0d60ec41ed8b8e98eb0dd41c49732971f378c6ee946f1b6601446f085d71a7a127409d86e509d2078c0f786db171e4d1496d8c7516321c5c68883032cc92e3ea6281550252133c90b86eb0dea17845c78cfd09b6344a69ec4ed2b7213bc37594c52cad0ec66ee946f1b66014427284e70762375c27695b909de1bb4a6281f51b9e125cac643b1a8de36cc1fc986b1bc6014427484e509ce37842eb83b11a06342c25693452dc6604a1d8d86b1bc651bc6d98de10bae0fe427284e707be0ec4c368d26876361ac6f1946f1b6637842eb8d6d00a20dd469e84ad0f3e61c42858d5330ea104c1d8802f0126045c903587589ca616466258738e3213b2c38c4e5020e33149f78a72b0df328464c986d8e322282c35d46f1b6661a6028853907ee0e62c33c7fb10a55ede0e797b6b0cb197c2b258638ad20f5ac30c03300fd44162e09105273d5196b6a94650835617e1af863d0dfd54460589510b0a701d4c29585d8c7619f2c2dc6ef0839616638c85c109e607dc20e58578032009c0695855a39208eaa28c53328a20882c29c553076d4e4e1929392b0a317f42fc86feb09f18fc37f85fd093547ee8fd9498b09b08241058a1ea3bf477c18d584b88561f563fd87d4b09317cc2f886fea77b084c38593bd06d5611e1058349017606f2c22c69b06651abe34684d50d5d610e1099841868a0da2c1fc15102a64aaac1ec32f02721a9434f8440a4a703a49294725828612840bf872508fd60ee31c86370a3d60e62db886ab06f15e4ac958358e2a4acc31b861b0cf943ee87d910b08b24362c19c631094619a2c18c63b113f0e9444f982f84021072c16c15d0c621c2c1b587c70ea2206443e95a1279e1174332564382ba128cb21582b895a0e941e55805853203ec2e698048ea71d4cba958298e1e1b22c13c3a5275d12f62dd835b09ca1f1c3e587c31032513442384bd08fd609610a81d2b04700ac93f40858c761262041c0850002020ac10c34b276d607e38b981d896613b2c0dc153019a0762c0cc57707e9605e1d99701302b153c37f5813b01a0fd4282857730231e7c204580f8b6a16dc5dc580d880a1004c05c5390f3d6026229846b235d601e10d828eb00b1e0cc01d271051d600698f82f8afff01bc1da57fd84260da2bfdc4d5085e46aa3cdc4e906b616ec3cd827ca4371bb496d4f839f8a099c7c141478082088490d8146aff345ccbfbc45722c94b8610992e10211530629b94c10b49145e1bc83750a2e14242d283feafeb17d422057c5af8a45eab60c5132d815fce1478298afe34aac14c57ef8d1e053abf6c5f705715fae281850d0b495fa626a860d252557f6afe836aafcf082c1a480bb03bd4e9e028839283c315d42d2414f866e091c38685b7029e09ec0f081e7274d053e3c987910f6e1f0c18d81dd2585052638b84f4800b053c0028148afcb2d8c611834118f15f8e19d8ba2abaf15f4aeb576d8d365db2b97c20f2e5d5f8634c84d0acfb1904b3e56838c825a0a171c30105c54d3e352934ead4f1c5cb5355db8d3e576abefc69925b1589e32396268bff058c2ff539b869e4e6abeec2cf0d8e0b4abb0d7d72ec13bce13782671de55f5e13697d6afb709bc1338efcafb35e347b257d784de099c77857d591364aa4233844d1fc15f4e796826520e15f469388400af9f14e41cb57cd83061d4c1b157cb8a961044ae84ef7af8609ac1318ef708b23c02be4c45d1e695f1e631834316fd5f168d7845b1fe55f0e131826b1de55ede05383fb01ad4ba697497b6af830aa494f55d78a9a575abdfc26720c15ef61339078af7714a402e872e8377050c0dd57b99e3a0994831578f84de5e3abdbd09104ca3d6abdac15505a55ece0778118a8bb027ca2e57b188a2118c8d557af88d211842278fdaaf5b09ac1318ed4af573ca4132906c9bd3098c6f452b1a562544abd4c46b08a63a92bd3c5392d215e9604b81b1017d3e767cb8fa708b23e72bd1c2d72e9e0b42174c2d705d20b52bd0c52923855e7e294852f0a6a45e2bced79d08e2116c881579da1c2117486b579baf36383470984591c395e6ebcd847108b63a92bcdce8708ba39fabccc5e70c2d5e5e2f28616af2b1fa41ea57938c4e187c94d576f86725dbabc8cc9b193e328c5b68c5115ea1c2cb68578f84ce37a2565c2ff15955e36132909a8a0314046ff578b80b61cba974c26725d15e2602d978685170a2cb7857878a5e1cbe01b872f0441036620880d8af0b41ec131911eaf07098c8a15781af0245bc8be844f22cd5e06bc0844d08ca46c2bc0d1bb08b2468ab8dc21f2e355dfe02e805b205d5ba630096e88297052c751577d80823832bbdc52f044151ae73c914d223e00e4a3595c0aef3099c716577784ce415abbacc9b15ea129465157738c4e)))) (q (q (ReplayFast.packedGroup 6 0x24c10c95a2906b1494a4348278e2613b2270c04113ad10ce21983b109c2209c6cf8834b063108c3fc87eaaf97108c3fc87ff10b6215c9064d9f8bae13a42119211100120d621983b109c2367c41a9731893a61cab71c5c12c9f1c542f04dc58c7619ea41ac4e10762127421988270bae20d46e284e909ca0e241fc8cad198a4df42764dc589c20ec432b849d0866209c2eb853909d2139c6e28ce719aa33ccb2798308ab713f42ad53ff814e48ea6cfc539106a209c2eb8d9f1a964ffc27484231b8a1fdc1df92012a4f373c6db53ff89d20fe42118dc10fee480cb714d9f904e175c41a850309d24ffc1c483f908461fdc90092031b9e5b8c6a38db51b8650ac6cf84831b7d4ffe02793ff07860e4a9ffc5d7009e4ffc6e78d45077a0e4a9ffc4e91b2b1f8469dc7fb084521563ff88570ac9209e29c88350a42209c6ea8d3b1b29209e32b97cb1056209c3bd885528c64ffc6a85463806e08829ffc23f0ac2151c6c04d958a7213a427293ff1b2a35ec9838ddb08de32d49bf8ca6a7ff14e41c493ff2a4d36560278ddb2e62354427394c502aa3734095845528c63652b98c11314a248be00f81549a7714e469d88350a0e14840d398631baa376c91795771af6070c0e494611aa2044c1e19730ab035604a305863834e5f2c41288391bb6377e2728ddeaf975454ab4c4611bb5549e27383c3077a35446dd80372cb154562739526a45f13943b88779240220f46e784df1b7611bc23084551af63754a048dcc9bbf118426f4dc589d261ba41ac5390a0e148428188351ad6175c6e28017009610e469f8d6324fe51843b88773240221446e785651abe195c2418d649b8b35ac2eb84e909ca37141c984230fee200490092030ef6373cb7194611abe358469f95d12f960f6ca8a8cc49b8b371469f80372ef61dc43b9920110a2373c2b28d5f0cae0ef46b24dc5877e0f0c6af8d651b2315146e78657240255a241ac5390a4209bc27488350ef21dcc3ff8851084a041c6a88241047e36746c0865923cd35a620996f2906b00f44eb44e18866138441a4837877e0e4a41ac5391ad209bc6ef44e1886614e46ef83b109d21394027883507f237646e286ab2dc61fbc3f5883b0ff2138421281a701fe099c90a8d90906b10cc02785391bbe0ec42729871034e3764355883709c2025405388351b8a480cc31483789d2139435584e1106e1fe49178424b0e310cc02785391bbe13a427280d7012a029c6e2856907b21fac3fc93ff08495ede1e0938ea90f00f41104433a8de10cc6d753ff81fe0352219d46f08660ec26d9c659264e275c27e93fe9b4311542378da9281235ba263c04d2f6d10ce6d685070a4213a427284e730e236c42198dab0cae11842538821104a209c90187fb10722154212842309ba137c2e886a70b52131c05d8d5c898f13a427283fb1b4e0f4427d85608867141c6d698711b62141427484e509ce131c6d485e508aa10cc40288070ff21fb441c84250846137426f85d10d4e16a405d8d5d07f661fc6d98da6898f141c6d698711b623684c3d84c7290d5606ac08dce898f141cc388db109d2139c2ce84c71b9e369424197330881131e28398711b6262146ae84e909ca1f8c3f0883b0ff6137c21281b1098e35baa43c4e909ca368c2418da51b9e1f8c3f0883b0ff6137421186a7290d62161fd98839b4612b464d587b9b42369cc3d8d5d0802344c6d187eb090662063ef8dcf1b4961ee6d38da10a0a1484c3d8d6f30fe61f46c5587fab264b2c6f0587d808213a4272809f07a650e43f9587b9b4e141c28284e909ca04b4a0484471b4a4b2c6e795930fc2362c3f69879813e0f4a6d0c5071b5a61c46d8850509d213942378d6f251250246d28dcf0fc21fec3f68425084617442638da72596344c1e98d5d013e564c6c544c78a0e4a240968d390a161424263987907f60f8c6ae810704d6350c6d0804926c6072ca62587981fe61e46ae810704d6350c6d08049298a0d442d45879814e0134069587787f661d605380d2b0e313a42eb8d9f084636a43fb87fd240220ec6e78d531b4a11bc2308d6f281236aac35c7d10fa648043fc8dcf1bba376c6e68dbb08d637542418441302713a42738da307fe5cce1ed8cf89bbb13a46ee52118ef651826d1c4e719b5366e2728dd104d611ac90884df1b46366c0d882c71ae9566e3f092010fda1f441e980030705208e27384650cae0dfc41184a6ab1b11646f1524b80925312689c4e909ca344a6f1cd631aaa357ca048d649bc313a427284e7196a33ec68b83a5095a0f126a9c4e51aa5375e22c8385249636f627284e70bca10ca6d9c3d10ae2362a6cfc4e509ce179422a8d9f2b3610ca6cfc4e50d56115426e4d83814e00ba6bec0a5005d35b600f927e9aa71aac26e4d11852e034a254c10730c10ec66f08d111aa6360c6cf946f1b660ec46be84e71ada0f0c1df8dd71b7a05dc32f8dcf0952209c3f14d6da8de36cc6888d5300960ec46be84e93016378c2eb8523084620043bd95769a2337846c18d9f076235f40b9946f1b66344440087350ef6020c0838d6d284a378c29195769b07360cac656e389d213942b483d0ab1b37841208d531a2351bc6d984e9084610942eb81071a21360eac6823d1b0556366f087f72402373c6de87ff10ae200439a83b11afa09046a9803528de36cc02d854700fe) (q (ReplayFast.packedGroup 6 0xec4292837f0fa2200c6de87d30ff21fec40381311b951fee27483b10a4a0dfc3e987f9084617443eb883b0aee10cc27287e3900a1372253c3b100060e8c410806f0aee10cc27484e71aba36b43f18da5101a350c25387f7100636f46d484832e6637823f1c4e909ca373c3f187e110761fec415480d826236a46de880d0ef620d2098c3c109ca139c241953307b6345a037cd111b5a11546d4846f1ade04b46ae84e909ce04c421287f72402373c6d284832812110c28783db285a2a1410c811900de0eea098c525020e350c01e81311b4a373c689d4390fcd04c61e081309a231494274846b08e2359c6bb803f07061f443e992010ff2373c40384251b72012403580ff29bd20861d18003076220842008d111a2634e66d5846b1ba1344e2928823104b11846d648218a4a0fec41288231b5a1184410804d1a7235ba412c52509d213946d58dc11ba211ac6f0837f25961f4490183d32a520254aab8d8c9043149427488232a2a369c6d68821104a480c3fd88392a5210946ef8d8b01fe4882688c3a3076214946888dab1aca0dfc3eb883b1b3534462bb83a30762149421984e909ca208ca8a8dad104a1fec41c882b884613742e888058d4e16921d1c003086634446a883fd07ee0e8c6b28dc11a261fac3ef87f9094e352ca1e9526874710cc1d8880510561fdc90092030746344c6b3846f1a7d0e8ea0184e71b86351c23783a31ae636d40289566905710cc40294030762201c237882b0fd61f7c69f84a71a8201443cf83bd1b9e351269fd40309ce34fc6aa83a300a2559c6af482ba80613a42728d631ac234fc6aa83d32a52014404a8d590f3e0ef46af8dcf273e54643f382752d9e355a403cd67094e353a402c4330762500c6a48dbd100a201c3fc87ed107220ac6b1c4a71a26351a415c4e91055352627484e71a92358c6e38d5f1b9e1f8c3f0883b0ff61fb4415c4230ba220aa6a4d40309ce35246898dbf1a8e129c3fb92010746371c6da4d49a8061fbc3f5883b0ff2129c6a48d4f2806139426f81a70362350402894c4894f13a42534d519b2635ac6c08d111baa10cc1d884e909ce500c6a88107084a1fdc9008803074636f46dd8dcd1b8f0ef46e44d939a22375421984e7009e364c3f587df28061e7c6a883bd074636ea6c9c00307f234446ea8dc72a52364c27484e507a2159c6ebc4e909ca139cac9956f25961e0c681cd03095a32aa6c0cd111baa000c21984e909ca139c6eb8d6b009e0fe43cf8dc7077a36ec6e787e10fda0f44a9485671b261f3c6c0956f04ea57ca6ebc4331a223754a018d51076213a408384250fee48046e78dbb077a1e7c6ed805108de35ea688c00307623444ab480031a2210cc1d884e909ca545441088252402480c3fd88391b9e10946dd80ff1bae35ac02783f91b8e376ca9484df1b2648860d392149baf041ca1e8d509a230ff41fb8433076213a468884611ace370c68987eb0fbe1fe46e784251b72041ca1e8d4e9a2310cc1d884e92a2a2084412920124061fec41c8dcf084a108c2e8882b1a26041c6da943d1a8d20ae27484e51ace358426e83d10d4e159c2d244298e2e13b2001c003085210cc02583988853000c214954b000610a44158d111bae4b8c1d884e72442378c66d522189d20e946688de39aee11a46e84dd7876213a427392e31aea336cc158cd09aeb11842378d749ae315dc28f4d11905610cc1e58390905710cc1d8988307324b8ca12954b280600c41de8d711a2211bc4154d719a7e56046af482b8866500c2748d711b9e20aca3081070ef21ffc2124d718fce1deca308d4e9a23139c6a08d71020e5962415c391077a3512253c107084910a600184330762376c2148dd5310611bc1cc80511af510a61d884e71bb6118432b84a7000610cc415877b073200c44eb40038852000c1d885251a2201146eb4d119b9a376c292882309ca11ac1bf8da330d610ec66e4bbd8bba1bfa001c433076213a42738bbd0006109421180ff0ba2169cb4885670a2a15dc98480d51a2202ec9348b7d26c22e02688c525104613a42728d6107a21fac90187df0fa2373c910958d06fd000e292882309d213943fb87f92402480c3e98dcf07062104910837f0062000c01f846b08b20f4cc3785a71b8634446f18d629a23029c6884de39bc6357c69f850f1aca50b61e0942cb0df14542bb8dbf1b6a3704a048d72977b0ec42928823086613a427285ab0b52159c28a85770ba2108c3fb87f92402480c3e98dcf07a248841bf8db51b8235cc22c94091b7d10a66d88bbd08523574c3788010ef661c2c37c43330de09946c5586f89d261bac38c835076161bea8d85d1084554a627484e530f110a621983b109d21394273986f0ace14342ba85730aee15e46d38d8b013e0f643f587df0ff2373c6d28429042e4c2496c85a91bc25984a948d2b0c1a34a2214c4e901aa5b9c07f925908520eec2e884ad0b52618e38993d0977b36c421998631aba2ef4c37c5a70b5630ce984829701a92ef627484e50ace14342ba85730aee15e46d38d8b013e0f643f587df1b9e3694c3792d9304232ac6198783048e2ef2c37c0d52dce49641db5863886613a427298630aea15cc2bb8c99193e496496c9268b0c7169c2d5930927de49a269cc52508d20104a8a9439105504c60358d39285a120c2879533088249fc0cf80170262) (ReplayFast.packedGroup 6 0x5b6c5844d4989ca139c5ce937f1701351e2f985f523c535060d286a5065d1fa644a87cd06d11f8e1d887e309da139427384b31a8234a23f1c3b10fd21f8a6a2c6991a8750bc37f47e9a6fe1fa269fc34710e91f8e1d887e29a7307dc2794a8586d6533c33148818a161474314487589b64dd452a43b190ea000c1d8937f09da12b425792db093a181437281e303de1b6cb0b8b6d2d462bd243ac4ed07624dfc25684af1945209629d8390876313b425684ed093a13942578cc715fa0ec421dc30318b10ec62728cc70006181437281e303de1b6c1d844338b920ebc20e43eb84825d221d8d66502864b6c5ba40859b623754233844d1af64a246e6406f86f214dc6b8400380de13b469c808500de000c21983b109d21bb43758493110221d4adc84ef03e607d426884cf251e126421d83ad1a7e20941f584a7150934fe4ed851f07c2334243ac06f1102000c1d884e91a7e21d46534d3f80de22040018433076213a43cf8051150a329a440c06f1a72220444fc6ef0dda227a440c433010a4dfc1d8800300de34e43778c9b1102105c1d2839110e934e604284e909ce34e469f87171a0e35069bf8ce89a7f01bc2764d3980de13b41d88d390c1a021427484e70e2634249bf8cea910322044124d3989d2139c67c80851a234dfc6d14cb38dde13b2542cdd308d235e2440c3db11020e620cfc19f005d0fae21e843b0a3e0fac017888180a235d46f148259a721194412487590ea374a411c1fd0826134a403c1490c765aba1b3d30f06cd0e8e9a08366810b01bc27284e7010a0e8c4138d2a874701bc27384e5010a0ec41d187171a52183468b43a389ce139464293d3173a0d1c1d1875b0f8a4b721d1c4e509ce2c940f581e314aa345a042c06f100e000c1d88085074a208c21483a2904701bc413408589d2139444081f503ee085c24c80850df2107467d8c731a1a2c5c5c68143094a208a440c14909ea1bb43778713093260bc1d1c4e909ca0e8c67d487588ca36ba42ac41708321be441ac2010935203620b84190dea4dba404c1a525f101be273880900de12cc659806f096620d23f5c71709e51fa62738c9c80df202424e80030762139427387e91a5201bc592860d1a564c245ce8143101a0c0c64247e990121fac1d884e710761fa49bf88548fd313a427387e890771c4c41d485599d233ac3068cda874713a427283a290775c9cbf04809895a20d4404482b8d3a1a8428f48098006127425684af10111ff62e0841a8fd71fac41584ad0ff9202665c86e503c61b6c57c880918a91ff6219800307621ff464d46ad8a66115435697969057139c4158cb3105620d600184330ffa0ec2415c7eb093a000c1d884e7096631946d18ce916120c0c406846f1bb1208627384e9096632a23f5c00308660ec427484e70fd60f6c410882b1a0e12cc3fe8cf89057000c6ec87eb07b6139c41084e918e212741d88cf909ce13a42378b1510470c0c40648218fd60f6c0018433076213a425687fd194d203637281e303de1b6ca3e4809860657f23f5c7eb095a201e0018433076213943fe8cb4900b03c420e47fd9bb211ac2378daf1af21fee028879e8fdf614422047eb89ce1394642849d00060ec43f58d291a2e139427386e503de1b6c3068d2b26122c945ce81430606220433447eb89ca139c2598cbc8fd333e4683860d1a111f8e27284e71979129e00c802b02a90f46083872e874734343068d0e826301ac528400382620e8c1e88003086650f46cf8d4e8747000c6cf83d107460ef421983b1094e11bca1e879f00a23502253c3b10a4a000c2eb86ab1aa620ec41e885f10ea164c27f86168263000c09884a71b591f7e38985e0894f0ec400186ab0bae149427497ca87a3000c09885d709d20f443ef8da487a3000c2eb83a3086613a4a0184230fee48046e78d9f1a890e8e1d880030bae0e8c25383d08fbf36546e744a78bae13a421187f70ffa480441d8dcf1aa611846db43d18a4a37446c88db887470ec400185d70a4a13a41d1865710aa108a1d1c003026236ac219943d1b3e352a098cddd0ff21f4ca68400387620e8c0018db1026211ac6ed41318a4a36c44118dd506fe1f4490088031b9e36f46dd8dcd0906604c037c4e509ce345a001c00300de0e8c41081311b5a0fec6d383b109d2139425387df0ace14541e88da131021faa3efc3a3000620840378131076236b425384551b5211bc6b7812d07f6369c21984e91bae362ca9487eb0fbe1fe46e784250846369407f85d11b42120c2d285fd08865f7c9c09372894f000c1d1806f104204c41fd84330762129c6d68da709d213946eb8d8b2a521fbc3f5883b0ff220aa253c3fb1b4e149427484e50ace14542bc83d11b161fbc3f588090fbe36f46e78da91b4a5024c3e8d6e82630fec1d8852509d21394098837f0fa21f6c3eb87d32402200c3bd883b0ff2373c6de84230ba2129c6e18db51b7e137435397eb285a51846a344a789d20ec4292813106fe1f4c3fc84230ba21f5c41d87d1240610cc27283d12a52159c6eb85a51b1e1a9c26e41318a4a11ac23884591b8635dc6e581311b9e36e4a04850f0a2a50b46eb8d4f1b1e21043f49528826313a4272959a80df0e8c001840110420e8c00183b10a4a10cc27484e50aee01bc253837f0fa21f5c3e9920110761fe46e784230ba204c43f18db88263))) (q (ReplayFast.packedGroup 6 0x2c962a382db0ac2213c8f4879d045a002c1524b17af2a534258ac533295e5e5a43ac12108ba179421b48218a72507a068c3f9009e0342378c21724d51b9635886df0bb51b6e0cd83ad842e07520f7c4d5110d07ae417881683c75adc0bf408586c2172c37f400383d6139c272808509d2340c0f5849d010a000c30286e509d2078c0f786db09ce0eb425684b319f231c46838b1506062a14b328665171604ec4418217268a066c0ea87cd1a0a0cd4b8c43ad89d2021462981eb10ea12bc4108003075a085c9a2930925b6066c6a388810dd61bc49c384cf0c5210f4243853b0a6e081420480cd01965fc2403c2c3244d0eb604284e9162e0eb44038b6e962f02142748af6900f07ac43a84af0006021430286e509d2078c0f786db100e32ba43ac08509d2139c6544821904202140018875042e4c2496d819b1a8e1bac26886290a0a48b49a882cd03a521d641080850006181437284e903c607bc36d8874955717d429d8399104a005c256927e90eb2df45828cd118c2201c66b482183d602142578820900f0c0c54243ad810a13a465341eb800607ac1d686e1904e14ec27784ed03e61c5ca118b2483d707ac1d6c4e9010a139463980030c0a1b840f186db2b7213b458b8b8d0e2e1c643898d0d1a1621d468741eb810a000c30286e109d207ac0f186db104e3124284850b0a6e201c27781f303ea13b459286ed0dd61c5c2688c85087a2fac24c8409075a329c6588c53195e5b6c57b43ad879a0eb4558480789de000c04284e92b722dbc1e6807916c6139c5c586050dca078c0f786db03e62aac65e921d100e2a845c8962f094a2e2265ec4e72b7202142748b8b087a000c624808509d256e45b783c5079a01ac29b850b0a1213b43758b7d09a22ac42044c85904e021400186050dc213a40f581e30db6139c6424c49ab72209c04280030dc213a40f581e30db6139c65e8cd918e22e2c6848cf90c0a312266cc0030be217d42f9849703f6133a65ec827000610a43144c8599f231c46848c499a7e2c525f5cc6119b22c1469f8cd0964b133c37584ec833f068c0cf4ab1808e360a542c143094a5992411c6c70b551f8e3f486b0887720ac03784d087634bb435940858876000c1d886eb0de21f8c04287170e2613ac9be83e7104612b424e937f0c0a1b940f186db19463144b0b94c890474dfc2738ce919b635446a4819b23c64cd493f94dd03a6005c07880d2887702149bf83b10e261c64273843b1046339c6328ceb0006181437081e30db6139cadc8b09170221d61818347150a5514b8a4823887602149bf83b10e2e139c674443b80060ec4389808526fe227c30286e103d6078c36d95b916da31446528af51a7e326a042c0851046139443a8d57095a10ea43ac3b1010a208c2728d57113e10ee21d8afc810b13942738085197a208c27383b10e3213940428d27190a2a14389864b0fc6000c3028875093a2ac431482bf0a6e367243ac82309ce0ec438c84e5010a349c6428a85000621d429d85371b3a2b4612083cc810b0ec438c84e5010a3314256889e810b208c00186050dca139436d8085093a12b433288830f9a31640f186db06d502161d888230fc6000c272889f18b221d429d8537150a021465a4a858006181437281e30db6175c542487587621c4c411864b0fc618a400148238762208c27284e70e2e34a2411c3b109ca1c5c411889f198d20d610c84ee90470ec438b84e5095a331a3f1c3b10dde1bb4001860509ca17dc2fa88230e2e1c4c41a849d15621f8c1d28cc7106a000c30283b10bee208c38b8713093a2ac4272887505f6489c592830305fe2b42592caef06022faa43ac3b10e261c5c00188350c0a17dc411849d15621bb437785f50fc60e94272887518b12ac637284e503c61b6c2738d2b190a34a45928d5729d120d61d88717104620d45584b2589ca139c19a834706762e748e68c489563139c2728d29190a2c946ab84e709ca2ac42528d169563000c43ac6050dca078c36d94c8906b0ec400185f50dda125c0fa84ee90470ec437586ef000617d441183db23c6133c0f981fd083a1bb438b87190e2613bc41a83a516da141c41a851b0a2a550424e80030c0a078c36d8ab110ea338c5888cf7180e050c18196b090eb000c30286e103d6078c36d83471a2235146708875161d351624e86e51aa6620a688cc01180a5b6c564498b877a209241ac4e719b633a46a58b809047105c411841a8fc720d420e45a38a6e168a1f2c82b0a3e0f9426843b18fc6262c27a81f503ee4b1c1d884e5196a4dfc64d498b895a0ec42728cb526fe620a3f1c3b109ca139c68b8d1107630ec46a793091a920ec43f18d4f1aaa000c302898b0dea13cc0f98d5d270e133c2fa927f0056565c29d8d449abb1b9427281e303de1b6c2738d572d462c924c5c98b07621f8c6a7864b000613b427981f303ee07e420d841d309212d41bc83a7077a35146ab869907ca133cc11851e9aaf13942738c8506062c926a2cd450005262e4c58d4f000614ec6a2c5372ee5262e6a783b1000613942738d57190a26344c5883b1a8a0f9427985f10a3e07dc2a7841c9aaf1b943f186db000618146aa866511061f340f1836a9aab12742764d5385fe5af26a7d2db076235246a7937f0fc60ec46a8c4e71a95353e3f183b109ca139c6958c852db62c926a5cc6519d6) (q (ReplayFast.packedGroup 6 0x4c743de8761289a611c4ee88dd118944fe1a089d5034e146c28495150c520c44016837500360dec306815506a644fa44ac85513d11acea8a86b30d1e2762359d5150d66276426d89c88d6754544ea89d913921c0c1a0860d0d66222444a87b50f9a4b74488931d12555456a4e95148e3f1c7c0405527ad26221aa91c2112ea55456a8a930929b6548c45b41bb8e1606eaa91c9d50e16124c01680230052006c4e4890911c6135c19c81bb860606ea4a7c9d506ee0dec4a75515939a536e1ba837929b61002a85c42f2cb5253e3188633129d537e79c8f5108b23d8a4ead4df13aa51e69f794789fa30ddc1bc837b1fa210347e454e98b0e4c4aa6fc37506f22754200851729b700a400d930929a34c14067492186ae0d6c490543586ee0dec3189434a99f088c929538586964e124fdc4e709ca27eaa57d3ef0a2d523e181961aa9130d0495254398c660b8c6d58664924b0ddc1bd815d02b62492a1ac633124923de1bb837b0c6218cc47b536f8b76536a881c3471acd372e6e58465089a440a249c49326de237c25089aaa6df12744c64493892612744c689aca6cf50d4bfe4493893a124c376837706f61256b0e8494a59341941328f1ea4af1a3438386b2a49b4e8c9ea4d6b81764d0a4cecdc71e6d266631e82f281370664195405f8136017a4c8c1f709e926361ba83770789262617982f10dda58724c2c2a905e60bc43798d6a9303149cae09367293125fe926808092fb1bcc375867e92b71c3cb9e49578a924b224a2cfe908b64692492c957277e280246ec37706f25c3245bc8dd116e4c144ce48dd92220a6445b899d0046006c016802912fe167c46e48fd893a5f5245bc8b711fa1a9c987898091bb0dd41bc83fe916f4dbc488892506b626044be899929121c0c92b88b711ba21343db931c91bb1394274899126fe261245bc8b70412237245bd36f06f60de44ad88091322063c4be89990e065224488892506b6495c2728897116e1d944a2898d2d2a26224a2c37706f64efc4a2815b11b94dbe1bc837b0d1e50e292bc911124a0ddc1bc85af0b76105c4c248b7922224941bb837901c203a4a5788b692fb51944c6898926de264492b897d116d4dbe38b936ea4af063c10592570692523a4bed6a712f953261bb8379266d52beb868984932b02441e349118522265247bc8f7277e24426f4cde91bdd52761bc837b2a45523e419827114aa2372a44c37706f618cc3188945277e2632a3ec2a905a126561498994a8f34d14014837500360de40678400932b22dca0f898508422652a3ac4b3104d519631d84af0925507e2e6941ea873256c34688091321507e1bb837901f6107a9d2c1fb03ea07529bed1a708b63faa9bad1a122d611648da536fae4e4e1a9b5c30330594d860cd9386a6bb0ddc1bc85af0b6a107c4ee53378b82105a987d3450a2d4be6a92869b058a1b32976c37706f6056c0ae894e8da703ec36949eb855232a24a7c94f277e27aa963c29304b93ebe7d68fb309723eba910c68d24ae1c0c306882d2d2d06560ca815103a947b62fe8440a347183425296b0837f06fc16b51318616597a83dc5370b4d3f0637f84c51b1d1f563ea84269f3b3e8c86e845b21fd3bce31286809bc71afca454de186764fc26efc54f0c7650aa6eec2190291376e2b985750dfd37661759638989b189429e4b59ad5237645ac83471899376619c97e29baf36846eac1372439374e233943a9ba317d42234dcf8df21bbc34143e981ea0fa2310c61b0c42147a6e6d5e5236d372e86b844f21c137267e384611f81371e67c8f4f08b23d726e1c25d04b237062c0832e9b7f0dfc2a3950a9b7b153c31d83ba9b7700fc1c14d7d843a01ac1bb80471af936e61dd850d07e936de7e1846922f536d61fd94789b6356541674daf80860e0a6d6c0f101d60fc221fc3770756058c21f4dab8bce0a9a21fc497087e147a6d4c03f1b4f149c2a395cc87d30fa420d4da58b825c3a21cc39308720e426d1c717095e4f42592c5e716493686323965c9b3f1a8c1994d9d8a8e52726cdc553047a489c11d4d93aa064814a824d918162160c12e4d8fb0a2111a6c6d4750ef1362e0ad948905c5360e19c92c483bf13640ef4d8184b203d4a324d7b85fa4cda6bcc5fb05710c560c683149aef05a4323822f05f135d618f82b88dfb086405392590dde1bf42e4963327a135ce10a81d49ae32fb45994b8f80922e3a6b7c35902b61d926b5c1fb065d359e383818f09b24d0a6b2c339258a06349d24d638f121e4a6b0c69f2d1d357e293948e9abb09646abc0a92ddd355631e86829aa73e9422d90de9aa35e747ce4d4f8b9250aa6a5d6e9277d35261e1935e92ff26044bf802e91c7238c470802e9a8f08fcb134d45a44e12d269fc1811a5708449ae49498aee0fca46bc8d7130227544e489d91292238c10887032d9134a6b1d82049a23146428585aa9a17098c77f4d07807e0e0c9b580be9a0b1004c0c84089a0731b419f8c20987f0d1419b8c3e99f311342328f56965733e424f84a5165533e668d84a3164533ae6758cf919d212845874cf9893e12945844ceb960e336c2518ce099cf449c206913099b3163c2284cbd843a601a654c63d05e9321615582f098e34ce40e84c499de641ec1328f3c97d747b41154b8b82262942228c4511fce45bc22d91a288a35a2c233845122cd) (ReplayFast.packedGroup 6 0x3bc42e888a70a323444b55855f123e213c12691e904521dba4a7c92b0a1614649829562928f24ac2858519127e4c24ab14945852e169a499c21b1db23cb42a385290abe57fc427810923d2037c115492b925624cc49fd345053124ce4958921043a5d840658928925708744909761016a009c00c88f5019e23dc982893c924f0a5c06748f79242248c3838d6711ed24969a2893891ef24dc24988f7123d24864918337068a247c47e893c923b027c2b88b16922b1a64366491189120ee2484c2e3279a4f52481c7050b1e1ac2249c1a5092523f610f821d069a4a7a47bc20d06720da43e187b5031a4c1449e868f263623dc9a18269262523de982893d09b624ba35cc5c7051d1ade35c86d50d6d237e12385b724ee176a3bfc01b25aa031c99c46658c66056c3a887a910fa05fc171866502764f2a151c1910d260c6c139878d0f7508b602d8037045a1dc411084f909ee0a8c3bf9394845b47a43ce822d09fa0a8a46ec48325ad2316197832b117f1604ab748bb8cda19cc37f48b788da116c87e434f869e075244dc6390aa92256954889b11fa2512419c7072a7a0d923a9c465089e458a22fc46108be112c8b44493843e0874352833286f7083410588b486ef56741b14375885e435a016d2d503a100a610887532b41006e45b88951066006c016837704225d4c3e387c50ea221cc419870d003600a4249837506f651944d689ab02ba5684bce81430c0a188c48189bf26c2163c35789b2912b0c3c01447dd8fba4422419c02d137226ac45b88df1346006c24994db268a26fcb5989028e9b5de473345118c6a542a00dc01b06ef237c016c8bf0051006e00d837700525a9c0164377803600a445b82fd11ba5a9c38b88950ba2257c4a382910a22249cc2f8687029d07be38a867c8037006c1ba8377078a006c259802880471c3cba0401b8036507c45d89a9052610844dc401b8926008c00d8093112a0ddc1bd8921118a4efc47b895f1176249c4d68909041e0384273815d0e4e1d943a6883302fa04ec014837506f626acbcd81430c46240c4df936103de26ca280d78f0a011ec63d8877291ef23dc493490f8dea1b3247bc8f7044605c40bc837706f623149df88951242257c45d89ad01c2139c48481f10f32091c13b4909832206344d99361120523de011801b0126239e17d824291c71c5414c48c5916e0bf44a348958052225445fc4b31319225645b82fd128e0bec01489eb10ab1c5cb5a48458e2e12cc341480d86aa063ca7146b38696085406592728a1318f417b44958e4e1d640db437981c24bbcc2342958c7a19f20f1c4e503c500e601c897e805b0a5c4dc402986ee0dec01485090e2600b4256849483c7050c0f1402d8a12536c4d140298a12536c98486b3052a270c48489c9005a008c014801b11c605540a18fd0852b1424a6d8295261224240c786b3139652744fd89d5005a008c014801b06ee0de4a0f970d083224ac45f80db06b6082c471815d293d1ace4e491cf0529146e345868910890a5614a837906f6258c40489cc8a2f10bc23f81e52471142628489f91392000c987890f13560dec1bc829512d620244f7818f0d1a2754381894f1392124c1ba837711ce4bb4104851713ba146c4998911068e0c0c99f960e8a370d6c9b7451784124bb41bb8379283e106449980db06b62312284c517101a146c2848629005a0dd400d837b0d6622542298854912b00b400d837b235611b40aa8fe08d6700b400d837b08d6116423881551fb5145e40688f70a361424314837706f20dec3598217268a13cc37784170a2e10348c184532315145e28b89c2901b203447b851b0a1218a41ba837706f20dec9b086b322ee45648b484b9139a278ca6485168d67275430686b2901b23dc28d85090c5227541ba837706f20dec4068925122a183448e96d709ae458c8aa842f081a2254500491586ea0dec8bb91690972245426d96d6924b146c2848629052a27541ba897712de183426a9176901b146c2848629052a27541ba837706f20dec404880d12ee259c306915891ef146c284862906ea0de41bd892522b6457c22a88f6924b146c284862906f20dec492919508a623da492c51b0a1218a423588f786ea0de41bd915d232611648cc48d78c660bfc33248d38de61b3242ac15525250a564ea88550a361424a8a862906ee0dec14a936111a627244e6860d11ae4efcbfd89ca91af234c4e48855052a4d844e6851b2a2a142431489d509260dd41bd97e90276235a469d515261e0a564ea88550e060a54249890f11ee22dc19d88d306060844b00968c91e707748ef48d1aa1607ac0f74855852a545448e86b3a61e276214ac9d52a2a1acc14a88d110aa1c2447948d186f20dec34386930996282242ac9d506ae5454359829513f244fca1a837706f20dec46889e9283e53249bf893f141e21544fd8a090b6e549c50048d1aa2a1acc14a88d111e751e450748d1aa2a1acc14a88f3295e2342479c4e913aa545414a943506ae16d40c6820b01c6228c49288f2a27f0de41bd84d7227e282214ac37906f60a5426c84db13de44fe9c389f5899607cc92f4295a27e0a5447348c586ee0de41bd937f10aa105c4fd85af11450a5689f894f06822754381868f031a0d5ca948933283e24444ee948f1ad613a43e188c5108e03bc9ae829513e954a69768209031a))))) (q (q (q (ReplayFast.packedGroup 6 0x4a7c12688f511f50936126821f043a026c94f822904ea009c00c89331102033cbb082990b3e22f2499d3050135093649980ff043e087404d929f004e006449d80cf049a5d842cf8960849b093407f80270032033c105822901c2087405d97d70db1258e389851d005613b427984b3095e07cc49289ae928f1c4c990493b845203fc479424d81fe087c10e809b253e256411480270032033c123824c92670cf410f821d01364a7c47a8958925f25640c688fa922f08a4479c2750531229e04d821d2ec2167c482424d843a0cf449d8ef08137245c00c8027049a033c453809b125e08a410e88f3048e3bc449988fb127702ec45a49338452091c4a787c30f221ed49ce93ad263a244c9bf890a91e709344798963126624ba48bc24d11e6258c497822927de245c1238933927623e248bc50b0a3216941268963013624bc10e90730b1e25c448b899326364e8c96e48a7849a026c10e9759126509361268229114e091c04d821d1a225d84839894730ad229e4b18961049b142c28c824d0452026c13a821d114e5d82479c963125e23cc4b289670b1e4d144b8496791e6026c2858519049a45224b2c09b045208744b24947843a24bcbeb858f0196249e14b89ce91e7258c04d892f0452009c10e8019128e23ec47c82470d1e053c48b88f3124e5f5a479c68f0e0e37844799312928f258c04d8229043a251c4ac8965848e41ba4a3c96504ce24bc96e87c512ca21cc3e58761013624bc132894692cb026c10e906e92c7087c10e8935865607cc92f832c813724bc10f821d068a0d2449a809b11f524be10f821d133624bc19b834312ea026c48d492f933624bc17d8309061e25544788a1104221c2cb8a87c70cca12944fb492f843e08741148963048e25d41958199125d258e4cd821f043608747fd904d20aa0b6c4aa893d14220c0c4784941928224f44b949518d0e1a3434796e0929f1c1cbfe92dd1159253610b87ea928f087c0c286b702764f2249ec21f04360c344cc47ed8fda517249dc4db12d124e626a890c926f3fec133901a92673444bb0492f894e0b3a496c30905e124a63839842923f1c449a94881916a22cc19c88ac90db5d14436953e845308a4148888091eb0cdc1a188f891d7129c28e802b24fe245c4f888eb13fa22bc501488784265d4a440c8f5043e221c375821d043608a4377828f03fa0ccc0fb891f0e2e1c4c380829311aa220449495b903aa127409d82d105f624b4497893512660cdc459493593360cfc4ac493388420cdc4b2492f93260cdc4b8492d925a24bc4c98a0d13e223ac4a88a0b0426468a494c929004e0064067492991ea087c44386eb043a086c11486ef051e07f4199871305264754ae1850b0a3208742d2976091eb087c44386eb043a086c11486ef051e07f419981f7123e1c5c389870111ea0a4c46a850b0a32006449495b9093a169449981d308120b1c3cf83c3048524ce4408335043e073c16982fb125a24bc4c98a0d13e2254450583650c661834a73492f8842260c4f389e5129625941aa82132a7e18cc347894d0f9a000c2ea8896925b230446588b5119e233445988b109d216d41aa953f0d1e4fd2494c21f110e1bac10e821b04521bbc14781fd06661c4c1a94923919622d445688cf1186233445992c509b64c34b3a4887845223d4149802700324b6c49180cf110e24a4249850b0a320a4c2d2802711aa0fd4202492b93da24344c389f70176359a494c50b0a32169400c8027019e0874ae183532ec1221e00c8027019e235428e821f0056086c10e93d9104e51d410381f303ea07dc24e84ad308a600493f92171a0a0f0c12182fb12520cd444388b5125e230a443c92d06c61f2c3e0892b110e27c421089da910f24cc501897113fa135c44349338e1a10844f089e52dba2392495c90b0842245a494c92b13e2230c4948986925724ac45a892f9156231cc1688cc925724ac496c9830842264a495c92911d6282cc1689fc92531c34ba984210f8e279447286651295249693f92169247235414989a5117210844da49218176440a48fc21f0436087437686ef05f2080414748f786765ff247ac229052222f411488f50526273a47ac22911aa10844e048d581f6173465e41eb83d6221a468c63511a122be0a19598845324a41149305053208a4457892b0a1600642cf9810915f22bc114893312461c4ca3a84ed125e24ec46a84ad060660b449a48af845212744134229927a23dc49b8493123e1a3c11488f50336248c383892112660da43e288730f8624ac1aa850b0a3208749a28217128e4dfc49c85a503a622bc496858f12060b1ca5284e90b6a5ee4af6893a91ef24f447b84d5125d23de49e8923124224cc47a93110b1e249247ac93d045223d41a98493124624843838937031e13646b588af126623dc1379310925724cc114894f12c624ac249835292c7006401394d1129f4c244a7495f8e2222824a7c0cb115e24cc4958947a68a4dfc49c8421125924ce491821111a924ae49e8937124602d4490892b0b1e24e49a28d6711e924ae4918707016a24840ef88f5114f032c49f424da68a1692114c0270032251c114894f019d08a6491894711ea08344958921129e0a6445785d1017608a42cf893d25ba1f2c3a089328453251c47a8921129e22bc05d892b05323cb4294821b1db2151c10f8f05043a) (q (ReplayFast.packedGroup 6 0xd4410f802b00321c2c48c830f0c465ed2249c09b076223f41a880270032033c39e849304520384116851d005620b446087cb0e8222e44458187031e01e44b6895d30562492460c09b066a5ff41b1870b12820bf446c48b9817608a4070809b066a0d6c3b08741036e222c00181f102da2362416c0bb01360ec447e8351004e0064067873d092608a4070822d04ea1b642c3895f05311cf6249822901c20d6c10f821b043a24bc47d89590176091c35a8d591dda3b540f882e102ae24b44a144938426082c47d43b184960ec4109899a8763092c04d83b112ea124c1a58a071236063c05d899b0452038404d83350e7a222c03c88b90f961d8441648b981360cd410d88e706c51cf6503891b031e02ec04d83350e7a1d6c416c1bd09ae24aa1d8c24b0762063448d9345122d0ec611480e10d6a000c114835b043e086c0f88157076224b44aa46b58452091c04d83350f321ef4289c27b0dbe4c2a1d8c15b11e1092e12589170d4e08b446088b50e0e08b404d8335268a4dfc38c88ad129e23243e2868d09b221cc35a424b922e22e4116937f268a170404d83350042144c461895111f6263c10580bb031e1364c238759105a130c1e7824b132e1c0c1d8860d130d230e04d86a706a61c6419a821f043a084c38383690f8a21cc465891311b635ac35a81870d0e0cca35ac8c30d69236e353809b066a136c49548cb84261c1c04d83350e32230c988904d1271230e2c388a091833444c3648b98d4e3444116822904ea61b414c48a98d321b2239bc63b0cfd0dee25192fe84971c5c20d841703ee13d425984af077108b648b809b045a23f41a8824b22b62692125c0270032033c1bd809b066a08a439b8247273a1e643b0824b125e23ec10580bb12f206da125c37b0426092a39bc51d0056009c28c895d12c2209c9ec859f095a07cc202927f242e0fd2125c09b066a08a439b82470daa1c2c9ce87930f6e4c2c9d6818d12c62462116d34501360cd4114822d121623ec48d8707129e1f0c3e283530f2221cc4868493273a244c26a8267272108b61bd809b0452147410f802b004e086c10e8019045a22a41a980cf11e227dc0aa8311092602ec0a184471d763b2475c8ebd1d9e092c09285ef0a8e14a4a66422d86f622e404d833511820c4424988c30f321f2c4a780270032033c1bd820b04520384001835b043e00ac4c780bb09b2063c929984706f2236c4bc81550ebe056c75e873f045a222a461c20b01360cd43b087411186263c05d84d92539230e11480e101360cd410d80bb1116440c03c824311d20c3c49596db140923061a9809a91730dec04d83530926242c4f38983124227821bdc37b11724d14465437b916a230c46788c101360cd411488ad06f60d4c249894f11921f0c26c910321524c42461c8c311ca22f239bc09b066a08a4123873706d1239645c88cb0b3e08a446080e90006087c2858027043a0064984882727b222d445688ab040e07cc0a1984511660634472879f019e1022472c49d04520d6ca3a84ad119a231c18193789173239445c8923119e209c9ec9475115612742568207119a230c45a936b118d248e4618923303e2332491c64b116a183449188ad115656e41088303094a12b4c1688c6924722d42e887050d4e026c19a81a725ba248c3e2849310e6498c46448e5884226948ad89e70e0a260c04d833504265ff43e3887d11ca252c24e89db085227924edc4a513b5252e8ad89e71296607c4f2494b93b60c0c10f821b305a18344ef88d71b42252a8adc82727b251d4472849d095a081c4f289db13064dac4ef513f848e5d9c98e50a98f2209a49ce4d9b8336366a839c0732b61413626c97e69a9f5d2492c8d4f2e1a1bbc1e093d09a9f03c4ba492591a9e10627e8c1a50d4a4f84222832e9e0b282c0e94de18dd64d1a1a7c199069d366e10a91f29aeb413413390a89acf03e40174945814e013c1fc80d30a7215dc4a24cbda91a0e8221bc121086d321605196ec8acb1be4377867c8ac7030c08c44f78aca13dc2b14c71806a535a5c7c54b30292c5e8f491fd0e3609d4a6c4621a40a1e920f5c1eb0a21006e00d86209563006c5c7443b803610ea52ac01b15610f9600d83e49057006c415419f8036067a507c01b18e1283600d933a9417006c99c4a09803660d2501c01b3075280600d983e93fb006c97d49fb80365c6a4fcc01b2f2527be00d973a93d7006caa149e9803658424f1c01b2679277600d96fe93b3006cb8349d58036565a4e7c01b26c9273600d93dc9397006c9e349c9803648924e1c01b24d9270600d9362937f006c95949bb80364a6a4dcc01b248926ce00d923c935f006c8f245ad803616b24d6c01b23b900be00d802e8a3f006c28f49aba61a1ada4bcc8db11f6050c4c348ff91fe26bc4bc9103137526a610897cc9347133c68249938c7612c4a8e498d83fe1bfa4bfc21306d523de38388f68ea711843a9497780ea366a4b9c30b13d525c60998d7481a3029c068496f82c23212410c3f7104125ae1a697c092d302949c943e98b8a0fa24b3c01b04ea08a49554965ac2e5e42390c0450e4124ee1048a5492671c1cb3a47ad86b21eb247ac4692f61229e07c971e910318dc9ef469d8d3a5b12126c2fd2bd5026e12693090135093604d9305110208a413a8299049a009c00c80cf114d220610f821d0136) (ReplayFast.packedGroup 6 0x469c7f5845d237d4d1e7d0911108ba43f299fc6450c82147a99eceb304ce38f299dc19f09a14ce624492ae959f18cc56753298a2a0ae22bfc57f0dfd4c86252968ca637218ca55530f8cde19d437f530d9d0a5eec8ab530b8c921bfa97fc5790a3d2996012816a94c73cfc761846f1e7122be5188a65115e298a3d6c18f0f594bee37f83330bf6192297bd3a9039607148ca52ef864602b4aab52ab84ea08a41b086c50b321684c28851ea48b1afc36286fea44b19c433c86fea28b31dc1024c29a48a05ec91249cd935a27340594b6796ce0cf46144baba5562eac8a7865b22812eae32c865f22892afe5d582fd157d4bb632c9120a5a716ac34a851ea5a355cc42952c5940619f2959c0bb16bd4aae86890cd0cae4322592c6590a4a2c92953c6cd0de615544d9529f878e122c1e646cb8d361b2a94cc09525314a7605288c504b14a6e0579512a4ef028c067512386de0dc48914bf1a8362fc27decfbd1e5949b60bd81731fcd491670581771ce548f68848fa508c6443a912c1731f613e1672b9743219138e671c81731f094846a1885fb05da376c28f51f3a86208144d798548d97188c38786ca9ae7282c6b951e783fa07dc0ea51e58de61bac33e5037a3be40dc5af51df868a0d0c5bd448d891a0bbc0b551dda3ba0d141a18b9aa3bb320c1a48b64a3af010c7fc51d5a402480c472876e901702942c1880b24e1473e5bb834318b546560b58204a327151c809516388e250ea8aec5451ff1446688d912108aa44628adc6c1309142a62949083a93241469088858a097013c1fe80d2a06f0d2462f4ff98a4e57327fbc05b0a8e52827f7cf25081a3c8a7dec6591e613bd65d78ab906062f02776d6f901a53b56a8e86810a6e280a75ec12b005d371608a810d04093686294852f1ec9361e4d986c89b0b58541694d7f833e133a6b8c82b099531de097816a97db2fb4b288d70981731dc17e8c0a8def1bdc2684d59a1fa06c478a4d118a6655da602c5792cc52ef61818af69547314c2108c5a940f281c7a282652105281e133826f1de928162bf83f493cf20ac2684435824206c401d84350e8605324f2c26d13c309ac7ad49df87c613324edc1a113b3067401749a5815e0fca4cbc4ef09da07d49f6498f85fa0c0c6024983ab525b9a4bcc9cd023125d62db974c92db54c4b744963a2e635247564961820e39ea4afd39125a648e246ec3bd11b9257626d891892b3183426d86b692ab270c4a8c967051d253e13f8d908b8b07f492391d70b8a10724a5c52523cd227620684228113019c04480651139250e08b82049283589c222493983860812497c92f12723f842358fbc9273114c22a8fc6925f5d5c7f7492d8b82106c3c196709257129497b4925ac0a3282491c30913b10fbe1f883ef0afe133a490c63b09621a0a48dc16d036d246638196728747083419c83a3254d245e3c193589217103402e9433084d23f610d86bb0d821664943851e90df1494437861491f71c5c2578dc4835300d408397a4823b04740d4814c91f315e412d88e99b224b2a473c4fb07a9239627f84fd07aa00241d0429d8bca0a7246dc5ef054d236601b9326919f00dca5648cd804a097a21ad203100610d223dc47b1196514ca0348cb88f62742464c5332f3120b64168b7a918f016c63848c386aa038c494821329c1230625c845719b922f628a85070b4d22e63998c70916b004ca5a48b3888e17d434a86cc916353a42f048ad86ba1c4c34d8b8e91570e4c1c880130a060eda452c0e32651224ebd68ffb04ca3b62416d71116bd2076a978aa306762a92403c2c9100d145e44987c1111e206428b473d8c6a596a373c5df17791ad67b4849384ca427a1d8c5970b3a147a170c5990b42280a16fc6250c3a147a16ec1cd24290a7629a804508b240da125c2b9058654c2116c2b9057654c2072c09b066a08a412583b1119e23f41a888b5116622b4106818d01ca1ef43e592952615039611482dd01ca039c1d8809b0496233c1a888ad11fa22cc0c68247116a08340138019019e229419a821f043608743b0881d045a0b7c24982e1053a04944588da1127a231c45593cf1199124e1d8824b119e22f411488fd1166091c13a821f043a0a64137859f20a10b861d8824b119e026c1a888ad043a087c19a88a5004e006406788b5041a08a447e88b3048e063416e80e701ca08b416f80bd00221e8c38d8771117a086c137822109f20a9417097b905b64002170c3b10496233c11482750b3e0a6216fceed036e04ec020811f2fba1c6c77f87712ef508b61d8824b119e23f4459809b066a0d444568229116a083417d83630f861ed49d688c905ba036c1168275117a478414c42dd8762026c12588cf06a222b447e88b3031a08a412388b5041a0cd41ad86b505ba0bec1848363115622c43e1815b0f2207c4373827a85bb0ec404d824b119e0d4445688fd1166063435a8229048e22d4106835b043e086c10e849311620b747fb8d8520960b7c0f842dd84520d6c10d821d0e7a07c417082dd1ff11cf610d821d1afe0b6c6c344938762026c12588cf06a222b447e88b3031a1ad445a820d04520d6c10f821b1b420bc4463815709ce07c21d8c22901c208b404d8335004e00641d888fd06a2033c39e849311f2091c41697fd0f861e443da827b275a1b7c489930b030e4b44482482d8136))) (q (ReplayFast.packedGroup 6 0xec414b80e4af9b023c045809101ca00ba9b3c59b0b2a0a5c072851e86f3082c1bc4a8584164d9a0f1c20903c520361048a8489cb139440651a38602468a6c5c3591b155f2e24f982ca9f30674c1e472582ba1c926b5c3431ad506ee25281baa443135c91052f9869a4be26ecc35f1bb1273e04d89ce93975a744e55361937615528b5cc6b18da18346314fbf9b220ffa6e4cfbf26c23722021c04329f20e027dfd16b22e211bc7df558d85ea5a744d7541fab1a086c178516988ae507c8b457c185e20bdc10f933e93fb5a744fe57b9999e2c0c1818c5e95af0c0c17f8ad6af6b2c8c17e8c12af630ac4196432f8bee0cba195c2af06550d9e3838366aa8b27a413048438e0e551442157ada86256a2bd5c32905a95e96c288d70a83716b424b532d867230e2951c08d135a16b49dd849a84c302b41305293a526506c951892e937f166c38889bf13664cb2ae1c7112862086cae153dfa7be1bfaa4ac04d29295e7606080c7005d5e66106836a92570824495579782a2054c01752fd82ba4bf2bcac21501960462bc9c70b06c95e4699f8554acb7282cb2d578f8b7a16fc16f8564af074f8422294e6a50f50c49435779838e3712bb0d2d52ec21012bb3c04f29c15d866c88332a9a70fdca6957598a4a3fdababc19f09991bde0ff86f6ae9b0994717574384d6098c77d443588ae10d2ba0d0c904d63c5ab9ecf2104ca419ab9dc1fb016626ba6add4171ab55cce5058d288eff026c3bf81d4ae3f0cdc1a18b52ae370aa419554d1888a2252337c66f29a15c668628e572f764332b88cf0d04ca4152b86d06f04ca3caab83c5370c5159be352966eadff0d7c4d7802f040a04cc17c429d9e423cc414e8f269df35eac13582631df1226e1e0889a9b1314dcb614d5b9ab609946c456ef804a544a3cdc0e90f355bb606596e1a5aa6092a38d47113ad5b7e0ad89a8adaf11bc9a354d19bb60b7a8a2d2d524824944a68497192e245128cacd9923295b3e385976ead93317c6678b0319763324b6f8b7a93df27bcb9c56c5a20a4e7c00e83baad8761243144ff9808a3fe2b5fd06104ca3c6a321c6430aa95af628f93dd8c864f72b5bd05704ca3c3a1cac53907295ac6136826720e14d263889348ad5f1bd43674f29839e3ca2a7fcf89213a11bc84a51f78a8e47dca7f4ffb84ce09b47fd56338a523fda71fd6331c7d5aa682a8267219d54b6376952cad4714341dd569786a60aa41995695b09636eab49c0451b4d5a3e33e94050d055976294965cad17099c1368e2eaceb40dc0cc95bcace7071c18f8352acbb00dc93d54ad806e3fda794c2c12959342ebb0826b1a1527964f28f28acb7276c1a956518a06143c314563b815e067c1fa56398a0a1e7ab19c2631cf11f563ea9254ac5f38d42068e32a1235e0c848561ba01e43ac87b809f8ae2027a8fac3530576539a04fc09f081a47d4aad5615a0c6098c8675001a002098c80d5611ac4e12d2b07ce9104ce38ca616cb4f2ec12d762c0825a969f30b45ae8b4f067e2daab06d0df1e1e09a482b56058b021bfa4f0c9e12285580e6f6826f1ccd58061358f1cabfb09b41378f0cabe709bc86f508b9ea6099484555eda3ca6174c0b55e786be579aaf5c26f1bf1579e0b49639244d5796bdc826f04ce3bba91fd23f22115736282839096bb0cdc1a28b5c9a0720745594c3f987e340a616c34306920cf461655c3846e566aaded5bd18be0cfc60f55bd868a0cdc61c55b197fa2c0456382ff15c956a6c2485fb05a9566e2ca859b1366523aa49c6bf0aea16aa5fed49305fa0c0c5fe545b96062b94553910315f9515ea2d898f2d862b9a4c7c98f28ad56660bb817b1c09565e2bb841aab1b4cfc17a558194ba29dc1268a48aad30144c055567815a579aab1c02504b15456a8a83528bff02b412f443fab7a10fc2ff555d8e1219a2aa1c3330d3e4f324ecc9d923e532160268c84aa830aa41a9553d814a5834a0a413985760b1c09c552f8df21bbc33f4dd59baa489a9f6c35d0dfe482690493eca9cb5394aae55298d3e0ccaa74c6f329d148de91b8d5caa4f280c33d54cd8e22533437f551585760ccaa85cddb0b494ad695a867d0c7a08ea506c0c1141952d62c094b4a9d3161499f54e78d4a580aa71d2ef0af259c410251d78a8a475aa70d6f901ad536e0ce8205025e0cca28cc5190a161692a6cd215014a535e1a5825894cb007453254d1a0e60eeaa66cb8f077218fc4df54c9a88a489c96b54b5864a096aa57d85124fd52b61998352a9430f7c20d4de3a6ba378c1db549f9eb219647ae5443a88607dcb38850d30a952762ca87110b361afca47d33f0dfd5236379832105e951e6185946585be19f2a29d073076950d631e830b004550ce90389c0a83f11b4497541b925e11c494953f5827200ba9f8ca6114460bf452653ef8aea4fb634f851ea7bf4cb4321851ea7231c0c8264603859a180a613d3f12722309a5f8cbf1192d4f761d58554a7ab60dc1a59214856f0adc19993cd8d46147a9e5c361171e4922936d26d1c3605dc7544dcda78637329e4c82b2d7d4f1e79f86591e754ea622d84711ead4e8ec2894dca70f3b0c76984591d914de678b86571e35263e4c7830117c94dbe9d79548a6d70c8c0e38352a6cb4d94236846f21c14d9686d847122214d8e2358fa0a6c3119c234846322ed4d765c783b6a6a7) (q (ReplayFast.packedGroup 6 0x2522487c6ef121d5bbea1d8f3a98371bbc2aa48d38dda234a60acc15183618d469652b1a56254d2321c3af0c855916220927f2dde5912c6ed249051d636e94385ceb09b298451b833914b11eb65bf8bc714fa33746008cdb309a03843d64833867620cac6cc1072f15635e4d986cc8d5b2b1408386acb0132e5c51b842117110be64d782f8afe3120c3f751ed8d3247b2bd4c4db16eb13545ba46ad9e423cfc3568f34a6eb14d4299852922f54cb653c8ccd084232c2669cae516be3174b658be2982f348c6808421151d2e962108c78973f510c3328c1695672dac5d28ab328862e7a540ccd319da108454051ab896612bc1da517799762dc426c8cb4a2e761449415165ada6590a3a9d80922c9117e22f8752a2cb459422a917aa2c34cb462f4aeda37e45cc22c91a695b355841f94ac5af5239fc22a8e8688bf117c562846b22c12b1622f97f122e11d4e9ba875322ee11348d541eb958a2b6457781eb15d962960cd84cc92ab0abc4aa57c9857a25b449757c588021044682575fb14a2e62902d20512ad1bee37986f90df64f7a4d2c5771349458622a916092db25b4a10571f971e147a9d4c1c91dd91d8ebe287631fba11647e148cd8b020ca44668d78a70f4e1c9d497c91e7d59beb8f975f16c14d3ea98934f242606946a082af2cdd635673b8e1f1b5239aac69c65b0cbe3d9ac68d4210d4a5ba2c67cbf318a20bfc65158cd86a60b04a735573aae61dd2af1c0172bc55896b3892369013539c6c888088c7718ecb1258cb89660f32c64c30117b9631e2449890b18b2d9463e84d91905630e51b8a8909b22a3ac60c217317f12d427a58bd98220bf464058bb890a3f02848c6392121354693f8d50b1735e3c2f052b3a5662972603cc6d180e0bf458851938a8a464ac5bcc5f16060bf45ff47e38e0e1f8ac5acd91080162ce14b80e52f1e593ac58cb03068a2b9271fd68b1c7d58162419700a6cb1f441c046218c42553a9b1d3651f2e4d8c7d35419a8325814ac94b6994ee0c0c50e4b4381762a865508b43154a0c045b44af999722be41818c54815702ac1f957bfaf7e444ab9dc2012e7562be8ad86bb171e4d9ac56cbb1048e3082c49c2931b2160d619f8345184521ee43d86609aa7354c88056a9aeee437ab0ad46f21b55206b0a826d2d514caea3790c2a1f7624c579833f15b1372e6e590fa9a070b44a4082d695c7004c1dc490b820e242a40ec81d1a062bcc19c8ae296b72d6cc1a47b1a51a4cac9384307860e1ec411058ab961a62a650f84211609629e5bf80bb14f95da6bb48f1aaf670864bd958a589462e52972c71925c956dec2995b6b14749fc9f0425584aa0a3ac01c5cd0da603ecc0153cba55e4f2c35c587fb0fe3e5c23490e0b143175c27b589f839e0352c4ed33f05ed56deb1383b32b6e153c17b589baa0a5766aec8780b13353c4a824f3784de3cdac4ac5cd3129625e08f82a0a12318ec1dc506da12209b4133906cb12b03ec1475893868a0cdc57158918dfe2e3c324522f802648ba296c5270a5a444ac47c1f70d7161fe23284671f4d5806586858f162125064a09420824f5a14ab08129024e37149b955fdabfa5804c3f5607ac0e31a2c46d6350571622e05280d6b1130e2c06480528c33029c1ff4613868a21b227cc61909f2184a3a2c7450009621e2c7870520994de69bc8f1eb10b0294c41c2832de1620673186ab1ccd61fe786826f219d60d6c1a8c2b0682325ac3ed1f92e7d61ee1358f64afd33d6413791b6a97b5d8c8a64c479e7609bc8bc4b578a2a5fa24f2cc4716ae52f464149e193c209bc4f25879a286175c8a058718c1a210a623cc4716ad61be6928b990986347ac35c52930af151cabe584b94be10846304c0d82b63032c23c4a11a5961166328ae7094631aac21c58f1905342e29991c290e35f5c6854839907221c2c1fcf811eda3eac04f8facae270d1cb89583d9b4a1782227c44f1e6960ee6688a7d0842337ac1acb5b16d15c3e2e6970eb05f54443c141df8e06077ac16c3a707ba147ac15c783255d134e0cf84d2b047026c0e784a6856f067415b58179056133a392c42f0e495d6e1af9635271953a637c94e896cf5d6c5b357d5afaa16a2949c3b122d316fc2aa492fa52624bc2379168b02b10b43924d558e2e3552befc5371bb61aec2d255f78e1e19f2ad3d5f72b4e5f7a4d1c1f3134515fe2bd857ea61f16042be930eb0270d7c31e8ddab02360446c85801808a6002ad3d5f72b4e11b48df52c58e1e4b12a47c35f291d52461939491057160469d79212aa830b5caa082d2af5716049c997ab04bd601e8b68fe508e246e2c00c03d00823b0a5cdc09b01622e6c938467b8de61bac33d57f188a64692a7cc347183d180eba78602973753e40174b5796ae2e6c19d8b648ceb008cbf5466f8cea19babf4c5070b495f9e0378400afc7275420e44c5898a1002befd17b08de45cabeac5370d82376c2d357cb98c633845838cdb06f71c2c1bd57b185e619043144beb951a34945cc904d1a3d23f608f8bea891b01c42464089803a0222461c5a111f913a627488c286f70c0c1bd451789aa145a02fc36f00bd139610684e4a3471c0c8d14a0f8136283aa21c2112f951c96104872485130a24a21411d8076047246bc70b11ad092e2fb824a8ac703ac2b149df8d3e5ec20d1c1a313bd4b9e0b092e68763) (ReplayFast.packedGroup 6 0x3ce0798254851307f4144428d8afa0a3275ec21f1d79476e10e92fe924f249c07249b581ca0a5c4da49f181ca0a5c4f85161860250e2354c7030d513efe9d08fbe86bb0d7497d46658602199221fc507087d273604689cc8abb14942ae4cbd86de32f21bcc35b06f141d6a0095ec9b9b1c44acd477f842a1dfa6b8c63d28f1305e10d91f297cf087c9084a93894a5b7221dc5370875299e17e96de949f0bec6e645b18b6216cc3b7481d903a3cc21e8c4e507a2293c29c838b15265e8c11e8a6705312a4e27295b894cf209c27785a52aa6623a527c4e52b722b44bd1808f079928be2e689a387525282469d1610a0e4a0a40ec26520e9139627280e507a2168438986cd1366234c9ec81f50b3227ac34a869b121e24540fb8d03103a0ef4bd2481d8532644c11e83a7051e5524c1b84008d5b39a422a8e5e89cb12b41e880e505322d5c13a8a9309ca554c13f85210712476c20080b124e23f442208d0508164ebc1e0881d28de53d411087790eee1ffc43184250d5a446c13594de903b4774c8d943b1cd63c8408398c289cb03941e884ad05322a4c1b097eb09ca0ff41fd9547024e1e0c1dd992a89cb2d5cbf584ad07a2039414c8a93303219241b0849d0b0e5ca417d8241047a62544d18539077a0e2c1fb81e12d42542cc7e8d71051e1c0406d81fd0662293c09d881d2e1a2f9c272972f145d293e16a829b103a5c34c1f98fb17ce5bec53384e5115e5cbc5274be7b24e2f9c60b58fb99fe649cc7d49a3853208f4c4a991331ba0eec37786f50026007427998fd13455ca624e82d71a0664bcbd192832a620124c91990d148e5ca2c86cd1f2e263bdcc934d1f9732320468f8d211a4a1c34826581986126434aa04be7905a4134c044a9396ae085c96d981b032a1bac377927f12ce2a4caa998190712100406298372f9a00bc9dc8073078d2a4ec10991712a208f46814a6794ce2a2c514944315252ed61818be6957f2afc5da43a9875263aac97c38b2f454bb6995946f25d9648ea3799232d6d64b60f0832d169d64aec8982d6b253432c0da81b31d7d649e4f2845512c16496bdd8e749ea33b347b1845d1ea125561588954b2474bb413593c6a3b7551c1fd97eb014a4e849cb878323b56376120829931ba0f1ac90c299323f08cc147591dabc208049d8591b9cea446c80b989b228d6466c0c8400b22f08bc4a85915847a625414c590fb1061bfac0cd271016236449f09819005e0ea49d759098b325aaa865cf95219606c47865725a3a643824a4c217141d0f461e889492a9664241e897251292552c56897a2b21301241e64949895a520cc8785a9122a0f449849561129248bcaa5990932220eecc89c241078d64463c18298b2135e8c0249908b21f16a41e8930906126436bd180493209642eb9d82f4b2132d64c158242a5db4bb488e53878af25aac98b4b5b84825e8a1e8c5a90e260f4416b8309117a4e1c29c951b07322b845ad976ca70f0f4456882d687a30b5c1849483117a16a438984ad0c920f4429c83990b4e2b841ae8dda919b233437f43d1917a0b5ca4184ad0b5224542208299048208f49ba83c726120354c1783bb00aa60ecbcd83d1270d60bec17989499ff3484546842119fd641ec258298b20b090cc81c22f053124563898914afcb50ec7905743a8763c3a146c28d2ce15c9698485a8ae275d0cb865641845e589a92ec23f2c81488632c894a8df71bb437d48a7811608d40b288a69ebb14e41e64f4fa7de0cc2562cac524b93b2e99f89ea973b1be44a84b5b83e613d25acc3c7288a090a54acecb1eba11747a74a6989664f6a52dc6e310d928bec618a2f14d25c9452d860d09aa136ca3f8b9c945f289c67d8a251456488450949e59ce2041c793481d93ca2d6440e8b5b0e125cbc54a8421149e28ba54ad7e5152a0cecb898b54b203105c20c86ef1a7163fe79581071ce9296e51f8a8f14d6296c54e84d70745612e92492af051d285ec258c6889cb289450b8a2d1436289c509815f09c92b8600b805115c163f6a62896d05a95b36b668b60adf7296451b8a8714465bec52658fb947a050c5154a4f8e125d4ca2187c70cca293a696cd33085e34b2899d129226641bc04f9016b1f30e9c2e48416af4b08f42aa46f78a1e1bdcbd2496192c23cc2c7bc4b331ce106ab3cc399250e59e2c7accd715061084679558393aa106a8daca3316ee10845b751a1894618c40ae9583090133c626b8cf09fc73f8c8da845d23414586a9b819b22c163ce2108cd694d329a451e96b3153d63c60e581c51b31588e00b9622b1df50ec88d58ed842e074ab1dc1fd083a58eac75cd6708395bfe6698c54ab475584a62941aa94300bc6b394a0a8a70abcbe6535bab46514a68ac46b28752e7e69b84211a292a565cf935a8e4b2a6c54a8a3d0e4a28aa4eec9dd2dfd5d7ebaf8aacb08f1294c2347458e8a0202b99c1532e6563a65b68c9b09ae327aa94c1f32a515606ac08a1cae2b5674b8a5527857a3502130c7172a4d075e0eb927304c1639e0fb8148b05760ac1e358e58af208742a9944527de523aa7cc44522e60b528b0d2832a6e143c4f35121890611126afce7b229e357c8904cfb963a28b42108b34905b33ec54484211a390d06416916129f20c441a0882cb1c7316c666834716ed636ec6d86fe9acf03d46b358e180da1072c6fc41d01ea)))) (q (q (ReplayFast.packedGroup 6 0x554a621d2d7051e6254b804c118a6248a2605d2d524824d6a5f5c6f30dd65f7a5f4d2d704852e5618e93292cc51a4e3498d648c1f14943074af39d625e1c8e046a1a7c249c412f86a109952b3e4ef851e956714e4a8d4a63afb65f62526c2212ef6342a458c1b109c5183e32b860e8f5b0814b1a92fa8e571d4440c92df27c6590a335c6332e4119961338f008c1307b4084437f84ce419a1b3d68b1cf10d863188ace835309040d4429d8b361654bc88c0a83f3591495841a9853a0394184830f06ce06a429b86c10d76187c14c8ad132260d844e198c72ac906a61b3829d061e0c2417d83d1066a1b1435f834d058e0d4427984ed03f21274256823d0532644cc02937504ea2e3c1dd8055003a551caab91c7279663741bf95a70c1251bc11087710ef247a439c91fd204a38847b781a91ff91826a378a6286ff1a9c072980930761684682851f096e0dfc05d8a8714c2293433587c706ed0dfeb77946f1e723b6c6f884dd2a0a1cac41f4367853a0c3c5ab970715a20a742d4830f07a20b1cbf58b570612039424e84ad047a0a64c89836124920d9c96d821706961bbca6e980531ba0eec2bc9593003e52121b3c39b066a16a4bf58b570b0e0bec1a9836726fe1e0c22083fb125e0dfc304946f1b9918265308a8f15125b7c988437fb186631468f83770f8e20645ca8d1a86cf0eec00e801f2a8e628c682429d86ce0f1c2ee80e5053a0eaca1889be853b0c3c18483670b2a167c35383c70bbe1774149823d0ba24c2406a837f0cca4dd430482c7057a2454b5593872a6e59bc14e4665a85e62ba304d70d23da131627981f922a50dfe1b3859f079a0c3c98483090b2a0f1c1cd849d0bbe1774149858705f650c4c57837f2b3a131416382bd2d5629f45e38c3b01c2629c36c44c5878e62bc2cf83cd261203542ca839b093a039402984c5066a1afc1a6924506ee62442fc87c70f8650e440c87b50bfa5bec97a8c108bfb2f3c62193ad1a2d1316984891505aa0a6c3d6437f990231ec5d98a6115d62fa495c90a116ca139cb7d80e12e5e0a6c09d881f05aa35bc1a6818d18490d9ec6594e5268a0f3425683c7073612742ef85dd052608f42e882fb06122bcc1b382cb058e5584917939f26e60dfc26294092a6e143ca4844c58cca2acc9ba8343053b0a74c6a81072d2a5cf21bfd3752b3a17441bf83451126356cbe984c50a8e157c42788570ffe10ac4b0992713ca182445883730d161dba1bfd1dd2fa6224c2a3855f10ae1f643ff837f085657b4790436786124d142ce839b0bbe1774149823d0ba20bec1b3866517d6143cb6285fc97d718a4b86844508820b5447cc8f923e919963328d251a360cd4b69971486cf4d142ef85dd052608f41b3850f2d8a50c42fd95a906a61a7cb93833286cf0c242ce85d10b0e0ec4314853f0a9e5ca417d959d0e0e0dac3e38819073650c48ee98910d0e0d9c77b94b523ea2fac5cad6fb172a136468b56fba5ea590c5664ef7a6ea51bc88e8e6b191741442af4af3a9ca4d141e684ad078e0e6c24e8293047a174417d8af302760b2c163956126ea4e7c9b98c8b2ac24dcc9ba839b02764284917850f0776102c9bf953711263bdc21197d30ffe151c42b855e99175024b7d4af3a9ca4d141e684ad0b3a0f1c149823d0ba20becbd286292e3e320c64b8c8b15e62dacb86863130295e962ef85dd0ba2161c28796c52f4a17f62fe82c92f5917f6b86860130a217f416a81ff2a295e96a18939123ea56a2b8fc59d078e0e6c2ef85dd052608f42e883b10c520e9c2a7971f2e535c34222844105aa076c1a9571f990231ec6378bb315d650c438184e70c62590c2dd835b0dce20643438848ae1b5e6c01b8762a9cb632ca724d1b9a4a2c8cb218d1aa9cb0f341e394e5095a51dcb839375291617449a296e5245e0eec20594f504421de43ff8422adf7428456297131dee224cc93978aa14331ec6408a6115d60574b21820f21415396a3b970706120f341e38293095a522cb62947726ea4d1406a91c72df60aec1a991f50622110449798a72876088479f8f0729ca3cd29c8cc811906298463e939116c95bee06a82d52f924774c5397e48ccb5b7c6928a8f1646304c38586650f8e25fab6fc2110426288a3b1d3750ec54ae66408c7b17d22bac95c9642adbb32046418be915d62d944848c24a5734ae417155ed820e39aaacdd25310d629ea9d4c0d5009a4ea2ab2cddb2e3d52469bf83baa90b014cc8c44c5b0a252bcbf898912bc61312a3cc0a101f93dceaf196848ec71d8cc2b8f72a8c715d4c638ddaa2a76144c4846458c8a0212574c5712ac90db61b6836f22a52a96ace8aa495972b2c574544388ae435a00dc01b14060212804d2870475306e1de841897471bb460d4a3b89aa28ea5d0cba1172e13545d14da9a19a430c7868da920114fd650593f4a543084c9508108a873133c6bf84cb015e4d2c1f8482b8dfe15544154aed940607ba3a9c75315d936c66d882d6a8033e041328ec0a5ff048422b940ca10f1ccc0058080962708fc1e6467396262c7c2108a228b4752142d186730cda376a6e6ce81020e3ce26b8c0512f45025e04b8099210d302e1af8dcc927b24f46b84983930622d25dacbb518152a4e3858a92a5f702b4a4842b780560ada908c53328c547ce18194428c871724321463b8e2e18ea12ac7073081) (q (ReplayFast.packedGroup 6 0xa5c2d480ff0dfa035c0279375124a406c67a97551cf122aeb73899b0a1a55bcb73899b0a1e52cc05a82bb045a22ac1de97c916c522ae15d88ab2f92326a4cdc3b7095a0eea4c3d6e704320a5c2d4942f095a0f1c63b9766897b4c1425e48eb8d8a1afc2cc93de897b12f441a44c9afd614e428c95532a8512f6264829105aa12f4b7088ea9227364426848eb86a6086496a9739259e1bac61194e32ec112f6264829105aa030c0658353097a152ea7386a525e112f6184830f052208f426484bd05aa032c1a98311022a043424e833505f6152cc8984ad2eba23aa47fc0ff12260a5ca4888ff0f8e0d8cbc98be091ff0a5c40c8d1b0b1e2c7c68c8d2104221caa475c39b26ea032c05a80ff259e24bc38086ef11fe23ac1e783fb12260a5ca4883650f8e1f2c40c87c11a3661bc2c796fb1a3123ae14b80ff07fe106c2c397eb0776015447548ff8f161e3440c87c906ca31ecb7d8c8091d709cca37872f1d0639147108e7d1cfe151c574454b819603240618115021a02d419a84b511d6371447f81870906032c05a92cf125e1c0495c40d98a960362489d43b19e923fe47f8f4e91d723fc2d644bd85aa045408680cb06a60fe496583fd0192030c05a849d066a0bec07f92cf0e021bbc20d88eb043a0914ab792370a0a14540ab85ad0f3e56a41de84bd121a45fc927918b237e5eec758490d852e03fc5c6891309aa136c4868b4b167e5aac11290a09227244c5b584d71921244e1b287c30f224e745ed8b412da22b02486c58f09b62e8225ec29701fe14ac47890672922175c1b28b1f17a6305468c8d1d19fa084425e48f1b18a0d943e387c510fa1e2413985d711e2348a295c0ff121a419c295903f00b63ab2486c297318a0d943e387c510fa1e2413988f116463494b1b8c1291e3163c3558c0f11ae3482475c3f9259e1bac065835325960ff406480b505f60a5c07f951503f62bcc1de84ad1e9e23ac48688f10b1e244c83348f1942227fc47891f31335244e26a84db122524364fb89ed121a440c4c34af3816a0324065835307f24b2c96781870dd6536c38083fd0186127419a80ff0f3e142c017805528b64ae491696c919a61834b598b7515e52e365c68d0f163a31e4b688b92971b135426d8b8ca45b2de462e8cc72206333a857cc5b16ee33148818ccc981742bc8de48c18a2a48aa264d30509920a4416a83091182302cb708fff079a4b54b9c8219259e12b437591452a2a1434b124fff877a20d2039c07302d5302e08a810d052e0b5441a84ad077a302c3be834b00e605ac9dd892f19d933d6814978b1d0933b66718c6319be2f1cbf78c3a981702d41a996e7296605ac6e281a5088624bc5b1cce318c633748818b7e9183132416a88c116c6014c96a9739043220d460594d1090604e25b1c8c109925d2445548c189920b541879307016a0cd496788350e021bbc46081872bde071c9b5801323ea2d8c92c922b0a1a0ee4241892f25712d8e1da8483125e326a460cdc5091612d2264d305047a0a4416a830905f62d8cc8988c12dc24b54b9c83cb093a0a5c2d4833505f603fc10c974919824b3c25680db0e021bac264951509a258942828515073211044b190672d56052cb698c038a525e2a4b1c003052e4c34b038c0304220d541b287c70f961d440f8817f12c6063c0a18cdc92c72e1c2c78b8291830b5419a810d022a013caf7953d1b8a055c027837d07960a5c2d480ff259e12b438086eb0dde0e6440285210a0a141c91694dd09a2258c8338ced1d36386c4608ea299db5e2cb554963893a0a5c07f930d19da45fc4b185d7190e0d944d482110f8e1d440bf803524f63fdc81649639ffe258a676d30d052e03fcb0389a91ffe175c6768cdf09aa33d27ffc2672f163ffa5b1c2d52d825b8496a973916c6086496786eb2a2a5734b12414b829637fab69d1ad23363d9421a8ff0ad834c1c5b1c2970b5203fc492946f16c55aae71390452f7640bab51c025055e555ab4ac8e929cd3d3e7a78204ac8f281c53196590a01580667b858f19e54c3614b960098476094a8a4b63a61a45e25aacc2316aa0cdc5b14c23867a0d0c61155edafc25fac4f34dad81da03c4b518dacab53121ca6e5565823e2fe61b7805d2c8d2b1e77485471ec9057e5fc8afb02be2b1aa86c8a9140a1b22a72c57f1b59534692896c112f145fe8bf8e9f2f76469aa48d84318fd521636e8662a8b3534416954398bfe0a3aa17c29701fe249481b935a9b8359c46e08d5ca7c7175c7ac4dc7aee240dc34d950c889f371c227498d971e0ee2264c0eb1b5a0fbc282851528b102be05784c913194dce22282d29a97352c91352d18a46175c9689232a6b739e48a697bb22594ca603a8242a57331545b891772685493e22e84551fd6385cbdd8fcaa45314d4927507784ce41da907c21b00ea00ba8fed129324a451a82fd05f04ce443a8a9d1251ce25eec89d50af84ce4252295caf30a561cbc75650a1a0ce42848e1846f1fe1428629490a108de1cbc70d50a19d6e5eec8c850679d5e4624bdd91bc9e9f5c2cb2d4f39a52e306a77bc53b0ff5373604d8f4e9adf436c45b8fa08a2320642884b25a15e45f48bc9029164a437a6b2cedb164a3c1a1f8c0af07e1356ea188ddb1ab5132626483f29ab71b1435f9245050e636a68fc2c32a85345e37d849a959f483c5674d0ba70e) (ReplayFast.packedGroup 6 0x3ff480390bf0a52365c72a805b28e6035c852414b81fe42fc2948ffd200e109c72a814b006e42ec7fb83bd0bae602c86044279ffa401c85f85470a5201aca1e83bf0a0614e41db90c10816175c2af9867084d052e07f8ffd200e42fc2a385291b2e395401b805b00fe1cd442c85611b3a192c0a590a4a10f09d46c8507ba84a4302833d3a120a53ff685f8ffd04fe414c83382651e15419e7fe827f047e395411e90a50522419c7c98f4f05a1419e829817309c2419c3bc81a70fb257048588d3d04ce430281fc23d05a53ff67fe903f1e1642fca3087790e661f6411e90a5210e0a6407f97bb216641ec85d817b010541ee85f852920f5421e85f94610ee621443bc87d9207e3c2c29485d130ca42ec08397bb216641ee6dd897725ae0ef4858503fa07e08f41685067808214a4a30814720b3421c3bc503f847a3d3c1694ffd847e39527a7c1cf1b2e049a654c30b1951250e08789429de7098c135826d20fa3cfc9d0917c8213084c0844e7fa0b2099c8754ae387220e4c2818ae29b87564c6e14e7d8c4612d26f4c231053137367fe82672051372614c8dc7850a090a6e1d56703a5357ec0083849a1f56a41024cf98462090a67ad1e50d9133b6adb93be974f14cc5d3822099231c5433e499d83ce040c0de444f889e2672642c26520c131eea3796b698ef054c0294c2d8dde308e0fe81992871304e0df955697b71b449c99828874b2f6c1d24c09896621147798a0297c35dc493a90368b87170cb504aa3954629725efc5950b363b2a4c8c3092bc1227e10884a30c620c0ca65482f89661a0233ec67d0bc218dc31c83b0874b12b41d2889f132210720f4c6310d1a10bc9e78817103220bc42481e924712f6e1d286ef0df212b4a254ba98aee41ea5d0d2410ed52e4e13697648b03160437f4b8dabe63c3a5bad393321d2daeac286b92af52d8e2018b4b9b2257925a0cebb04ce3b4259fd24d25b92c8e37796ae897711b4a1d443794ee02ec5bc43d98ade12ec21b91ef07b101ce245807295e70b1ca934ae9a88a638411d4ac1994229b42108c9881fb019407e4a5383e613423a2c0350e8926fe32189be94230d641aa8be2849b294c5358a9f049a28b24ffccb713db329c2108a70930f09345ff444f99f2113c79f49638e261684c6b48f19bd209acba6481da036626c88f476b861e052e06b8963058e026c0a5821502a2054c4bc414b81ae0a4411e8963130e052c9179561273e23c43b58ad1078e0a5c98297492fd6266a3b5c2bd058e0144a62829707ee14e498288350b4a0ef42b3992d01fe448c8a98893103a5f4c2f285330a8e1dacbc587e51cde556c73648f1857a0b1c07f956913da23c24fbc0cb024d27b681b99092ee1261e4b180d7058e0af414892d52e7208646608dc110e1258e0a580cb024e035a2c0c58104b9052e0a580d7058e4b549f48963269a552c917829729065d24c318915133612741e3896492c7052c14892d501ae0af416388712ac2370a0a5c14b126f0a5c486d3050b51052e06b8c85057a243404d8219047a0a44086929d118a481cb7293092f3a41cc61f814a921b0b1c06b48ad915a266a478d37511e123fe94e8199282923c6a37836691570ff436844bd87fa1b220b3c0a526b1035e98284bd0576035c0b3802d819600b20b3c167106917f6a378dc88a575facaa98dcc86cf4044bc58e6a82cf0a4411e80d7097a0aec14d821f061e0c2417d82970432059c2568563088a0d9c96a97490a565fac5ab939f228a19241e3838907ee542c6e695ed0e022d3c07f9153307e47f422b96dd06ca1f1c3e587c30f521ed42fe9383159a30245a48ba917be0844aef452b843214ac1de84088a575ce410f83c7071625e41578d5d18590d9e25e8309061e035c11e829102ce12b422282190ac60aec10f82fb01fe04340649635005e01541b383fd125e4dd48ee943b0e5e39aa1b3c0c90432158c10f9635005e01542568445093a03fc1b3839b077a4dd429591dd26ea23fa295c72f2f350d9e02a80b5093a03fcb8583c703f60fe479c84cd259e1c041b391dd04da42821b3c29701fe47f40a58245121a23c4295416785760a5c0b38cc12e9203ac1b396f30a1a5fac12e887086cf3304075973904320d9c9cf84b512da126c37684f286cf5ce425a8405259e3644376896d0935059e10c82bb043e0a5c05a810d01860324b1a802f02ce41cc0c392fb06ce0ff45ab92cf045a1c04be491dd25710d9e97d821f0192030c017805501fe25b41b3892f23ba63bca358d5f0d5632ea1b3d5390a42371c4fb4167ae16059c25a402d842a00b206bc835097a0c3c1848291047a0aec10c80d7005a0aec06b8219052e087c08680c72c6a5e741b3907325f6066415c8507073227b21b3c21f043258d4bce93a52e15052e07f935b126e5e241b340d785760bec06b8cc12e9203ac076814b1336143412e82bb052e16a4438414b84320a5c2d4821f01fe258c45584ad078e11148ee8b4f055e25e413696ab0296016c8504963998203ac06d9749052e16a424e80ff285e12b443882592de20974158934f0a1a1924466870112c64d6a06bc21905760434b7380d7130e40dc25683bd18ee1eb4be491dc91570a5c2d4942e81af5b9c08682190576261c45580d7095a0ef463b87ad26ea0a5c2d482bb13ef03fc49b978b06cd27b6be48cec81af))) (q (ReplayFast.packedGroup 6 0x3f613f8c0480af3f8407e8ed300ae42c470e40fd80ae387413790ab1fe9015e7f980fd10823fd43968ed30ac209941358f8d1f7215e413f966300ad3e9e04c8033020e0e84afc48418e5a09bc769472d90821cb47f948419fe63e9c7e38079048621041fe8ff504ce3e3453281bf28292106294804f10820ef47e7965d293203fc42780d32402029ca81840d1fad3e9e7f98fa71f8f08f407e4fa79fd23fcc2b08fa70d02197c0bd8b329083324c7fa92190a0a1f3c1338f8c8ac33f844208ed30ac209bc7fa484190823e347bec297009e02949a280ce908315841338ff48ac3158470e8ff301fa0a4c7f985611c3a177c2ee823d0a523df47e78553288a51843bc87d90ac238741698be70a7221047e34f7d9fe6158470e8f7d1da61744a4c884f2402540c205840d21093df67f985611c3a174407e81072cba3f3c2a990b28ac30a5c7be85611f8d3df62e88f7d1fe542de98480d4a16702d4132826b1f1a3ee413f8ff3047e301470e89772d8a015a855d0ab04820a441328f8d037e4c5a852c529214942c60898560a15715847f0d46f1f8d3df6b49823f1ef915862b08ff30a523f842138fcf06de15148558ed319260fe47fa8fd70ad248cc20691d5109d42ae025826f30163fd27f0c04b07261586a378fc707860efc7f48fcf0ac2213c90091e9048208fc7d38f7d13a2232c4ab847921423f822b0cff328de3f1c1df8fcf0a8a0f0c7f485290ac2197c1208fa6a14b344caad50a1888a0b6c06b472d8bae50947fa40fd806e3df42a3852900b6428476981071fee01fc2e8872d23d208ac13a80fca1433df42a390a11fea414491850a1a8de50947e35093a8da1e02842cdb51fad41ee856917b2b9e3f0a4dfc29701ca26fa833c2652131414e0839758a00f2c547a95003a37e3d9c0d88ff29ffb42741328f669f2718fc9e44f4faa9202942004f0b83fa07dc0e94ef3886e48b2473d22717ce589a1d0d2032402017420688e7074139562fa95a898874b5cc4a97ff1885365e2ce93610761355eb2f92d705e52cc695782f286030c045984d35ac36418a0b2c16505e1342e38a92b488b31164b92911088b3342c87e845921b5342e8e9845521ad3066163824297b350940d443019a6a0c0460c45ffab6257920e8d5930bfe074220cc417051a1062532c27f048507fe0fd81ff246d276e298861691bf5cccb44489b913609bc1368ed89137406c1358ee890cb0afc68548498aee4282329c9db24e90cfe001858f0e1216dc19f868f1092194c46f48498d1e1c249fc88651112176c32c86b08f7f1bd444d92648f5f117c53847ab94ca355a3d3c67109691e3e2f295748e530e9467546918c460c3cafb45ed8a6e171445d41df98be31640ef8b5e8bd34b5c9d78ae88bb3637ca9a45c58aea4b4a1f2c00b00f6051a18dc025002a09444a843138a7654e2150c97725ad0a7e2708173053d001623181b300090a7e394808280af51843b887790e6600dc3ce80d701fa015c29f84fd053e1eac03f429f8016015415282a705b20c4411d93172006099477540578f4e03f4a30877124021de43998529006e1dcc42894670fb21e74001858701ae23642af85c50bb217543d582290e5e020c006800b00ae0164150835706224c5c14f82a50bc617a42f68849112e20643df9643062609946dd908520064bac18d907d0aa625dc5ec81870a720f9495743138f1e0d5c7758273047a0c4c96481790ec90a7e1ab829f278a18cc3b787af0d22225a150c2a1054e0d649e286330bda4e223d3c33504d6098c7809317273e4e1c05684c928de3bca2e2c0fd0b8a14a401b80d728c223643b887790ee6480439987d910a2519c2af85d50f56020c3d382471e0242148018dbb047a25dc83e906525ae05ec1de90928f5703fc14c47a7a8c21de439987710f3a14a439780830016015c150827d0f564f122e2c0fd0a52035c12293170622518446c87710ef21dcc3ce873310a2157c2ea82790f2a1e4c3d4878904e6041cc30808300164f1415040fd8a520a6407f978a81af3ff480390bf0a52035c07e8e55006e016c2e28f0b020e61847fb872d0ba247a447995048b8b17147c990bf1ffa401c07e8e550a523d3c85587a70ba257fc13a826d04c6419c86047a7a17e03f472a8ffd200e14a46cb95ff04ea1e9a6cbd0bf0b8a3e4c7a790ab01ae175c860826320a660dc94591cd25b51e9e06b82988b8b42fc7fe900701fa395402d852928e6151ca3093e511b21dc43b9817523d221449ca855f05c618cc2ec87a6884f012c85240fd884e011401e90b11e1641ec213803d1e1601047c980452162000401880d701ca3ff480390bf0a8e14a46cb85d70abe213c90091e923fe09d485290b32ab60e8485b840b014e0fe406880fd0b8a0724a1950a580d60efc04944279ffa401c85f85470a52109c86085d72af9109e2138f0b284a51bc8584427a17e3ff480385470a5255f485f85d7084e4302850c53907ee169a213c241214a3ff480390bf0a8e14a44eb93270ef2197c3ec90bb1b7642c40a5c5392805035e7fe9007217e151c29480d72166018c0a5842713ae1dc43bc8773022648043ec88511e160e84aad8dbb2466102c85b90b121820fdc132921320a5109e0a5803d02263c2a0a5d0bf1ffa401c07f8529084d035ea3790b10296012c02880d6884f5e2c72a40d79f26) (q (ReplayFast.packedGroup 6 0xcc05a9401015a3eac93d860f0ba221247d640ada8623ed40568f6d1fee17445f5955316aa1b045c791da815b15e404d95190aa621e4056851f27de0cba312d4310ed5187604d863d130a51f4b0f82370c4a18749e6431985f60c0c5ae8ec104220b5c167829b22fe2ff45bc82a9186e06340db87590eb61ed43e29295063145fe312953922b751bc7d44b5da862026c13782651f6e3e040eb8579086e0b5c16786230c3a18942d290b305260ca45ae48c5a862472411f823d040a0464a0a89c90f9e22fcb4d80a50a1a141428a8c1730aa031c17582ef118a1bfc8ad87131b09456e36187170c51454e8a9826b04de45428a9cf6904da3cc2888d6d9123d1d7e14d96b88c13082c0c2875d0ebe1d4439f860902f943f65858b0d1552287cc438b108dab1b543584acda1fa52c456682ff15d543f6c5e8b209bab37549074581a8620a342c044f989c21ddc431865908de1aac27c50cb8cb2015a3c7c77710c61e3a695cd2b2b4134c6a2394be976b0dc404c954c95972ed45658b1a954b128469847258e4a5cbc55250bf80d64e3a6ddc5271b7542de2fa9408a16714dc76a89bb117542c62419496a0b31c34bcc402b8056007c0a88f049f9b09b41318f8a86ff0dfcbc241b59f9a06c47a241af835e3edc76881b51fd9414e1ac86332aa11f5e38d9364870b0e143e988510fae218c30a84fd24dd373e42e8851241906be6e781b3035e3d826e7cf2f03624522606c15d181923d66e788f508de115c8d24fcb841a531a608cc112b7d36fe2938dbe953b3b047da90531ed928fe9388d911a824dba3cad8c3147e135c54e437f84da0dfa172c2e50f293f2655c8af716062a9c89f8ada9ac74e746b182729f5f03040e189af1b893e9e2db827c8a130c2c284435f86be191c43f46d58daa5212307c05d1f4d156e32b855b0c1d3e4ea01850328593d4628f89b31bb61b3a769c94f14c534b60208d1120b2503a21fc515087d2d5636390b08ca7026c32941ff83fa07fa101c20329c90ea6a1893a8804300841d4451d8a3a2d52643c1d727a90226a188088939350c44e4432b8e2622a20cec19d065504ce09992fa8ac702442b14c738af24ada1b6c37106d903ce2e380f283af0a5c0eb4955809a033c49cc1c9286224e210fc21f12a93096b4e990a894f129cad14b91b17652ba506c215141910fe28e843e8753004c1d44b67843a55125aac50f1f25049ea18812694b34814aa748af8e2e617a151c30f2f1d006e0eb8579043a168404286bb05461c4c00d82988f63578c68247258412082c1068a1a810b02142d087af282e15e410e90b305464b14392922485471ebc04285a10af2087415186fb09691c961418579274242da151c1d70e2602148598299282e0a0c37f40858e261ebca0b81d70966021437997df0d7e1392042d3d903ea07cc10387130f5e12b425985a12612075c2bc8245043a161c3d8825b24e23b4c4328783077a22bc0428a590e4a0a8a52cd84d16ce10845aa4085ab0a555c012844326125584938857904b61e0cc1b8713093a505c0eb808516ce2d542109309250a18142bc821d115a3b2c523866b29950216938825b010a1c9617d8a6504b502163028783093a021414186ff0c5663fc4f28725190e115c7d7842118e51c96a758d2d08421c346868b1b2da22e42042c605093a0874456861f0a3e021431594eb0e4922beaab80250886558404a92710af2096c3c198370b42075c12285870d9a0cd445782fb0576471c1518377105a041c52c8c2508aa11bc7e497bb1fb9309602b80d708ae047c5fc918294b345fc52c918b2f7646fa52cc53308ba1cbc02e8fca905b3d44416805708ae3d5a416c45508de3b221bbd25b1c2e015c22a8e12854720b4c0482a306ee1f0c3e287b50f124bac13980bb14b122beaab80252ac215e412d9417043a0a0ca478d792fb922b64578a1a854720b4c048c2514c202ec15147b18e261684a0b88ad07ee36441e38b8f23b61ec414198508f631684a0b8713115a0fdc1e38b8f07f602c49ec81f3242e5f141a687b0915b075c14c87af03ae22b420083bd07164f640fb81f5043a094485f802f218337a403b50bfa7b207cc85f48ada6124e8405296f72a8e1e0c45683c6a1671a6cc1b92712166555a3d7c8270f5d42fe01296a32a4a555a3d7c1d72aa63d7429c853709da219437587af26fe4e049788a6515e617f44ff47afaaa613b43808f5d09de085c29c81d70a6e2d5c2c387af251217f485f8a708f5f117c3d790bf996a32ec8268b7083af0a440eb4865b06e5f420ebc5792ce24e840eb8865198215e412e9561262e09040df50bbb252432c78c81af1f41075e14882150af24e840eb834b262d219643280910a6e15e4a8d8113052242de12e8d9121670054c0650b1a82e456c2fb8283270d219614890b12b0a14dc43250b1ae6a14dcaa994172a36456c4618242a1571c4c256930aa10b1c3c00d92c4a0cb42dc2d44ff58b4226cc9ef45cf8ae6173a7f9c04b0786024a7f4c53929a53f8619a81d923b93f5e01880cf238d3f3e17e8028875f172420d81f70fd60eba7e3c26720c93ee69c782d69f1b1c64c1e43af8b92496420d878303ee0ebc9358298875f172420b83af31f212d2769d59324e257b42024e1d8a6e16926e7c8f51fc521069328dcf0b091cb6023811330ed158616981bf2841) (ReplayFast.packedGroup 6 0xa64487834d246e172c28f85e3280620fc1638acd259214cc30b88770ef65afc4eb9461007a37b241fc5e305321e0c13a91c7107e3664c048287116248e402b89d70ee247a46988e012a0a3baa698c1b120cd22c6a289002907f471c69891af1162469c41f9006a34f2c547ee48b1962a469a41fc1b1116220fca95908aa35f46bc02b4d31a38e34c491c805713ae1de441e88b120cd48e68e392389a63471c69892398a4a185ca3488769a63015c7008f571e9a3d8c6989460a35f46747b391bf086a46ba91bc599260a006c12f83c32ba948c638984f303ee44441c7930501ca1b443648d87069a1a5c90c825f12d202c420252259a725f8a90cc5cb05314836a5a973a92c70e3c38984f303ea483438984f303ea0e3c9828962a41b1b24948869713d5258e07285991d95172e2e5991e921f0e3c98280e50e261b444b19357121e0a64279823303ee4a9cc8f84270035423614c830932393f8e416826504de423224dd5d504850e3e2d0853b25221a4498285a10a761c4c3648de1053213cc0fa84ed2b224a4445483890a064c2425a838f275e126c7f18d8f2bc610121c7c5a10a764c1438986c91bc20a6427981f7244a5644948838f0712140c9849219241a557cc8e85fe9fc7281400e8025076e363c24d4fd991ea3f8c02b84551fb14896984838f0b4214ec36882c10e261b2434d9291071214149828f73058e33d4ab0825f2b1a17fa356c6ad1cc53636a3080371b1942367c5909708ae423290cc0e52bc6551ca5083b6a41b1a6cbd59271003a1e0c1db4495940a10120b8c17102e61252904c3af28564cda903c6c71b110e561e18394a40b28d45be842117053fd6a188ff4a15750c48554fafa8623eba7a8d4311ea142cea1890b2a3ff50c4c464e55a862395246fd43111bd1eaea1887aa937f50c44df51fda86263c24a1d431128517b6a1885ec93ef50c44fb4b75a8622dd2475d43111d52636a18898c9b8350c46e051efa862518a6c4d4311b111eb6a1887aca3b750c4a4e45a3a862168a415d43110552336a1888cca2e750c48b951d5a86253e25c8d43117211fbea1887ee9ddb50c477651d3a86262428e4d431295d4696a189634941b50c45064beba8622faa8cad431261d1df6a18877c8aff50c42bf5183a8625f528bfd4312489456ea1892a2a0e750c49ef4ff7a86248da7e7d4312d8525c6a1889708cdf50c43374fc1a86246527dfd4312ef13edea1894e09f6b50c497b4de3a862378a7d9d43129993ec6a18935c9f5b50c49124faba86247226e2d4311b89230ea1888c2971f50c45c746e7a8621b9a45dd4311175376ea188dda9f5350c47e04d8fa862363a694d4311a513576a188d5c9af350c46bc4f81a8625d727b6d431309d3b06a1896f89b3350c4c284d0fa86261225fbd43130a917eea1885fa938350c49dd49b9a86227024c1d4311b3121fea18887e92e750c44dc48e3a862481a102d43104091bfea1893a284ef50c462a8a71041e238c3e187910446039417e830317ee32e41179903046e18f438a8bbb054624f437f80e104ee1a8c1238c3091c7095465d88e305fa0c0c5fb94351971238e12a8cbb06c60d0c9848b70917f29c405d8b708c3b057c6508c5117e63f3c57a4323a862343a12ed43103865e5c0e49072826750c4052825d14ca090cab782590a1a0c8c30e823b00e204cc0cc88bf130504ceab7850d024e31e409982ce917f50c412e8a65014a0964c4188bf117655bc282824306461874a228fbf118b0f2ca9c4323aade14340528259117e620c191834b18f2617c4b988e303ea08044624c79a86208ecc2a81152a8d3106c1a8c41066e31e212ec0a52986299412e4e0b9a3a348c63f9103172d02b623680ac9af702ec5bb4d1faa7210125fec2111af52d76379920896ab57ac7544a9da86254742f681ee841b0834573476ba86202443b5489d8c3e189c28f42b3802e0accac647ffb05a560a232c46508ce015a3adca0b03a91066a22921d255d0cbe68f835286334ebc6c88418805b00b47da408587f261d2016c02d1c1651840428fb704de3b047d985d70a5e51bc7d487750ee621744289233246255647d584fb1eda164c18c86ab077a0c4c02b402da8de3ea401683bf1f5602147db85d7065e09bc9198ec110ae0fe43ff889d1f5900b619780851f6e51bc7d48fb30eb63b041fc8fad0ad22a7402b86ab005a4b442138faa8ab711842ad4a9da8de50447d4475b810a09bc7db432f810a3edc19782671f010cbea378fa9009600b40428fb704de572c76043199f6202147db823d1f2a175cc3240ad88d6015a016c0ad005a043408a80911c1600dc07f80851f6e3ed42eb96332cba3db47d582671f0202944a7827f047a245c12c94452bce4aba056c085015a3eda016c0851f6e00b408980ad84de3b02016ce0b052e03fc0428fb71f6a175c6508aff005a02b462d83191f2902b60428fb70a4608f4a568f6c810b456c0428e0b0eb60cbc0568ec1007a3ed41df83f71f563eb411f90a51ed91d6e0428e0b2f9e456a197c32f010a382c047943f22b50cbe0428e0b072a456a042c0851d8202b6a12915a810b02d4a0080ad00ae456c29c8079065e3eb43078fab0eb6546c04295528eb731cc01980b50ba2177c2ee87fd153a4abc13f8553047a1d664739444865f624c42440ad820e3ed48ad85390a52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5c37386370c720ec406a88c30d02090c91d84b32ba9230e33893da916705cc0908457281d22b61de9314915714dc3608599171e147a454d6a11176530241fc19b31d91eb60338065127114c60e78126870b14c41c24737895e1c5c39b46ad852e0fec34bd34501a90b96172886a8d2b1a3cb9646758aa219d2038c071046a1eb2349c6ab08c2232230bcde12445184e9d782988627103418945cb852608ea2bdc60511f513965dd981f09c9139e46283c889cb2ecc272838f148a084c5ea870b0b9615ec5dd836b0f8e21f440c8751157a17445e583a5179e128c44f964330664b7c29291fb2a05139600186130b0e0e3c5dd857b09ca29141098bd50e16172c1b587c50f121f0c3e38abd06aa038c5e3934509ce2cf45eb80bb209a09ccc398bd1048a12b4bc18bcf175a0574b564613871e2eec2bd8a4504262f5438585cb06d61f1c40c8abd1bc22f1c9a284e7167a2f5c05d910317a24c64c3981f3095a133cb528bce8b972f5455e8303176515ee1c7829889cf2eec5ea8097104e1274256872b179d13961a2834317ae4c2459e44bd8122622224ac02f087a35fa1c7c291071e5a9c5dd438f852e2f4c5ea8bbb071e15642ab8495052e2f4c3868abd04220c0c1b587c7126203fc10c930517ae4b3c27786ef093a12b45e784e70e5612f41de85b5100a2f2a25ec21106060dac3e388190ea21f0c1aa84a30c62227c0ae92df2c86211c30395a100ba1a2cb43438f97762af424a8bd506060a5c5e9870d04220dac3e3887d30660e3c98285b517ae0a5c5e984950b1e184a24ac29117650e3e1c783a505222f2a1c7c291179d0c4ea81805d2ad506d651f8870827306d48c4412da66215547a840d18482471a04bc0d1012e4c1407289f9123d034641380d1012e19dc0968313262a12d400a80170c3e0b2404b838f260a039438984f303e607d40fb8139244a12542cc83f71a2e57b46e844958e26251c24a86ce827312242418f51242e2e3c2198a0517d61012096c3bd012e034415f9309260a0b2425e812d147e04e225ed305071e025c30f80d105174f640b1c1f7027f039414c89c32abd034604b838f26121c4c98280d10d7a1b1c09f828b27b213b40fa94050c3e0b0c0b182430d8e101430f871309da51d435e930501ca4a1c28f857b320642aa0b1c0e507f2551c1218163086353a417a428b812e0c4c145428d850e0a62145c097104e034409f86c70c4639f440385fe82c74a1c804851f1386161209fc097027e5014413413f81a2209c1218097027e0a3414595d7002a02c460d9314827f1c4c04b86bd250e1b1c1c793052612343c9468d1f02730e2c90a8404825b025c389801b280a13b2068c0d1012e1c4ca0584ec81a3025c1c7930501ca1c4c14c82870466343c4d988c30d9d025e1c793050e2613cc0fb809707ee1b443649591069a49c4068959f22225fca068c09707ee1b441a692712b224c2498280d1025a1c4c27981f70c2e1074a8695611fc5025e096871309e607cc90b81f703ea185c1c784ed28064c1407293090d4e025c0288f7325f21fecba78155080a444491b947509ca306c1de81390b32507c14c85cb0a3e178c09f8163121e1a5c35641639152380209fc13f02c643cc87386ad0c1e3c620b1c90f1bf63d7c01b8659174d04fe22a813f148e2a845f6908b09ae108432c8d0c827f438c78a86ad0c1e43ba04bc71309e607dc1c7930501ca025c45584bd07fa25a437a89b31bc2648204bd3050e2613cc202859f0c2e0e3c2769403003607ccbb6812d06ee20b408392172612058ca3a84ad077a4c14389930909e607cc90b88ad0d26025c51c8a1323e628f204bc03709ae025c09f84311fb51a4e54d8a9123e6289a0b1ca3314ae29d452e8a7304ca1a4a096c83f0e26058c2cf83f71076185c09684ed0886120cc80838f095a1feca01930909e607cc0fb83fd003602cc9828fd71166121434a8a3123691a5602b86951bc928c60a1896395fe2bdc2108a1c907f1c4c0b1859f07ee20ec30b812d09da110c2419901095a4c249828963236a135c41f49638e26058c2cf83f71076185c09684ed0886120c1c784ad0ff6500c98484f303e607dc1fe801b01664c147eb84792a42041c13294ff2cb241fa34bd0f90c1e43b2096c71302c6185c1fb883b09da0e3c00b879f095a110427981f71836178c3f786f9077a5ba409682d50236500c1fe86970e26167c00d8d5b12c6383c7018e11013e38124b1c96304ca379c6f9809f1be9258e720846f1c751a5e30b838f0e2613b4a01930907ee13cc0f981f707fa167c00d80b3260a3f5c1de8c1b095a51d434b8963020e025c0d88a39142628f48f98a30812f025c1328bf920fd258e454846f1e823bec7a48d5b013e3b92454cf671e8e49e47808f4d0a52151402e857119791a5e1c7871309da500c98483f709e607cc0fb83fd0b3e006c05993051fae0ef460d80570d2b14cc2cf87131ab608843b887790ee6480439988510d2a041c76294671d9d1a56397978b00ba3dc20b1c38f260a039438988a90d92564434b869523da363c00b81630f3e12b463a48f59fb223d4bd78056921f2d0c52348b184de2d02348c9d71499185e30b88b125221a42458c61710ef4c1407282e10d2120fe8da80bb14e5185e38984f303ee13b48888963071e4c1407293090d4e48c42cc83f707fa) (q (ReplayFast.packedGroup 6 0x5584c568eba837b1c6427981f304120a5c23c85e10b0e064c0d58c6309ae319c90b86991b3259120d5c20902ba1c2c18191f3298e34ac66884e50f9606aca26419399ae2a0c6708c6b1792038c26b80bb06861b646778d63187a0914bc140b98ba2249c23c80b70b8202e40c9981f19c2135c26d871909e661646778cf7114207cc0fa92170d322f7c2624193832602e420580b704120a5c2e881ef13a62a0c63580bb06860d8c3e587610e8206f40c2899d031606240a0888b00f61c6c3fb842283df17042e889272dc60c3cc7b85771811064e05c80b705260bec2e085d1124e0a5c0c9898f2dc608e4a458c0715d207bc52f8c630942050c05d8349294e18220f7c2fd068e4b746008a4b0f96050c05d972283270bec104815d0ba2249c14b819318d62a0c5e4835501c202ec1a184bf030e063c0c68cef187a0aa4b2486a50666202467b8319085a4b74383839b0f8e4b8440c817b08f9064e2e087152dc650d431e81ef0d06522c2f640b98e3202dc05c830303260574325898f04122284149910517620d6c07085890eae2064b21839b30b116260c7818d18ce308415494e6897f4d543b34193852e297a05cc0b730b205741cd9643103e1f343aa8fcb1256318a05bcb611552162405b8b8123e62dfa05bcb6d0daa16245b0959d0e162aa4181836b0f8e1d4437280b72c962d1c5fe84a516fd02de36a8a35074a2df40718b610b122aa4181870b0dca4a8405a858d2cc207dc0f9959d06d61f0c3c887cb0fea1f341aa84ad120e0e6c3718293167616ec43588a52b5a02dc05c8223048a091c1e780b32f9a046c6eb8b470c66056c11286370e4e1c8c25f81928dc712b42c6966103ea4a3c0f9871916c21b54ace85890e162aa4181836b0f861e443e387a9074a2df451a89050dc51b96256858d2cc207d494781f30e322d8436a959d0b121c2c554830306d61f0c3c887c70f520e945be8a35120a01e4371c293079a2cec4528245048e2d4c3718de10a722d72371c58906660cc414d82e3168e209cb4b458d8b1a1b562c4829717062aa432584ad30c62e1c36a8b60847328242ca859b0a1e08e49624589970a16245b684b330e516361d292048b132e141878b8517062db42598aa916c21c5c4838681124235545c08b4705fa548c3e388190f524e0c3118b870b5216242508b7e8b13441c39e92f5221215142f7858d0b124db236acb6d04222e1418197530f8e21f43538b7f0c1a12948f988d717022d1c2568309243a442c08594228cc71c14372887d0daa198c44886e32e8d1b963828867111e1b925d9d09904ca3d8a5d6c68116412d0e2928d2c967b195c0208d11264e1ddc27e8863284d2c566978d2709aa3462159c0cd018a0aca56cd85f1f5a402412144e7a48e0fba1e4c3c90a76139a55ec06d28f10ace159802e953750443404a919bfe09b46f7441f80ca107a526d5d504ee4e3c0328954948b14bc68886ab2ae528fe14b80e5294128f601b977c94730a5c0728b5d06b928c6169834b1af128160208a04941b115422b8056940b34443bc87490ee2200c58a887509b2487a088d5d5008e2944afa8111130501c60368070938702949cb49699ff6400249cc48923a524c6121829320112326ac9955e918b043450648a3852e03944dd4897900a184a114c2750452270a0b8c2832da9000e0018170909b000c82941e9800607a2425c00311450de600183788d53000c35448478006362a411c00327f11efe00193708eaf000c3ab476780061d9a3b4c0030ed107c600181f08e4f000c393476580061d92374c0030dd118de00188968c37000c42645f98006212a288c003108d0fce36186bd1a850fb63878cf486eb0f0c9d3427780ce4e3a0fcd8730aee09dc1e098110e3261640fc83ec84ef0a5c7f481a90aee092c1e3824300ea09dc1498d0a84ef0a5c7f48577078e06a42ee94770bbe0f341258277268a12b41a982d32a820c848e942779fd20f1ca3b83cd28124d142bb835327c22b620fcd34509da12b4bc18352815717742cd829701ca15dc8bf8a030d7e41cc8ed829301561314a2281f9099e07cc98c41f98aee0a5c1f98015003a0e644c681a904860f04c3940aba2fe15dc0fc85f9256210740fe9217015507e614b80e50aee166c35f907330b207e2125c537104504c614b80e50c6e0c3c098861b0b2a08e635d90b282630c3c14b80e502623b542cb93db01a904c69a2824b0c6e14dc38a866d1bb616ac1fd88c50762509414b80e5061e04c411c858721660a4c464823f16b212bcaf194972eae033c81b87bf1d82081c343849d0c0a02d4a2d827722ee51bcbd498b719860dd4664424b852e1c5431b8537061e03943368ddb0b560fec46283b121660a4c9d088c90262154c99b8017009a5bd43df85112596092c33e82ce8a2318dc29b829701ca231438a866d1bb6509418785ab026208fc1d8829307f642cc4648b59019a40dc0268031002e161c25786870a7e1274302864b016a1124392945b04ee45dc993946f2fee3f0a13bd615316e09dc35b9313111e2f8c62b851118b11efe0fa931882630c3c14b80e50e2a18dc3368ddb21660ec41218d970f7e04c2464c3b1052e039411b96270486365c3df92092a65231631b866d118717cc373467d8efa0d4a31bc5dd0c6e0a4c38a8297047a4ad433e88b48c6f18dc18791e48c6f) (ReplayFast.packedGroup 6 0x1f344bf49e7895e4f6a4f2c2412175274e38587071a6d22c64588b4104ca3e2a4ced3fd1a21237ebcb81d29193294c98c44cd93ea133239cc0c1135e1df209ac1352ced05ae027816b133a1ce4464930713a608049d281f501360c2425688b511bd274e4648739133a05ac02791eb283a141c18489d313ca0ea416a49e5857a0ae410b938493a7085c0ca48c98226267402791eb0c491ce64ce804f23d60904312899d009e05ac39c8201039a5074282834b268a13cc37788c8933b05ac9a2899d009e50748f5816b05ae072428389d32b9613cc37686eb0dde4edc8468d0293a7044c0b580c1022a267404d804f23d60b5c0e197971f56090a4cec16b009e073c0e68739040250746a491eb0a0e0d2c16991a505720b4c175824282d7013cc4580d5022a4c1c25684f3260a1bac8f5899d2bde5b9ca598fb72d2e05aa4cec1130c4a5e8a4c5c6ef2abd258650691b108de3f7a4a9ce9d081a3a4a47dc40d0bae3654a4d47399f7e0734776467b9c3606cc757400f877a4c1c1de92e3077a4e9c47d867b1316254c4b091b1001e4d7c751400f8a663d5401e8fdf08de06c4688940d0ef2003c39c957e92c30ef421c495391f619ec1de8439235123ee1de848315c5231631282428cf70ef44c5930707220e4c21c93a71a92471c28180130772120c33d88c504de37da462c5d704de3d5ca30877330d6214477084f70cb208f478a467b84de3d4a059d873016509862d497eb16ae5f9a059c835016613b4c0f871329820f42059c0b30482098224bd7432d6e3fe46424261906a02cc03c80e530e60a64047808b047e13b4c0f84ef2b721c0437686eb0dde1c4c0fa81f70ece57841a9828f16d60c6caa98d850a722ac46bf849708be2b34ba1961502161e54c62975f02064f5a059cf5d07960f34c398835053202cc2e180972f4d02ce41a884905321e0c072867b04c213b427795b9284a1bb4375871303e607dc2d495532fd60d4c4f380b30716612c19996e9283519ee41a884905321e0c41385a92aa65fac5ab94c1118a18ecc254261906a21243c180e507a21c5c13088fb0cf62e3c2bc984a92171c4c2d4448fa55e123c20c46f78dee61ac8198ee5205a183c71246f79ebe3ab48cb890b230d0dce2ee85df03520fdc29c80e506e61bdc4624373847a17742ef81a90b2e14e4072890706e60d4c15d93192a522312490d3dd0df64fb2483c7ef1b325af21b9c373169e277c4624373847a09040d485d107fa0fdcb8988f12fa6224c3ca81070a52151caac89e5118a3c94778884f06e6178caaa4905ae2623c40838794918b06a445c931903e60fdc1fe85dd30e60ef42cb93450bbe1744120853901ca147c46286f3047a365a462c53f303e3f3c2689515250e0cc45a79133118a1e56c61879509b628ea462c9610a6623c464597d2917306a4c0f83fd071614e45ab955303c25a84a6083d1053208f409f895103fa07dc01595148b1b108468045898b1a1622433cf8704ce3fb2042c04f0109217eaa1867c90b7030c05280a124311d9eaf1921512a11d5e1908352815b14c4056463586b20d541ab8bdc86c30d8456a86351651100e20180b68ab7503c3bc800b117112fe3ab8ebf28de3e5ca128fa31f4a148c2eb87571d7e51bc7cb855b0a0a14ec02b84bf07f23e6c7d085690d56164c42d885110be1f3c3b3485f9f463e9429185d72ab23daa25fd46f1f2e1d5c75f804f072651bc25f8f968ab71d5c75f946f1f2e5074a378f971f461d5c75f83f90ab654e23abc85f1c121d5c1378fa490bf3e8c083807928de3e5c1378fa50a72090c433965d1f32099442f8f7f052617742ef98e5262d219e2e8885f80f209bc7d282651efe075c53282988ab73e847d285d70a463e6c1ff84050fc23e641df83bd1f3e241442f885b10c6214446288670ab6015a433cfa5012e219a482c5690bae148c2c988c58d4e1aac02b886782661d9a3f0c5d70ad2103469d87e110620024c1883d48fdb59fca0f47578eae3e8c294853900965f3c3f6839907fa521c75f47ed877e3e647d185290ee21dcc9008851293217444248f9b047e556c7b544bf9f4a1fb47048fa30bae09bc75f804f10ce3e64121974b00ea099c7bf826d2b962994c458f95097e5112433d65d04ce03fcae58f7e8fdb3e9402580910fda09bc75f47edab961d9e1338f7e8eaf51bc7cb473d8bbe02aa391d49b081a1fb43f046e5863a60da365c34d0d951b8e1d8936703f11b661fc804f014e01d42a9821b252e034c4628a0b022a36b41488c168dab42ec05b41a1969e06846b0851f04ae4c8a341d627046e239a304d2270776153c598458d95860c0cc64458992a630aa289d33327360abc12884c5af9a299211ac15d2ca907ae0f58aea82cb08d40b244bf9f7e0584bce41ef957e2ad455b41bd831a091c28941938d4e17442d4858f016e2b9c96e87c50f120d240c98a1f01aa43f405d842104e63cbc5828299048a0d4c07d85cd23ea57949d894570c765e0a0d5c2410c49064e2c780b715ce0d240c992dd0f8a21cc35b8219160e1834587814909662bd20c9c4db160d02e6b9880b9016e0a4c0c981bd035631b426d8c62837b338426d8cf683271c6427981f3016e08242e88927052e11e40de81ef0356064c2c389f92b2107be37a80d5016e297c63180bb09ae050c633921710761114b7e92130666))) (q (ReplayFast.packedGroup 6 0xa2c2aa82930a720e6400a939f006250744a2c23d0ba224460da986b11251bde1848ae08c9361ac76c4555851602e42ef85dd0aaa343c95e8539073236c402593670d764a1c12145558172552c16b45518bba1b9c2aa85c481730a2c97180b9291651dc29c85d1124e0fa4a4986e70732012c1218309061e1924271c4ad016502e614585d1124e4b8c1f4853929261b9c27185df0bba165436390731406552c1cc941d002e00c402591c90172003c05940b9852e17441a886f7091e20b466d80b9160d123e05b80bb314e287c52f8a8323e629fa1f4c2970a72524c37385df0bba0a4c1f491db2cf10fa611f85510a72524ca8f83e92a960f2c1cc801304762b641769207207d0fa629c85ab09c6524c0079445091e01d41f4841b209607f40fb88df2d2d0a2e29c8391051602ca1cad24927610a2e2d48539051612cc1c8428b8a720e44145893701ca14e4a4185c5117a5a441ca990521550a2e49b8539117a2acc14548fb814a5bda472ca9104de09ac73c486f804a02944a843f3ae6a0fca233c03308ce12fa3d6c0471386562c3d68852901f5facaa98ace8fd315e4ae4825a8fc3108458e47dd842e49ca3d9c213041e2bc23c7c3030cc22c443068b068e7b0da496189d28d5b136c26c8cdc8c733d841329096852b1c5c14a450b8de60b0417a44c7b0fe00ca1d7c63922d10b8638782e11a8503e607c8413075e0ee2068c73d3002471c35684c707865014068803128063524283856523ca101428584af0e2e4b3c279962324fe595a285d4030a1614141e18717259e109caea962331d60fd239ed801238e1ab40a584c68d5b607c068849d30022a6c8e344c780825c72246c53b0bee228a20ac7910f6a06f2208ccbb18aa2dc48818cb4869f1ab44a2872d082a0f1c39683fb0aee169c20a8f5d0b52131c6da8413082245fc98294b901aa07341a7877d091a601220ac3fb0b52209c1fd85a90d7e22f4a418db528821cf444b84150f1e07ec0fa8323099d1e3e6da841507f61df498280d48e7b36d41fd8d692bf610443be917f2dce2442271c5770b561cf42d341ff8066399c136874d1cae1e3c70481ff09c6374c72c44e380825dec3bc883d014a14bcb7b8e63034e118c271940d0d56047c73482c31c8507fe733874d04da395c3c78e0900825dec3bc87d9014a043408a82912ade07fc92a850d1cb2013c60b82428f1f1d34733826d1cae1b5e052958b13ee525223ec15d085e203c23e4543ac4e375436b43058e0e1fa492b41b5afa6098c1358efc812707dcc2d405980b2024c1e180b280b3024c0488059071206d41e195b901a906d604983c30482016429d868117560e241df809110e20c64c3998f48113604443840598a860c141208093077e1e3c3d987dd01123c3402c865f0fc20b140da47e19e4648cc4279203240215141b785231e4a3fbc2b488e526d902261828093011247143ee878f00960efc048885304ce41a43f0906a90a7026c94580a50386072475e802f253a0a0447147dd8f661e3c2a1824101260efc867912d1e5e14a432f94fd238a213c89b92012ab608fc80d47b38f1e150c1208093077e09bc867912d007a1f723c7d14d2ec6024c18283c3012256e47b9447b889611ea2a1c093077e0f0c2a19141228661e4893976b238a339c9198d3b10a5150e04983c3009602441c4976b2b9641b2182c2410096150c16b853b060a47aa2a1c093078610a2183c59f07310c1604b8db081270904049941105ad024e025941116b6012c1c9809301962932049c04b07260c1c025980b0126150c1828f2e8a8709dc025809300ca150c10b82048a87012c1c983072baa0664025879f0a0a097cbeb43078136278c9f543058096602ca08806b22a244b48a6803d0a9a090486742e78f1e344202ccf311e5a149478686051f7a0b4414d886f1bde05ec908803711b24f9c9f287790eee1dcc183854300b21ccc3d9885101060c14c32821305ce4fdc961486f90de1184795486f9e5a3c34b9b8f210c0a0b4424e86811f7a08fc76c8547129621bc42785e524023c9c2228cb908f20efc4e88f22917352f445bc26d30f5107e035841e8fbb197cb1f47d182ea11a45a1454d8cb258fa1c2c65907090dce3b4879704f50c4e2a685ce84b3096418988b9268a5584149939f06e50e1ec8a990686270964aa581a884b30a5c2d489f701220b2c5d0410b85fa292201fc03f182100ce019946f21b100ce08580331cc2012c3cf80331cc2012c0598313247e09643ee4313806639840898f170626075c1c3431380663984089923e84b356e490a4033a20e00cc8848313295240341378f170fa243c4133905d04da029413f90c904b20c7415088fb21c91f464a787dc862700cc88489f500f252a480683cd247e099c027905d04da09fca6c90c8806702cc3e88f17020e00cc03c94a9201a22dc82e894f14ca43c4189974121ca3014a6447d1a9524034ab6905d0fa2098c86447d180f252a4806810b0a52282464990d9006e55b482e821b2b821f443ed87d32402480c39a885128ce439496b985308165174878857707f610442d586fb22fd2826a1283cc93eb02441e58243052201d4a2289f5221209bc78b8115021a099c82e80a502ce09646ec860893eb02441e681d720ba509445bc2651e2d220e6b788b72885072e0e281cb040919a638586691106) (q (ReplayFast.packedGroup 6 0x31d2258c4b10d011b560ec86d492f302444bc8624947b51bc88d4979a60a14dc14b866f8592026cbf58b570cde18a225ec09b31ad0ed604892d506a6367c16082af097a08644bc43b387660ed42878d6c9477332c1818c5a927b0d2c4c282a92d3e08dc8e686a3127920ce34788328fff1ffcbf14a2fa4e603dc9c24a1f8a8a283629485ec9413063c1bc49b981ee1b6a469c10506f5234618180328cf3251c164832a86c34b74a8784c285f3013c47d9277066507ae0b583c681ef56e49a28a09039213cc37780f701420294aaf40f7809a0af40e781c901ee19e427991cd0dde1bb438081510596282498484b5093a026c0e1813b05f65e5c12e89b900aa3eac01082f9141a05ac1fc88d313c60a6413a8a01040a055c46890fb19f60d840f583650f8e21f450f968d0ce5287e58d8b33084228aa0f5caeb15de13540f548d19a5628bc51d88d10c1a287a468cc8f19122fbc4688c2a947731fc5308a35884231ba517ca6b174a325250fca1f0a5228d45178c97191e3224bfd8c80946b44bc89c901d1cf610346c94a2f9882254c397820f08423054b324a1fa29e46748c7840d1881283633c80f70392073c04d81c302a226e412e947a9413044c4c5c2cb0c4924fe2a391f926d119e633c81c909e516b614b813117b212d207bc0f7018203149a2898a81ef073c04d81c3039201342d69797040a371407b893e9317072402683a92b9608044c584f2940b159464849f5a9860b524f1c8d3314918e631c826704de3bea4e9d3c3149e00ca4ddd345169d259614b80e50e2a04c4c5c495f9cae431c82a90cd0e46431222fc45f2ad223d231fcf3f1aca3cea2c0c26d2ec5115622a8a04846b128411a457f8b8228fa054c0a90b0100ae00b802a815f15fc057443f8c7e10fa437c01510dd24ee0228a3c841b08241064021803e008228ec5070a391caebba89648947128c3954931896642aa493c5991fe9149e293951683d313540f448f386fa357a0e8cdc303a123ae6e0820491c314548f745eb8552355a1ecc5eb07b123562d088ea918701ac99448578402395241bc8d5145d1fc65238acb08422fb23c7c0e319f91ab615482f086430d4c19082d28cd347f491746618fb21fc41c1915f22b2517483e45c38b86254232ed4c12e0e17c62f888c288a719747f58fc308a63f7232ed7f908da4df22f6d45f09c1144e2d1829701ca14dca4585ab0bda530a253c29701ca22ec576448f88361bd496c448da8562fa20f2c0b70d5a33c46714193a5ba0d1c9a0893a8103079458883950102064c586439595ce2bd40408b0d03ca2c44382848d143e24a421087c7160a21f41d28a69161233ac5878b070c625a341ca878e891b0794588834501022bd458696a705222aecbf78add033212341a593e8891b2c1c58781e51622020458688e1018e03046e289af0b5a0d84a2b8ceb2d7654fa0eed31103ba257a0f2caf50e264b3c5738081161a4c2405b95c50f961d843e3887d10320d0c106848d161e1c3450f80bb31561ca41d28b09160e18c41ca8661091e35ac0c281e508ba11fa247c46f08aa06dc0f2847e891b4c242468add0d361c3c31184810d911236240862306562c2c05b96a7143e06340408b0d160e135c573870d1ad5020657384a7161e1c2c14b8a1f0ba20204582986d052602e455d80e115ea0e949a280b701aa123c1a1842325c22004a37877b28c23cea040c297143e2b9c10984a7161e144c1c882fb298e1f0c3c880b901c6102c38585d105264d1455d8241091a02dc06a9253048a298c43880bb27ae016c6d0955910ae1ccc16391c70101144e14b8a1f01c6102c57384a7161e1c2c2e88af505262aec9a280b701760d0cbfe92e10f8e1f0c03c88190f220f341e39253093a12b41cd92af1612090c31892f505f606a4334979f23ed129ec0f8af4890312cc059439581fe2b9c2e898a90bae2bd424080b72b8a1f143c48555048a0e5458784b305326454c4a80d116250e562e880ff0729120607f85d115ea29a4587839591e62c342eb8af501fe62ac1d28b090c62192c5738abb275e173407d839b074e129c1178395305e60141228481110e571449482fb016e144c5884481834a1f1c3e288190f1212040ab8555040a085c05b4555868602ec139448199d61202253c64b28ae2b9c10994c70f8e206407f8ac915760a4c57a98ab275e609c1cd8b090e524bd2246ca1f1576229458243918e320a4c06880b930e605ac2f0952d1bc216f41c895fd10e2515cb0f825a87230e4402880b90e3261cc068952d02d6123421c8b74891b174449395e528ae248c21cd3452ac10e4605c871930e617842de85af01a20a4c6a48243044605acc36829707220e6400a92c714c621c414595e5066a2c3c50f8abb15ce1974acd92432ff90e4605c871930e617842de82931a9205ac1c8853b05ae0b4cb318a630a020a2c6c68a06872302e4a9682930722511403a800f0ba2249cc3687191f1a614c20c86090bc24f4c300848d1376209c1c684a72a810e46121804b106d0346c0f80d085171404af281731161034614584af0726005c1c8850724fe209421c935f02d64e9c068800f0c9602e42aa91ad2c7e46022aac26f1e2a3d4c6fb882d28263b22145c8250d0102e605c828b0bbe14e42e889270aaa08e42d598130aea0e64009804b1261155618780b98172) (ReplayFast.packedGroup 6 0x99424e96b30f2a41fc6c694fe86373c2caaf41638a7209643fd40ad80fa02b498485a10482209c9ec81f7003606a418d8163322a06a44ff431ba7b207dc41393090e2655841638127061e12f448a84b5086634120b1c1a9125e6454aaf813f26ea569cb028601236a5a0425a851d28de24ec11087710ef21dcc900873310a2058c26b8cc514e610846554163a2aa519c74040ad853202b437786f505064b6c33097272a2902b614c823d02c606a418780ad0f5e19841638353063627fc27684f3125e12d40fb848516ea557a330c16303520c3c33047af8dd602b414c816303520c3c5ab87af0cc20b1c4ff85fd125e13acb18832305025452330d0370cc11ebe1a98b4f0cc327fc8da932d276a136c306914a815b0a6411e824102c65fac0d49375061e039403e82170ce221941478a0123ce5bcc78583fb13fe569c056932d276a18348cc8eb123161c8c84c40ad815a24ec4eb87710ef21dcc90087330cc221442378e0d28ce3eea0b1c163042e08f4c028671869628ba0b1c30f0352058c25a807d26fe104481b8299275e120c497946f058e44620b1c07d04821ebcc8a407d82c614dc2d4807d122a4c2429c81a9061e1caa03ec1630a7206a44c9807d05321734560407d82c616a403e89930a6e14e40d4917f0ce20b1c25a8489090a225c49789fe9327058c29b81aa921702cc25983d082c716a445e951b0e264c140b184f291a341cc25a4411917e10423d1c6771f9d1ca60d4954b0b3e09622a4c06b1319132660689a889470ddc4168265020e4254b2e907e844b0ddc083882c824713241a9407db0e6242c276402984de20b2008cc9b00fa08946318011096635540198c0105fa0202008cce1010200a40088c9b14fa337c2108cd1074a336c6318303024508960148011193629f466f842119a20e9466d82fb061e02046318ce10247294c1cd861280fb326cc0f80290022326c53e8cdf08421ca466840118052326c008839100fa127409183cd0de2264c06a98a70a925d0a03ecc9b0102318c008807d19b6264c25688d119c1048e1c8849d079a0f140458da519d61204b27407d805229f410980110722326c4e2807d19c20a4c15198b3010208e4671948b04aa2a743e3863d0ea230045ac807917f901f603e8303010101f60148a7d042600441c88c9b298e1f1c2518080802317440148a7d05f60c3c184808118c63384600820f0e16531c3e387510f5221f49e2801119b657c4c19807d30d5004651f8081061e33841848c0118c60bec0148a7d041e531c3e387a905c60a6c9e287c30f6a1e4443e815b0e160d544e380e1044a1c9c0918abb016e5f1c0de93d70316063c61d807d002233743d18af31a820b248b08dab02ea015a55dcc9b042e59820f5c1eb079500a601480b7052e337c55d8ce10e12020407f8c632f8e0c0cae287c710fa2b0c66d97cb157e60ca561c39d193500a655d8ce1052e337c1c780811936069c63182110606531c3e187912612338cb048ac319a24e741248029073b12b441a402999c202041818211298e1f1c40c89c719b633ac52993cf02ba0e740148121008252ea561cce10102318c1818211298e1f24434829719be0e3c2db9745068a326c07f83a519b65f2c55fd7bb14a52aeeb538c9a956f12bc2144ab5ad361782559ca552d8d2aa67e3911695371deca7749c38226270a2adc52f02ea156cbbd4a91969e016242ad62715220bdc42a84b4952318f425a4a7f81ee4a2a529c21122ca531a4d1caf901222b3417d89a31497292c2e88673084233fc1818c6e934708fc047809101ca25bcbe689a32b761be437783c12c3a0bda525ca8d14460c0c5304a3f852613921a3cc5d068e2de24a1c4a5197519966c282d68a93351ca2b41a9876a06a2249d49726e50dbe137866480c7151c2a29030808b292c4ec91c3147e1524529804b1ed200f4022919106de090411f904900c642948cf849301ca4e3caea8057005e55dc08d82650ee2427c2c181bf162d124e1488d91092501167b48a3f0a92294c02294030a061414afd8a7f271e099484f8291128529fe4ec8a7f2381250e5b3894294ff01145298f932362015c0908f6912c206c4a064a53a8de45f2525c549147e2e2a2a4ca4b00ae0104034904900d646440228a3f0a92470c4ec8d13264e53ec4e84a4f80ca019c00e8a4e94970194033801d1496293e0898954949719a48a94045808a3da401e91c30482274c11f973f209101160228241147e044c11f904913b2470c8dd911713a61a046ce8ca3109e0fe4900919f2ab6109c8c84045a38646ec8be804524520e0c3e98851047e4124a798241222d28fe8e18a3f22fa01149149437147e53b48be4a3f8482445c04883c3084e46ec4e9919123862764a7e884f240247a411f904913a2232c4ab8479214246c24ecc52f2f4125e66148f848a575c6c5a743b5812224dc9828297090253041da9425078e030c06485192fd625e429588c511860a44086811513b114ae49b9305052e1204a6083b512f2032c1a980c92f450ed698282972fd6024452583b5126e4c1414b8481298214644bc852a8603135c26d83008a570e2c04892d5147e0d4c10a93b30ac6237a1dac091126e4b5498282970a32075c52785390b4a14ac35983b4949f024498282972fd6292e1e3809109c608648a24a3fa7d25e8a21fc38b087e)))) (q (q (ReplayFast.packedGroup 6 0x42662d842114b9039eaca97b0817f04040db40bdaa5e19fc4be82e1252100ae0158717303a32da015cb1f01ce2e5c05e86a71a4200ac54580bb13e227cc63f8e0b12520c0c3e387cd103221f40ac8c450d4a042403c807b196e02fc68c8011095a4e049f092cb132e12441f0843f079904260158a8b18fe24a43e587410d4e039c5cb80bb021200420acc02b151631fc49487cb0e821d840738b9701761a9c7058349041606340db801102124dfc0b684e919f902f66908b1f18fe348c38984ed0e16039c5cb834300562a2cbfe87cb06060d54105849d196e12b468c815d11a607c40c780bc81cf4c246918b1f196e29a469080e71a3231fc181802b0e0e2a2c10989f312fe054e3e387cd0ea2206443e8a532be2017405f40e7895a56e205ec02b1516084ca6387c710fa20643a8870b279e0574b21889f306605fc292887528aa5262015c01101ce4c240738215019602f46cd838f163e31fc10889f11a4609543e1879102b23114b81802b02a633f46b383db091d05661c782752d2a4f84222839d196d039e05e8b1f18fe08441c78275172e4c1469182550f861ed498e8c4511d202f41c78b97260a348c63f8b1f042209543e187b5263a31140d286a50f8e1ea4a9894e72d2e0a6c60782e3294a348205ec1a9260a34745cb818f18fe0d0c1c78b1f04220d6c6918e0b04aa0d8426c80bd0f961f0c98887610f2209a40dc939d027a2ed40ac80e703e106a668e8c7f03521acc62241a9963e08441c78337275a1ed43e19305294a1cf2084cc7f1c1604249bf878e833b57a411440bf8e0e0d54c199643113e18c429294990a8a181c427885124021dbc28d88310b7218da03ec19d00fa02fc0d485dd0bbe0a5c072822d061e09642ca859b0d7e234212cc30f045a0674120807d017e06a4149823d0bba177c14b85d1096a481c9a282c711f24dd449d82210ee6214420895a7125e61aca4c8483203e40b42359030845b61cc03e419d8cc2090403e80bf035208f42ee85df052e03942e8819d0b3e16542cd80d529ea49a418786492ee21a6c34290730f4e23bc300419d833a01f4149822d049355849cf422d80fa02fc0d49037033a0a5c7b980bf048253d411e807d0ba206d44498da72e79067605f8241033a08b4a7a807d052636444a2422d80fa0a5c112c3fb01a9067605f81a9206e01f414b80bf035208f42ee85df0ba200b4020819d0262362403e82970ba208f405f81a9005a01040ce80d50bbe28f4c3984f30b5a07d41128483125e13348bb422580fa16742cb829701ca1bec11e85dd0bbe3db4949419d880249a432440bf833a08b42bc823d0a72111c03e829701ca17742ef87a32a3e02fc149825b2732241c8828245049209043308d3d04b23fa42e882fb0b0e02cc1de83070f2a089439291dd09910c1e1838ead1ebe465c3079186860f471cc35901704d63b92116c481088d06763d1824900fa111c12c8fe9017e0a5c3308d3d047a17742ef82410ba208b400f801701ca0674bab843d23a906768e3819d120a2d3c324422d8f460924120807d052e198469e844704b2471c05f823d0bba177c2e883092f5a0b544b6822d120a192441691dc849301f42ee85df061e362205fc24100fa0a5c3308d3d0946471c1648335088e14e4149823d0bba177c07285d105f6161c12482450af244149cf825b296a248400a8095004a1b9c50183072a3e4e0439291c909920ddc41681070856200439a873b0ef601fc04180bf28c2016c0a18f78899313949c8866f06c61f0c3e287910f1222942aa8b88860f14e4183807c8493198403e82970f461c94184830f23ea0d4c25182c904920cd42238539052608f42ee85df0482039417d85870172165c490890706ee13949c8866f06c603843e5874111162ab4baf84c88f4701f4394c59f0171128e223872900f9092619a844700fa0a5c3308d3d0a720a4c11e85dd0bbe090407285d105f6161c44b943f0b3e165c1fb835323ea24841878309120e1c948e38249020e1e5433788f5077a128a337c79527222a249888a8e84931c943d1882d09ca4e441b187c70f861f1440c87910f1209cc124866f0a6608843b89203074250a4a2e8d1b0d1a440c2dd92530e0e2e645a4975f30d6213244bc447071602e23d1cedf30d63d2a223c07d052e198469e8539047a17742ef82410ba20bec2c3872525c61e7c3fd859f0b2e005400b8031258e61cc27987a303e640dc488835323ea545434f830f0822111c3438377105a3bcc959810730e229e23d7c361169a12e498846498c923cb237bd40d2cda047c725466f9dd661ac7b34661a68a01f2300cf5930d63b8a28ed54714a1132e24183b2897b195c4a5431b81320f541e984fb097208ac711407d80fa4c14120831b0c4902b65728b3f15b501f603e84bd012e02b436393d903e607dc15f928110ca187c29b813e897b02b418dc5370cdd058e4a695b925b64b64ada8f0b096a1bb4223841b2e5502b603e80ad012e14e4b50955307fa058c25e831b121601f4056809716ae14e4aa981e12a2a07f409f44bd815a01f404b81630a725a84aa983fd063612f44ff937f082112f6056853900fa025caa9991500fa02b404b83fd07ee14e4aa996a116ae058c18d879f002e004c1cb97eb03c20edc8da84bd088e4b2c8fa86f6897b0bec265882d06ee117c95980bb265a) (q (ReplayFast.packedGroup 6 0x332466184bf085e3562226c44f0d8e05242ef85dd1a1e0a5c072807d104a165c76a9706829311340728539089e56143638beb2fd65a84a6088bb0291114626686e1284612bca4b444f80fa0b3a226cc930a7201f41cb92e325aa0b3c1da82970d8e3bdcb768122888f0b4477b82ce87d728cc52e8a7906c229ca1bdc53313b106060c681f082e3601c2328db681df589c222938d24fd02760b8810f07d63264628808104220a5c65092c30f861e440b880ef176e494c111939d0402036c3e387a910321f2c1aa80ff030232740ae81f1013a0dec6ee849d0a122fcc30e82fd14ce4e0c97a80352ac90dee62880811946227c30288c4830331440408211052e3284961817103fa08643e288731b46328c00884f3260a1bac65284d1193e05f6306926282e30a5c6508c51198209040b88c9d1b46585c8e5817d2eea00ca0bec0790102084414b8ca125861f1c3a8849d14ce06040088bf30276201c9b1417182e2330403c8c510102084414b8ca125861f1c3a8899f06f6057465187171bba12740088a6702fa050c5f9813b0806617c148808d010e08fc284920d129105c6660824100f208646288081133e1be4377823f09ea12745338bf305e60bdcbad81fb139a0aa40b843eb8432314404080f108365d246a783eb0dde01e411f962709ea2fcc24e8a6684a309445ba443f8102050c05b4435869649ca09ac487040a04d428a8c2287ef0b4c0df956317290f66231846100ad0f5e6578bbd18a50f561ea826b04de114416689e1223e113489e43d5af0209bc22743d3895a3e321d9c5390c5217c4a60439d877e090c1ce8553255e1e0c11d4125824a236a1cfc1130f590e76034807507950e3e08f85e725321c6a1b8c2f5283e32a499894c2869f530c8ca8132864b5e4c3e3887d11ad0c6e194832505a10b9e2b2985d22e50876c298783054106b61da83d082f3594411d400382f2000a090c0b5020e1402049c4ed012613ba07ecbeb0a6e22a2030c6e520ae018416190e080c301843f9877b0582344425f4061869e435486d9429096e12e4b7490d680bf4e84c5a40078a72500c05c83f707fa001c1c7805f00c203f409082651c6904868e3853304421dc4901812104ca38ec0d8846f086a569471b91211c55048670b8e0528ba15c4205874b023a384a07ec0b907fa0e3c8e3807d000e017c030853304421dcc428877710c60ef41fb80fd30a604741bb839d0242397c71192211d41048603e85e5024210d41cf84be8243398ca558eac823b0ef426540fd8af2075c1fb892d322101861de80b907ee3ac402b8e9d086a3a9413284831c82602c1d98c73002a245a02fc0b907fa0e3c8e3800707ee14e402f8eb11d26015c74e843504d63a9473d82651c8208742bc831925de3ad429485450bda42942e88e290b4a575caf686c511aa1fba02fc0b907fa0e3c8e3800707ee017c0308e9708de3842030c37700fa14cc110877124061e7404c806108de3a3421f840d28ba0f541e98e3b0ace12dc43c96e90622573c7274061813201f429982210ee2480c25f8e171c1e10341ea83d309fe13545d386591c31017e05c83fd071e471c29982210ee2480c00383f701fa0e7404c805f1c2e384c70784b923e1017e04c83710a6608843bc87490ee2480c8f4807d023a0c6c7318d4d1d1a3a7c2068121243e0b9c1ec83d50e36017c0d6864f0caa15b4030884a863714cc0d88435281a1bdc745800b04d609942068e711c6e301413a827f06350e7674b8e1108aa3a5207ec0b907fa0e3c03e8533000e0fdc07e8e971c2206c4ad28e4904ca5ba471a92cb0af221e44a040fda38e01f429982210ee2480c8f4809901fa0f5c21f839d097e380c206826b0f4a255ca2e802d04ea0b6c7028c051c0d10fe90191e91cc63894206895707a60b6c25b96e91c9d0f5e7468e0f0362569413582651c8e39b4719831d128103f6299807d07ae3a3470781b12b4a09ac1328e471cda03f471943d7813210b48e3853304421ddc43187790e921dc490183d71cc6353470b811d081a0f541e984ff0ada15bc26086150f82193c32a85f887af02648e3853304421ddc431877124060e7425f840d07aa13fc1cfd4ab1c310e768e3853304421de441e81b105a65ba425b84de871f14e43fd83bd000e02e41fb807d007a0e3c72d8e651cc639742a28099081a275c3b8920124060e7c1e98479096e12e4a9b8e5e871f001c01e85390ff60ef405c83f7071e3ad47498e9d214a0264714839d28d21fca1cec0b907ee3a7429c87fb077a254c758805128ba0f541e98e410ace12dc25c951910f23a9401292892bb605521c7c03d0a6608843b887772406218c1c78e8f1d1a3a2432c8099264e13ec27e83d729561354308438f807a14cc1108771240648042a68e991d5a026420683d507a613ec25b84b9073e3a8423c9536800f02e41fb83fd0a7201f47008ded1bea14cc1c787fb1bfa0ef432c8df3081a001c2a6438f81720ff4700807d1bda471c6fd8de508de37f42998db2866f0a44a2240bd8e1e02f2183d335088a0b4206ccd4301b21342038c8530f5a01c412140ad815a2c0a013c027014a028c050885e85c31a649c04269809e034a12cd5991c71052631193db029207cc197422d9ca609bc6f541b984da3a120d4c09b009e1d6a0bfcfcd005905b60fe81f724be133a0acc883097d) (ReplayFast.packedGroup 6 0x90c05795d10a0661cca0182392916153c03582972f6e01f437381f902c20b5a0fcc0af2ba261cc11c806b2356594207cc55301eb01d44cd40af815e08fcc3980af052e01ac1e085c1047201f42ef8293220a03d4343857503f20ecc1dc920901f216ac287872d23c20924157860530e6052c14b806b2f6e60041e083b90a7e01f414982390ba2161c25a88550c96253415b82e9073a114a174c72509ca3f849f882e916ca2bac63e8c83318a063c606837885d31f8cbda42b7b0e6052c18d42afa3ca12d2124d623089107e60fc864300fa589c2ef98730b8202bc07a829700d65edc1e082390aea1bcc072807d28ca01f46c48fb914620c820fcd873015e0a5c1e0962281eb0f046a184890a9102be03e824330e607e496b84890aa6170411c829701ca01f414985df063e1b9c88294450b3a14e429b8a9d015e03d496d832081eb0ba4057c5532bf601d4205829701ca142c1d480af0ffa07f407a97970a5649a47908f25123a3bc2057c2970aa657ec1d492d70912170405793450a56585cb8841f98bbe01f4c3983bd0486018414b8293288a092496d80d529ea0a5c07283a700c2171429b852100fa1704c3986f3153a441411c83bd0ba20abc0fc80af0a560adc168912119c21d4c99284f6856f01f4976424980fa61cc1218293288a170488282392696350c56c82ed049214dc15b829701ca1ff40fe80f506660b44169979706a50ade11c806128ee07e41804249b0e6018411c85ab0aee0e9c9a582b6847301f412485c10472090cae183ae847309242e0859b30e60a5c072807d00d60f047d982392b3e26fc25a4249b0e6167c0078711052e039403e83d1048601ac1e094b704725edc6f18fb12b6e54cc35d848304921b521e8d8730b364ce4acf86e6876701f4281848c875f0a4ca22439d8a5251c218dc07d18f508de14b87250dd61bd468783b10c0a1a1c030859f00fa161c1218223052608dc18d841118f662dc3f18b5f17c631645d78a5d15ca136c0ad8a0886370a5c39280610b3e161c05a8131245a077ca2d95b11086261a0b0c6f50dd61bcc19a80610b3e167414b80e500fa4b6c1a9832127da1a7c18d8a0502c20e7411f855304460a5c2e882372b620714ac0439da5b6049a0e2d4f5038a5adc083839c82c3018414b807d048642fc949406180fa05840308553076501869a2859f0246058428783c7047e0ebc03083010b3a023c03e8db1058a5e8a180c07d2e0e0b42030c59f268a0d4c09183c70116023c14b80e52cb6165c0b0850f047e4a4c379806105825584963833280c3167c09182970b3a165c14981610a1e0f1c11f83af0bba4f7494980e5267e4d1432e853f0ba201f41fb82d32c7a11141248d51092e01f4a1d8060849324bc56641618526177c2ee85970b3e167414b80e500fa147c2fd8d0f05a60b440b082430116023cb2d934506a64fbc124833282c3048c03e85df0bba165c2ce829701ca147c68785fb05a20a4c2cf823f16260f1c1808b5911860c7c1dd933f13d64fb40b0835318ee15fa1d9c243078202ca1cecf1b22ba3c421aecf2d226a39dc307912a863f154c03e85dd0bbe0a4c3ac430180fa090c2a9807507f60ade4cd82afa63207dc3fe4123876a04a49a283b502521ca4091420789021972091c3b5090201f409180b907161974bd141e1969e0d4c7f741238252081c03e81e101660f0c12185df0bba14e41cc807d055e28149a293190246138c6c2832106a607ccaa0928714710abe16182cd0291078609480e500fa0e2c0f042078252039429c807d040e167c1cc81e180960fa41214163877a0e72094c007021714e403e80970e26042c0599691117a169ca4183c32a9615d4498814917ce090a085c09725c5001e29c824d2ad205240b1882100fa5a840f082af000e133496595412841001e126956902925ba429c96a103c20abc0b1800708be1042003d7eb0a7209343cf801310420a643c183b72ad20524b7496a103c20abcaa9839702c6324c03e80071b8e4ec4208882d0252041c959810b14390abea6088bb0851058ebf58b570a720784b50824d19262084ab4879f0026005c0b1424d81ca16a41c583fd049a02cc240821707860ef4a6083d1024656d478590c11e09048e1608122849b16a429c95532fd62d5c0f096a1071602cc271848129820f441a9812305520abc18f835d09d60a644b389511bd225c2094c377268e04a43ca423192ee4aba091c149076601f4168844d0172048c2cb93452ac24b1c1d9844d00fa0b4405980b9024614e4072814900a24d14a628597263207d4a0f9869245e5d5c04b835302aa0ef4c80814b09020cd4a12813b056e090c29f822304622a845668acb121e0a4c0f792530f321d84180818484631c9403e85872592071409487950cde0934886860d11b107166f682651c5904a60838f1b1e223c4c3918eee82470524c34809709c65094028853900fa5a84aa981c502aa04a409141c580a24b6c10b8151038a1bb4612829912ce25441188d28889b55a40a443b382920ed4ab442078b3e4b8a0a4c07d05a605240af84810765057e03e97dc8293113c363833502920a5c64986050a7201f42ee85df1fd2113498a8017240e22ec3439345263211442578353040e07d46e8948d052601f42c384650fc62d7c208815f14ba2ebc62c84db1411119665d8b7b316e))) (q (ReplayFast.packedGroup 6 0x1245ce95ae820756c411782fb00ca05841489641020604260568ae48207017c51d97b905f656c44c281030b1e00b40b9810907ae1734c4a980304be555c938850d1cf2107c1dc410980be04242108b6880cb0becad8822f02c20a440b782432c16012cad7816500ca1be415493b12c72097a0b7c2fb2b6208bcb41964105f656c44b78af9096a49fc44a82c313110586ad8822f05220bec24d4103866a2614ade405f815a040c62b8ae502ba0a5c52e820f00be56c417d829330da4d146f08ef518a62d7c1ad80e10b760584a2687690f321cfc43594a9111505869a28b5f030e063c0c68c59183e0aa41998d911191040e05695b12cd20becb208ef52c4e088c14b8a5d15ca307c107819f18a6494c3cc876115f24d145af9771017606340a181b6815b0d54ad882fb02c2040c181870b160605bc50e81c515b60cec34788f70f861ed40f08ab92c82076c57d829b0c6202b418b8823154e09142d792db0dda64720f0c7912b620bec07081e115fe16dc7d38511044618c4b138afa83c3067cb818af6838b040c181816102de287458195b105f6597c1548afb0c62076c0e28ef483b708bc17882f303ea1bb4c5f41c592521f0c3c8821306060bec0e28aff00be067ca968af7299e0bca0e2c275068a16dc0e2416f86062c0cad882fb052e0a4457f8ef50b6e05bc56d965f05522bec3188345038a313cb4f86eb31810716385830306aa0da43e185110d1a5a5457e416f86060a5c57f82912fde3bd2081c161199e040c53b96172b620a4477a829719961c1c580821102de0d1c5bc83690f961f0c3e09667186e0aa42c787af198e1a949c0854a82df0a4477a82971996086406584352fde30da081c161199e0d14580961701fe05846678707042256c417d83690f861ed40e293b526fe331c346810325b6498437686ef2d3e30dc9758191048a1efcc8e80e11de9040e6638ccf0e0e08441b487c306aa2de4916818f09b2040c542816f0e4d07163da879101fe333cad8805f05261c649a2819f1bc2178477a8b79179a4b0498e8ef3048a30dc0d296970661067e02f986c82c305849828b6882c305840cf80ff2c2e039498495b105f6025c9ec882726fe07d46a296e9038a16642d08eca838b0394ad8840907fe0f747658627024e24bc57c419f81fe4ed41818aff08422bda0b0c0ff01ca017c3ef961713f24442077c53700c21b1cac297eb065d02e6117989c815702e441380ab0b321b1c04d86bb0d82018403e93050532421425a907309e608a40fa85f51a2d02e698486bb0d8e026c05583b500c2184c0918599078e023c04580ef0d8201f405c850f250e5f74045808f01360584170819f242e04dcbe641618116023c04d8161038a5f3415c8f4f0ca5071601287b082c35ad4c4e40efa98a55840938d7f1a0902e6363809b113902be03081288157209c98480b70d8e1aec360860500c201f424e96912906460c45d862b0156328c25a820d18a2239cc6794ca81570184b488ba9082e02e404d83b5078e4194045808f26760ed4030951b00222a0426b971280c301f42e8829701ca02bc02f80610bba177c055853701720f141e3823f0aa219b407786c726120a7406a80b728ae13cc4f28da903e60b14a92966e81df017c057806101720f1405585dd0a2502ae057805f00c20a5c07280ab02c202e411f85510de6023c04583c501de177c2ee807d09c6004422c87ef30b207e499d40ef82c202ac02f8061015e0a5c072807d017208fc2a8848128ae190434b80ee82c3017c03080af01720f1a055c0ab00be02bc29c83c7047e141c030807d09020584077c3c70ba20044a2b80ef12de5f3421c823882c3017c0308131852e1a5a055c05f00c20a5c34b80ab00be14e4271859b0a0e018403e801102c204c49a292cb06a5058602f80af0a720184055807d0022138c1e3823f0b36141c2e88da9187e4b2c098c44108b102ae02f80af0a720f1c04785070a0601f437193452f45017ec3980ab00be078414b81312baa4d149cb4131815e0fec99b81310b2e167c2ce829701ca01f412182930f9e177c55e92db2632551c81b81f5038a257c33e92cb1d96058480441c581ca3b2cad8405fa68a0784055859f0b3a02bc12487190526616402f81c5015e40dc14b80e50ba217740ed882b06a608fc4788237020e29bc5198a79148244fc52b4237855e3c8a0e2c1e1015610041e7829300be02bcc2c859f206e092414b8d0507d657540e281070dce23c40b0c23702c107162cf903728b602bc2e8807d0dce0714a378df11e4205cc0b082cd1d85092605585970b3a0a5c07286fb140612d20f0c0ab0b3a1fec2ee85df03c217ec0a441e18bbe02ac2ce87fb0b3e3fa40a58c93015e17441d8853f25b607840a48757206e00b4506835c83c3177c05585dd0b3a165c14b80e500fa129c46840ab815e61640579345052e03549348249015620ec96581e1193102ae38c80b900fa02bc9a2829701aa49a412485d13022544c00e95d5048602aca9882af2ee23c8a055c0af302215dc03e80ab319a092ca4595410b950abea9897711e5a37bc4c08f2084930924a9a80af31d23d047a4840d1931092605785c10bb24cda11cd8010ec507e62bb929b2a6a544c2d59217004a2e4207ac0e101c62ee2057c0af03f2018411c948b30e601f41e080f5048507e6057807d30a6) (q (ReplayFast.packedGroup 6 0x140c0d1853703ae021c96a93e901fe0864bd98bf72e6a4c14048852b015a5c620d1c1a30a06021c96a82192f662fdc2048c4d01e1068e04392d527d214ec08c853b0355045e04392d527d2265429d876b022d04666b882d6822f0f1c1c6838923d65e8a089c21506963572087c04d11c63ebc0aa40f1810e086408c80db2f66494449b80f101db021c10c811901da4944b9c974b078e0f344cd85030a1a154cc4e40f1852e03fc0568081194231445db8ca3301e0844a9187c70f861d443c8827d04f6088c12296272c1a327429695dd2be102468f288ae811b354c2eb8f9c810f0904a528297010e24340439305012202b408b8297124a09da043c08d010e20d2046c091015a045c089829116c5021e0899305052e045c20085770b4a1484046808701e25fac10c82910b9e146404895d12c7613cc376826116ae075c0568091096a03fcb5b810f0646456c0d18459012a5854ba18cbb196a136468340f181e2024414b80ad02260a4413c930504ba4d6412585192bc909e604880ad022e0a5c98289250b5209dea3790de84bb045c9d5424b812203c410c8113052202b4205811701fe26b49ac88e3300210943fc87d304724ddcb5b4247acc65a5a11ccf1b190a075cbb44117822e044c11c4117812202b40898291022e00cc0a5824906e9045e24e810f022e238c02595b902a908e604880ad04720164148824684932d2c20242478096602ca0883972bca0b4c28296628473021c08b83350136012c0488a0f206e5dc44f4869b066250440df40c1824e27dc060825d03d5082610d810d0e720454161820903f60bbc4f783f331160cba104cff7086106d6089851c823b047402c8238825306641d6411d836a082408e914d025208e208ec5810472091c73b901900b614bc1048037036a5ac404288fb310a059411081a7005a1dc43bc914723ce47a439992ff083644ec14c82750f4a44ac08e8c712281091e10481b52d6209fc14c420984720824030914d05265ac403081b5117223fc47d420980c2453473b8293041215a42b591351b2241c2104c1b500c2453429785d1006e5ac445c88fb310a02949639349034e0884b2785050eea21748a385930d56453c1629423005a4bfc89d4039801600e20dac239036a3cb41048237876a324a104c1b51e5a453408a810d048e00b4b5882371392082491742478a5e08e402c8e77006e5dec3bc87330472016473b80ff01065e2c0b99019047a43320dac239016a06d445c4239a8de44720dac0b500c204a40eb81b4846f08dc8a681d7047108de1cf8e77006e0134297824704fe50541888221046e1dc485388ff0f3a0494a62913a848f0e7c1214239aada059211bc52f0b020294026839f1d7a39dc02a823701fe1cba11bc0a5009a3af494581c903863eac0b2420980fa03dc45c420180c21f7a0fcc715052e039403082a30bc1078612d887f06a5040e0308de080cf0184c59810300ce0a5c0f093450a3a018420441e183c2018438c85e125ca040c14b8c5114da2edc65194b70e1603844bf95e50f8609143c892c083c3040c38c829701ca01842f082a300bd040e0f0810300ce1c6414b80e500c20a4c11f952d0bc221142df85bd28ae0bcc15682a90a3e096c29e82c328de0dfa081c10303c3019c14b80e500c2022cc3981e1156610220f0d34500c20a5caf1840882071c6403085e10b7a4d1408141dbb0d6402a081c0110102018414b80d5016e57940a192c72ac212fa033c067078661ca033d3450e32018414b960b2baa01a403395472a5a178417b8103310617fa0e9c719038b0184450419f80c20a5cabc8619313d05be072933b25b2551a0b2c39f251603dc1214071839201c20a7c0f7024d0426234855a82071c54b47410180c216a2079c0610b4903a605a810103a6061c0f840ad80ca56c417d8ef502c216dc079814f2f724c240848103015a0b645728b5f0412307c123818d01d20a6c18a87b90f7620643cb8279273a088c52c96272c86315a074c247244e059462b815d01d2314c0b780e114ba5cd440292d70772153c179416f86b60dca074c35b01d25c0c3cb87688213053cbdc810900ca56c417d82a912d60d34b7587e92661053e0b0806501e61c2477a85b706b60424ad882fb0d4e0cfc2c780ad183e597c154969f18ae2d7c81b8631029e316434684d92416186a0a7c1a51226539a084c0652b620bec37986870dea3bd4084965f05521a6c2f582f505e65ee41008223029e03ca0b0c05f2e11053e38180ad18ae18c43cd841d18a5042677a835b0d0e017cad882fb0212040c0a78a3b060616dc3848c1f048e0cfcbdc869918b24bac3dd87b70f2e186c4ba86310446589c62b414f98ba332c5e0814f186d04265728aff029e2b6a081d771261256f2079c0ad18b90196ad8822f05f6090c17d95b101e6040c117816100ca261412f810882c30a44aea4103845e25bc148824304ee0124af086ad12ce1be49d895d504bd03cead882fb045e25bc148964100be14342e380f30206090c13b80492856293417886ad12a20b0416298032aae454c45c86592769040ead8822f05f6090cad8822f01e60bec148964100ca040c4c2964d2612042473e939711de555c4f0410985f656c40b082912c8208bc0b78065020604249849771005a05dc12193972c9a39f477c416f845e25bc1488243271e) (ReplayFast.packedGroup 6 0x168a0b6c0f50cf9048e524842117e904562c7808380be02f2038c071022a0474041812303e239e42eb88e5009e572c47d808514fe39bc0168e750ad2291473d81292b26025c1a740719cae0454041812303e239e4532826f1bde013c47d8e7511fe01c40b641158106048c08e81f11cf2175c472810d022a08f470f88c5059600b4020986a822b0454052804f1cae0a44121956f282a143460b81991cea622c4fb816c83e3075c05740838106048ea378e6a810738bcb458e79015e08dc1328dee80ff09bc02c81231cf201fc38e877328c101fe05a812300b239e4083803d010601fc02d805d113644b411e83bd219e05ecbb541a38bae1dd46e7877282db047401680412ef61dcc4288779105213e425d8e7b1cd6013c08e802d05f648cc73688ad1ce625e4231865f0955054e1b786b481eb03d4619411980c2185a07ac061052e039488889f90fbd01ee3068631093e53aa02fd34500f60a5c0fc816d00be29dc50e8a332db629c202fc07b052e018438c85e10b5e61b40fc805f02da1c1c1a283650f861e443e5876105261a9c07a815316f210dc08c8cb881eb03d455c8aa71f9209ec13e93d701760914111807903e2516a0a9c06130da0a4c0b681f900f6017c14b85d1044e24045b88153094a068c5b9422781ea1c1c1a283650f861e4435393d72db601e465384e50822494c9ce913f0446091461881f1848647d4a9841a38e0e0d141b287c30f222dbc59c8b712e0618345a883252cd22d120b6d34502da01843ef85d1136a27e4b6c832b03f21caa0b6d34500c20a4cc3681f900f6017c1aa829723be29e46678b7b178632c4bc98213017603d438585bb0f8e1f2c3e192a12b561ea43c8841500f2088c4528c391bc2090c122830917fe2c0c0ad82e30ebe07c203dcc5102da4d145af829714ba064c62f81f918ba01846f08293175e0924070807b0536068c18482bb17c62b944848847183e061c38c8ab50661068e03d8297268a01840b681f900be0a4c12495471bc240dc033824303460d4c15487192011068e0308297290223ec995407b80c20a4c1248de100f6068c223824a80f705b45d78061268a317c0fc8c5d052e29744bd805f06a60c4417c979f04960b1c1848241047a0b245f18ae519a618cc03d946f22f645e481390ad1f86181cae7858b044e1db203dc15b0ba201ec6df85270a820b9203dc15b00c2174449d986b044238846e682e51ede40ac802877100f615041c7424ba68a07e402f806704860a8413b946f04ba092a13bd46f21b9097603082970ba214a4a4c88590ef6275ca308031242a1d32125c061052e39fc47d90d2849307e402f80610492068e0b6934503f2317c18496fe8327083c572416d8e2217444da806118a244444fc85e082c30184a9640db80ce090a05ec161017a25345bb40bd834e316c05e8ccd01b62bfa05ec1610c461c5c06b80bd23ca1b3205ed30919424c1453a8d7b239e2bfc5bb802b0286058406b89b50c460d3439b80bd186a32fc24e818d02ba1d3ca1a961282c3332c62d870b02da2ddc06b802b15fe0584b29814323e634ac25f8cbf02b62fecb2f9227186a5d3c16082c506720e8c02890c308d643420b6c161199600ac06b8aff2ca64c24666860d006612d462d8211299605b4319833b17f6597c61a416d842e00ac3068aff01ae5e4c10894cb064a1f0c3e286dd17f61e44439891902d2589c26a8223194233140cd937f040a32b49298285177d035e1878ccb02da01f401582c918b6035c1a8832b16ee33145498afe81af05b416482bb199600ac666860d01ae0b1c02b811f05f60cd462d97930f8e21f44db8193069630d457f868f2ca6084499087e3064a18bc316858b0b221db4152419382da0b241638ccb00563334306805716ee050c57f416d98b62bfc1878ccb02da33349848b7700fa251c6628a93005505b60b6830f199505b617d8aff0326127462d82110e0e0dac3e288730346085c3388c3506761a3c015860d123205b426a80f70db633120d1c02b16ee5acc62d419395fe00ac0c98cc509aa068c06d8c5a83470bec015821727b619c46658c350c1a20cc62d419395fe00ac62d830f19965b6c5bb89b926a105b601593512612331466684d50609054e1088153298d036e10887070d4e638c1b487cb0ec22ddc06d802b0233136cb3540db96ee036c662818f032600aa06dc0b504221c1c35398e306d21f1c3a88b771942046465680db14ea041c0b68ccb08522adc24e802b197e050c0ae975082db2ddcb6d802a81b712dc3e187910f961fd43e3881901fe021c66097b3294a10ac06d816d177e332c3fb842d0b764e74929920124064f3ca1489d1081d046608c86a726fe42ba08cc40b04221c1c35398e306d21f2c3e08b7708464dfc3fb8cc52406130ca8087ae822f09b41358f3c81db021c121409b81220cdc1848091010e026c08b80872e72024419b967d25aa4fa40768119077a14ecc318628822f021c04896a701375d24c294091847a024404392d52e72026c10c8cc12f663eac07581171d96092c0d183b52d4e03b412e837105a1097604d82ab005e01449828db0849723ac1548d5c8347021c96a93e901fe068c0568717302621c208bc087043208f496a8fab2f6633049f4829701fe08ec1448117034656c433a887083472f84b8c4117876a21c2048c23d022e))))) (q (q (q (ReplayFast.packedGroup 6 0x46f443a380aa30221cec00113fd0e3e0009580871b0004aaf437f800227b21bcc00132290dce02a8d8686e30004335436f80aa3b2a1b5c05509a50da60008cfe86cf0004b11435d8002285a1abc00130110d1e02a89dc867f0154c75433b80aa528219cc00123690cde000932c86670004540431f8002578a18dc00125650c5e02a982c862b000445a43058002629a180c0012a8d0bde02a948e85eb015483942ef80aa596a176c0551e090bae000927685bf015416f42e98002572a16ec00105b90b9602a8ab085c7015421d42b780aa2952037c05500dd0abe02a8a0a855b0004a5c42ab80026012152c05513f10a8e0008a46854301544ea429d800257d214cc0012ba90a5e00093b4852301544b9428980aa26ca13ec001242909e602a89ae81a7000406940cf8002033a06ac00101a909760008298849700045114249800228a2017c055005d08e60008a18846f015428f421b8002290a10cc001144108560008a2c841300045384203800229720fdc00114f107be0008a1c83af000453741af800228da0d5c001151d059e0008a8c82270004544410f80022982086c001150d03fe0008a7a81e3000454140ed800229da075c001142903960008a248197000451540c980022a7a063c0011425030e0008a328153000450d409b8002297a048c001152d02360008a6a810f000454c406d8002289a02ac0e5000302340008087012220d40368835294a02a40469309042a000403e808701fe12d44e780f702d6479c3bf93a52f3e4ee402a8c3f0e5e01c2036c4ad00d90236982806d011a000405492cf0dd608643f58835010e03fc1488625057e530cae48b4f00e20474294946f06ce0ef4bc597bb2025023611e800080db000414b80d700020bec036809b260a02345bd8c5f20b21f1c43e8087106a52946678625093a181446b80c186122ffa054c001059206ac000409b8002021c048c0cb2f2a262c785408d80024c1481b807d010e03fc2c78625047a0b2408e80711806406a036d305052e0234492806c811b4c14652406d98a201b465180810422000417d8087068a189430287e30dba20d424e94ea80db020400082fb0e2e377496d849d00225acc05b4051935654fa018d5930afa5062005d0f50bae43da004c92f00210006076829100a2000400580090db2013c7ff810d00ea0864c2982a10dfa27ec92c400b8002021cb538da317d100260768051010e0864148810d00025114004985317d20a8405686fd02ce05a48d2920f1b8a032449b9481260a59ca004d30501da2c4c256821905220004a228051021e086c03a8009001652cc249810d01e2059c20595412986023404882eb05863edc018806c81230b3c4048352811b086491584f30dde4962036c087059e0aa45a7802d00e2004404081730119002e028810d01da00042a9807504320a4410d93050ac603249078c17234a596c1674009821a031c39c8d72800301b4041806d294a01440868001126e4c1406189f70cba07ea000c08701fe02b40d780910bae0024000800b1cca2fe4874406d80a2043407694a5106a021c10c82910446086c1da81eb078e030498285630192032c0fd8f3907f20e246d886052ca204cc19a8209047601540368091159607bc5508acd24a61e4c3c888730f8657145f884db2781024604380ff035e175cbc38e6480db021c14b80ff08562fb43a68801097e00d4ac44051810e0a44076974919825ce40759305294a01b49e886ed00a212641e588ef015a00ca036c0a9010e03b4048809b2e92330403680f1078e0e2c1da8113010e03ac03680ff13960a2450397bb0a01044e075821b12460a2453140a98dda4b3a04ed6210441026e0768087198201b498280eb25aa0864148821b052e4b3c375809d2fd608ec46f81d7010e4b54b4b809a813b529425a808701da4b3c0488405129e1bacba48cc100da03c407592d504320a4410d80ff08f2027424a80312c8d02766a583f50a1a2fda048c0ed010e33040368291126e024438b96a71bba4ad433688250152080c04e833510e1024604380ed198203acba482910122618c9e886ed022601441e580ac80a3086c9579853288a10642a18b13071a0144a118227ab725502089c09127a21bb4043893701da330404397392bca476414495872bf9024698280ed010e5d24660806d01e20244076809b01da021c660806d126e03ac148821b010e5ce4bcb8113010e0666145808081e34abcc2983ab133502460438cc101d64b54b9c80ed01e20244113945681e303c449b81af0bae08e2078c087126e330407580ed046e5794a8482890a0a066495f80f0846f021c66080eb25aa5ce4076829717da0244113c0f106a60064154948d2a820ccc95f85052a1107ee064930501da086c10c82d305ae469401796731f5506be04380ff2226399cbdd90ea811b0ed407f808d1aa61f54bbb4199897e10fc008410f821a608c087418196562cdc5528d2481a30d5c0c04019a3d600640cc816b0a764af400880d12846530caca9651044e02dc0d78081028612fca2b941f03f6605c0f282371fd906be0688227016e14eca118011033205ac95e82c9035e09240a18080849300b411b81e527c259ba11bc26f1d99034633b80d0844f14ec95e816b03b20b0cada91eb002a0664a6182c90696507c12f81f18102263caf2419980c2) (q (ReplayFast.packedGroup 6 0x31840108293176216ec070815d261202dc10688171036207c3db8797027206f413d818718420914bb6402183c602dc01081d318c21c641498bb102d231ac636870301b2319431881610a06040c04085bd02ba44fc61081e9034a00448b584db2d96050c406969917ca0bec216961f048e20220f4c0b718da026c63396cd1411078e9a2802198a209c404d81e3016e0e54107816901b2611410b8c6918d631b43818c650c6200440f48c670336008418586db26a2065409d8441042651fc053830728ae0fac45383ee861731b419a834b1842581c34788232c3100860cd8395042e31a40b48c6b01b231942d785b50b6e31845d8878301f64ebc01083e7040a0e6c1f58431274a468406b847128ad07a63818631046a07a428b86af102a174c43d427182d245aa0f1c169020200448b580810286069c636809b01aa581c1a480bb1e5e3da41668ed082d305a40fc825c82d331441498c690966120406c8c6501364f6c04080b701aa02ec00884a127c63d6a06ccc51010200441858c6b03c612b490e842d074a31842718359016e05a404d8143094a09c406c84c50eba204423a842106fa31a41af977306dd131626280d984e21c4c00881e32c9612b42718359016e191c26b987309e2319c0f986990656251c06c82c31aed13160088359016e050c0f19669016e0834610966f254909c61858c6b002212941ac80b70286078c256921d085a0834636916b09b611dc4098271291259a4610430b8022078c04084ad06b202dc10681690c8e050c8988ca90616308414d895b26f631b20f1c1e306b3085c62883a52cc20d720f1c35918d2026c2958bb101c2058462884ad0022020405b820d17ca14b40a18c6b28ae468c0f184a5006631b428e8c6686b3174426241e386b20204a2b815b094a078a296c30f108914ae14984c598a20e941ae44718b9a03ec11793b10f060aac05892e7098911762388c48805300a44b08fed235211748e04527875e0932087ca35021d006e030801a81932e7c064452585d2574a12cc25924cd1486186893c8a3f01f4438443b80c210ea269c45d09a506b603081ac842703dcb4241938426064a28ec07d0cf10c4e03083128a37018470e451980c2554a289c0612a35142e03096a08a130184b48450380c21782022c0451d6d1146035845089ff07d442b44f980c2212227ac061290513a60308bea89cb0184ac2439780c25faa0a5c539029602cc1cb447d94620b5a130c06104c10cf6250847c837b0cf40de44df9272350a0d0c3350341136636b8f2889a714ccb3644cb80fa1a0a0f4c70303d1132602e9472898701845b544c18ae6238221cc647087111c6458847102a512e637681c4895700cc32b943b21c1129e79f826520f9128e03095530a722192003c061000d02e603080b924b900fe22c92c92d6e00fcba1449b9972111c1b0441580c22fac2d0861f082a02aa24cc537015603f224bc7090bb51256c7386b88923018445e448f80c22d5a246ca6504b911a633483b288ab0a3c12e4387a45e0eca1b0d37931a6527a1adc0b7017603c207ec06101f90c9603085a52d42565a17fc2ff06490c661e093ae84d317cc351823683a305ac4a096e907f24b2a0d8d0cb097d06be8869115097e115487f413986b603843b24131a36611a48df412d8dba61c2089c1af0356043c1b08112811302bc0b5812d11724af4057816b001e14eca01812d026204e48f580150032175cbeb826d01120c64c418fef0fbe335209ccda1238e0742098c131025a2094135807e826304b40b580af117104b60d8826f0362006495e816b001e02bc09c812d1fe204c48de41398a76500c05792bd1d5e386c0088aab08ae3a8a096c1072f7604e409641b1a57a05ac29d9403238e003c0578da1036207467a28f651bfe528c04e41b1815e05ac6d080190d4e14eca01800f257a09a40e88f5f036237ea134cec51d9e4b442b488b130223b1a0e8c011015e05ac6d080190d4e14eca01845715563d4c6fb81b183465182098c1b1025b0d4405b4123964604b206bc2c9024605ac06b813104ba0ab418a824101aa03dc0e684ad03d65c3c004927f0a1e14541c3834b03a1048e06b8241079a04c412e823d01aa09a443786ef27a5035e098825d01ae03ec1e540d7826203540e684f30dde4c2419a80b505f60e3412280d7124a09cc3c687c92a7e3142000c001024512260008aa285f3000417c4465800229fa057c001015d09360009218844b000411240b98002093202ac055017105be000816e800f000400340ef80aa03ba0b2c00102c9117e000896288a701549fa4269800209a2228c0012f6d113e000890a889b0004525441180021042130c05504c1112600087f0888f000445f444180aa278a21fc055113910ee0008612887301542a14437800223ea21ac055101d021600080848863015446f442b800219ca1c3c001070d109e000876685670154159442580022932088c0010221108e00094d8883f000455e41a180aa068220bc001121d0a36000828c825b0154096413f800204fa20ac05511550ff6000908c87ef0004c55432f80aa0cba1fac0550ffd0fce000872487d70154bcb43e980aa249a1ebc0551ea10f4600089548797000456043b98002640a1dac0011fe50ece000938e87630004b7b43af800237221d5c001084d0ea602a92c4874f) (ReplayFast.packedGroup 6 0x472106c1ff0ad207040f685d1058e3df416482671f12291484e41ff838207b47be8061213607fc131811c83ff07040f68103009e03d414e93452a2907b604c806125e607b4030821104de624c8cd41ed83fe07b47a541ff80c24bcc04c41c1a8de03fc030917904da099c08e907904820a4c23294151d063f0c188831d215a047c0e082c922f507b61498d910421026602f81ff01320834120831500c207b2106c20d03fe2b4402f420d8426026604c80ff80c251bc623409981fe018410888b90526026404a94d683830704908409983fe018412080991bfa017c0e9821124263d2c14988b901fe058415d820d0de200641de8f671e8648441d08770841b4e6c43f825a813309bc0ff8061048208f40e98211242603fc0d3919b208a3acc01b809900b6041c39840ff816e083401081ff04820584030829300be074c17d8a63117222dc1228d9106c61f0c3e287910f1203fc05d85551bfa3d2c08287190102140c5ba85af003a09ec5e2840d1e860f4cbf482c70469086e1378dfc81ff086c9ce80fe846b09bc7ea81751bf9084e06a816b0de108460308a6283ff019c02f839100c20f341e388c307a507b61e981ea83d301842e881e930d640bc1378edc83d34c94a4c41e3827600cc23381750079076e05294532829075e09380c507d507460eb830304225d4c3e3875103a232c49848b6f03b607b44958ca683b7074465885d126122dbc1a18713060608441e581db012e161c2eb882708120ffc24e80a70cce1814a8641db8ba21c3410897530f8a1e243e5876126120ce49eb80bb0aaa09149ec81f32eda30bc0c6891b01a107462e881d106725b6c1ce41d18ba20d142c7830304225d4c3e3887d2b720e7424e812d825a5a320d7c1a5093a01f40d7829503a2018422f80bd817a12240eac2fd0001074603080bd129a122419b837f06725acc22f41af80c201f405692c9052e0cdc306839c834b001c03e8101091e0694adc81d126fe06ba0e8c07d0d020184056845f006609dc14b84a5095506be34080ad0936131c9448dca834b01f43408101072e018405a83fb09de13b4adc81f303ee1bac377830109a2106c1db8997015a117c91697050065052e08083fb072e01f429b820701fa10a427795b903ee0c0419283b7171602b44af4139866a04e481b40e1866a0b1419695bc813f3c641be8eef2bca098c7868d151e3e1b1c130403d81c202bc04f8299007a01ac1d98b8b1e1e2e34b5b826b2aae430c27281be807b027c14c823f201600f421281112186571c09cc21727b259d40ea409f827202cc24083c1093206b411f808f21a6402c01e872d21aa027c6439056807b4374787803d2d6e434c4eb8771240247a4aad87a5210e435209cd0dd21be175c1378f0f2d520e7c25f823f0082076a070c0af00d2038409c814b010a06940259315037906960a58033011609bc78d8f190bae06ba0a5c04b034a06f48f581a5029610120dec26f06c1069603395b909de13b40fb86ef047e012c13e8454827302bc034813902960694005808300ce052c005803308520efc599802b132e611a0d2c0af00d202140d280330106022c1378f19035f099c77780b10b0606bc963802a835f118c22584bf05ca3c520d2c14b0bae5da20b4c39119e663cc0784139829609bc09c97690bae628411f884f1dae4804aad8f11077e020a09cc26d00b2099c025813902d24184adc827c82d3628442c877b059a275c02084be827309b402c826700661a04297804b0272175c27b88590ef614c4abb84be8273445483082e9221a1aac23080971a49038607083c3009604e41c983f904de3c6a09cc5d70786020a070c3c3280a038488a85d701050386070814b1a92101406c9405047e074416940e1a80a03640709405035e175c033802a81c35b5c25f4069815e052c07090f7027205a403483b482d3052c1d590eb0296444c6a483f91e3a00f40b4864b2c7d05a60a5900f0786444c2948d49096a0fe423c8f1d13a200f46894139815e05a41d580af029608fc80790eb015e012c98a813882d302bc045823f015e052c1df90eb222600cc07090f7201e04e40b484bf00820694205954f28d21f9a0d2c53b238a1b84aa495e482d3052c80792bd058a443c851847b22024fec1f182e4827302bc0a59113006614a4025804513a62cf4a7e84bf109e480446591012b725312070c0af047e0eac0a5900f22260f3c875955b0fce1dec4eb814b008200f425f8f1d073e34d206cc3c300960ecc1ba8a4f301902bea378e59015e399c06c8139009e05a206cc0d901c251bc72c80af1cce1b5c0b4c26f1bd904e606c80e128de39640578e67097e04e435398811cd209bc6f682dd086e0d3c9c29592827351bc72c80af1cce04e42b48e5d010a580a09cd46f1cb202bc7338e650bae148c2c988610ef609bc68892d11bda07fc73488ad1cb50386a378e59015e1d3206cd46f1cb202bc733826d00e1026e3868a84804331440109309016e0364632816918d602040ae81a5103e1d54070820d013606f4008892b05f6515c2388bb10272061c0c69649184106f6070835c834b05a463580d918ca02040108631279e10b40d2921718ce08d400841a583e64f6401040e18102008406c8c6502d231ac31881d302c2004443f80e1279e08d42168c6710760fc490b40e181360364632808103a6))) (q (ReplayFast.packedGroup 6 0x99600a83ae84c700541d3425d802a0e7212dc0150719095e00a8378849300541b440c9802a0322123c01506ad08ee00a8338846b00541994231802a2fb2116c0150555084e00a8ad2842300546464201802a0a5a0ffc01504b907e600a824883db005456f41e9802a2c620f2c0151665078600a8b2683a7005455741c7802a2cb20e2c0151a65070600a88ec83570054578419f802a33ca0bcc015166905b600a8c9482c300546974087802a021a08fc58d0355046600a833682070a242c2823681b709e41784099802a11340154067834e0c7c85840618082197c993405f8c1a0bfa013c43d090a3ea2012c6571641007606a80d70efa122c5f44015b0e60074033801d00be074c121801501f20f1a00ad345004a013c1758301024e10dc1d8831f00be05ac1c48103010a05bc1de801d0486005401381190526026438c84ad250e402422181a12d2e44948948529005a22cc4af4027803a02642e880db047e42a400a4025803a00940338014804b02642e885292106017c03c8025078e00740308293004e3644503402780c210141c84025803a090c0e980f8803b017c04c85d1047a090400a8025003a0b1c8e3986b013214a404c80610ba251843bc87730fb221442af9499004e2b1c8178dbb077a40a2013c26f24aa3b741de8eda803b00741208015047a017c04c85290ba2009a012c01d0482005411e805f013217440128529004f047c04c80610a52174480d803728c21de43b987d910a249542af9011077a464a012c241002a08f402f80990ba20b1c1648529004a015c01a986b20a2157ca378026804b017c04c8529048200542e88025023f4144aac40258592018404c8529058e0aec120823d03a6174401b90510abe526429f84fd28c251bc3b887771006218c09983c7004a047c1dd4133877a40bc7b8888d2059009e81583bd00c50076120805f03a6046438c85030b7e007401383c71336047e9a28300803b040c08c87190a0616f419a8293003a0afcae489ba804f1c640b58147268a0e240d0401d8e32140c2de833502060a4c099825b003a0af4ae4401d8232017c120801d077a009c11e811e82670cd428f401d8e32140c2df833503a601841e3853d1336228c00e988313be26ea08fc099238e07a2013c5290131009623c83bd09061d8c8029407204100560fc811900be04cc38c8503004e16f4081816100c20a4c04c801507160e2496d88a30bc6140447296d50c06598c18891c71f2208b408f82a700331e843bb89d6802b046402f81330e32140c01380610a021c6408c816d0032017c0998503004e018404c9883002a55848f58f9116aa00941ad8305094a0202012cb3d1c0100660bc802500be12b409980150732141c93f816d2ac2007408c80190e32140c013810300c20a4c2808d9106d63e440f2925b060a37ea0bcc05f0266046438c8503004e01840bc416d8232017c09987190a06009c081806105264f4c10b84ad02da05e6c41850082db1404b6a969f0f55009e38c802701aa05ac9e940278e32051c05085bf07124b6c45181a1263201c40fa816d0562009a0a3d2db076104ce02f8061079a0f1c38c83d30a060074c41850125b60c0208cc201054a046207fc5292bca054c2808a070cb249f207ac4ad24b90266030813301ea3d94bc681c100ce018409980f51eca067c1e781c104860a4c75980ff013205e408181470c1e4b640e9918d04620ef4b7484188133026438881c501fe04cc0308eb303820a4c12180f51eca067c0b08103123e051c307887f250e620cb6a8389231a08dc00e82b5046105e607f813300c23acc0e08293048603d47b2819f01320584307918d0aa651140a381d307160e241de8231255e106421c967f0342095c0f0811c828f0704121829300c204cc75980f51eca067c307918d288a0f3cc29821d0552360207fc0ff01eb4d140a380f506a605e40e382c3268a067c1e7809900c2040c17c83fe838f04cc0308ff101ea4d140e089652226470caa091bd08de2b320bcc10303fd051e0308133023a08440308133268a10dc106413383820264297826d023a099c0f68133034e019c06280cd039e071c0e6824305263eac017811b02f2051c83041799f56033406287cf282a143411d8c17056612e420f41479c7a3e240b981468267070403381ed01ea099c0e0826d023a04cc1099060826701840e0826d023a07b407a823504ce05e409986d70582413a099c061038209b408e81ed01ea08d40bc83530526090c133852f0266413c7c482a9288a13248404235a67a084e36b8133826636120bcc29b03da03d40e0826d023a0d4c18889650526090c1808267006e5dec3b8879d02f2049c7c4813305a505e614d813b312e0b4c16c8178833f067c08e826d033e0474030919b00c2624c108c2632135067e04c8061033e466cc49909b04220fe41328f64842301840cf820da8de45e20cfc20d3126084c11a819f042108d6c4982350131084ec498099042608d61fc82108427624c030826718163e2425d9078841b14bc0e090f504de099c7a59089052603d4a0a86d726d655bc188831d1fa6143485a95770ee21e74c4b82d905b640d463c81cd17ed07fe07a804d05d613620e0c09900c207040f683f903fe466c7be8267211107fe0e081ed00c20a4c02781ff041a09b46058423023908360ff820d04da) (q (ReplayFast.packedGroup 6 0x9041e08481047e07fc16093af056625bc06d82f312ce02c498f405fa8de025404383c3048201e401e8c49078601dc12084e30902017c1698445125e268c0154095878601dc04380b10812017c08f4087812a0f04120808b056e01e411f896f03fe4ebc0438016812b01dc1e08095024e073cb63809989320ad204ac24100ee0f041e180792d8e138c240990109320b4ca378445007a24bc04c408d92de08c2043c4b3056501de12084b3003e020403b819f0606008203bc4b3003e0204010830301e2108466b831903fd007e03c8017a8de00f2009c61f00020f1c31181ff0452004c161835105921af436183010c12137a009c1ff00020ffc1e38229002642dc27f90b10906005c00f831f026e0eec5cd91e70499004e00083ff03fe202c03b8013003e01d44a8407780020ffc40581ff014e12b492e8db926060a3a02fc6c7040d002e0f980ee8003021c03b816b07f207fc3c1809700160c3c1008119066a1274184808305b60dfc02f80008017021c298807702d60fe40ff8783012e013c98a9425016a023438b894d20ea15948f2985f02223614005816f002a516a046c08700ee05ac1fc81ff0f06025c0279315284a044425a824314ca5904c2982b30015021e0b583f9011a021c0b58077012a013c98a82d5012e0fe402780b52a721414051827d06120c3c4b68201099a046404182db0476516cb6d837e81474b6c1d681ff047a30b2043c16b012e01dc08c809507f2013c07b8465057a531449a84cd0682021c8bb84db047502560b583f900ee013c98a809505ae07fc67c81d6812b090406c82d6811b1e0c0ff4087a84a41bc133914880ef0ef41e18035b03e0f1c0f5809703fe046c11e83c7009e04f49d781eb071200d405186ef084e053c03b81cd066a069c43780850dd605bc3768701012a0bec13a849d016a12b4046812304b60d1c7c08245069618d404380dd04e61e3444887c906ca1a5461386b1042225842ea82490c9a1ba206ec529029e163c01583772bfe414491998a10c1a40c2043c13301ba021c9a941339fe2470c26991ac8247013c042816f029e08f417d81ff04ea12741408585046e178c09981231816021c8c6919b081a1884822408781ba163c35584d5051a071410893bd010d04ce099960f0c421034b1782671d3504ce7018e271c52267471241238a52053c0a0803720a251843b887790eee4804399886328ce04cc8184077a3ce01da051c23d012a07ac1e3838903fe09d41b98123014a028c062886f03421bd4a8a89691c7e04740a0d50529e25182091c147078d02560f583c7052e2e8c0a34035847a19dc01a850f174659441648122806b0afc0a7804f03fe00d4062809505020b2411e8077a74a01dc15783ac812b08f416491e7274a04fc03b85f508a500d6042804f047a07fc1d88437084e0b2404a81ff04ea2c8c0bf89691c7e068402d8035023a448c6ba919311f9046e0ff93af027a050412183c703d62994119828704e2013c042853b02360bac0a68103865e187c081411b848607fc1388a65023607340a6c0bd2901046e1218263009e0314017811b034e09940eb81ff010a29940d489c105220d44259815d097e02bc82f8035011a057c0a684572202099c82d415f8e861d1c901877702be00ac2c794612225057e22b84d520b650a4877414183fe4ebc09e8141024e01340e781eb018a057c532948082bf607c0aec2b304e2486c4fe4141878e05040ff93af027a02141218a6504e2002c05ed81f0565002e25f80af155239fc82f846f005602f4005858f22261c8c8314141878e025c0b5413da84a0f1a08fc07d182504562f3899c81bf01f40af865d05a50376015858f017900c6998932f006103466d78a9b0fb5032605981a4818308542c781f8817f0454048cb030122030417d81fb0106317cbdc98b70a420aa45bd89992b8a088c11787c317861e44c1c4091818207ec1078083187203245bd8c5f2f7262dc1a08d830f8e1f2c3e187510f2232ec05f81431986057425080912ea10326060894d2f710306064830f199e250c06040c981821274adc8b7b03f6020c62f88870f961d843e180c1093a083c4de80bb084232c40ff80d1023e079c06e80df019205d40f18141027a1f5c01e411f86aa1c9c0c78783194a0f6c66440c183f6083c041811f018230e462f870d110e4bf43e38cc30ea22ff4b348bfe8183058408f81fb0106317c44387c70ea22ff40604161823e07ec041803d18be1c344438d3f0f9604643e08ca519764dfc236845b2cf633220abc3092c4d047e08f813b84ea07fa08fc1fb1786317c08c81050f0632941ed8cc903f6020c44387c30e1a0d5410780d11a561c9c09d8187031e06445bd8c3906960eb2068c15702b605745ff8cc30c8e2642064cb7b206e06da05fc1fb01060c34b139641044660e45e140918ec2063405f80d0811b032404680bd012205e43f08214817b047c015408d82da2e940464091a3e602440b084211a11005600a80bc85d3005424642e5802a149a16ec01508e10b6e00a8488849b0054126410b802a042a16cc01508bd0ad600a844e8057005401542b3802a1122155c0150e790a9e00a87b2854b005421a429b802a580214bc01510b50a4e00a842a851b005458a4289802a0a3209fc015027d09ee00a83fc84f300541fb4277802a0f2a138c0150771) (ReplayFast.packedGroup 6 0x240a018c0310152000c10a834503fe07e49bf92610f064b6c2e6806d0dda1c5c06580552a7e1f14439817d0495015617d82a32d3e49c4c8e4029847200a41254031800600c410a40238046092a018c24b004607bc1d2827880471a9c06080e5007e00a411c868f006202a41aa81f90e0a032c30686310d62223c444887d0a22008c2da85b705f60a8c0f7821905ba03aa014c02909aa01b402a834b1fa1015610b81ef095a13ba014c0a9006207e42c78055005218ec17d857b00a100a601881ff00aa1c5c10b80e5005201b4965978327c2160c95b82830dfd00a60fc858f085e00a202ac1f90b1e00c405480cb0c1a014417d82a3069609c44c2403f94d207ba018c345015100a60fc870503ba02a2011c631093e5a3200dcf451e3a37fc2648ed080270a64121400380524f640fb81f5002610542d08599104e01f408580230e264c2435381ff06de00c4271981f056a017c19a834d003618d412682370bc601543f7828f3056510401f8aa1159a105c2c482a3158a537c0c6810528de135c00193c7165d01561448242806300a49ec801300fa07fc0fb81f3104e042c0118713261200c402a85cd0512090c0da82991a0901560ff8415021601540da8299047e3414147822d25f2047a02ac01b049a0fa425a4031802621dc014c0130e2600c40148713002600c403e81ff092213d4011878301f64ebcc1785cd2a2226949d882632eda340c35f882722fe137c498909080534c2405b8013004609dc11a981f056a0044040834d09ae00a2018c1ff092213d4274862700de188c413843f0a2614243c180ab2796132c2604029816e050c010966f0376067c0788c4b0135004e413801300464c240148ab7095a1caa014c71309e607dc014803100264c2406a81f300460154948959104f6096c0f84055aeda181400880b70042021c0cf835b19de30f438684d72edd00a6018801326121c4c41380232a22015403b8028810f008404080b7113e2a4c67240778c0a017c06a808908060f1c010808100220e6c0a181ff0f0608d426b8a93067a33a2014c0d50da21b249c991ed2ac200a4416801080530354014830480ab00c425a88268063004c38984f303ee209c31184b30d9656440189271083609da018c6232b22096c1f640138e26025c41393d907fe10240fb80a70026188c25984af2b2254345ed841d188607fa009c09707fe10249ec81f70062004c02a861f0c4e04fa02ad59104b5004e04b83ff0812029c9ec81f7104e1c4c9848127063e571c018807700aa187c3138e7d07ea004a018c71324e20d3401840778046209c04b84092612049c18f83ff004e12b405393d903ee07cc389976d00ee187c3138087059e1af404a82f507ba020c056815906fd025615095b2810f0b0c15c933107ae10cc6764077812e10249848127063e1c4c02ad59125221b24169827b2559009eb748dd105a5008e3899309107613cc0f981f70046029c03b834d24e2089406a832b07c2093421f4023904e20ec28e802300aa251c195834d059a49c4013805f0331009e02a871309e620ec413832b0c46008c0f98027242d0156011805510761c4c27981f3242e209c248802709c64a0c22280de804f12d413b80270b9a07fa02ac71309e607cc90b88270a3a188c257844505ce0b4a011c71309e607cc90b81f703ea20ec34c851d096e1a9c170809726fe0f8403b8409069a168420a8023010e0ea402a4087af820bdc3f6864506250156a1082b31e323c7c7818f0f010e13742f3883913b5008e04b84090e2620ec27981f303ee0b8403b834d2aae10542d083e1242e07d4984851d012a07fc126805525561be4144802324963062011d3630046105a04ac2e12aae4dfc41d83e10b421c4c27981f7012a0cd40f99217085a07d498483f3104e12740ff824d00aa00ac11b92c306fe0a4c123869d0f8e02ecc0f8c0d1032059c086837108fd0256087802a810f3c6478f846b1e1d01de34c86cd0d9e187c17184152a2617245c7841c80c72fc456b8c1c80c30ffc15b84088097007c02f80b30096274c03b806100c606f402f801f0166274c1df808704ce423cadc8436810f19642eb8a1f2309018e00f804b0cbe017c0598061077e196c8c7807700821a443b891e9047e411c09d87a480c3018432d865f02e250ec8bd4061810e1964a3791708097007c02f80b300c2012c031808782e250ec8b64063ae2e4c9cb9f869109fa08fc3bb8f75263640f2025c05f0d02021c030805f0d020efc025805f00c6025454a809300be007c0b48099012e089a04cd5b9082d0256169805f016604dc249938b0ac24ba2031c2d305ae021414e88f5026e124cb74938b31a21342030c05f05a602cc030806307b208fc47a8941037e219a043c3bf010d018e03183bf00be1a04043c1ff275e0922031c06100ae017c16980b306f6018c043943b1f85021e02f80b326023f1411f8f6f2e7e60048fc826704ea076c9f9406380be02cc29e82d325525164047823f02ae25042b0821f03fd018600f805f0082018c03081712e7e08fc7ba406180be0f641df80610261018e00f817700be2eb2030c061167a08fc0314077897e015c0d8865b1fc9017e03b83c3010e10041e0805f013251bc1e18087022e3c84137911e80bf021c12083c300f2017ca37803d012a0b34160823f164a09bc31f4095811e)))) (q (q (ReplayFast.packedGroup 6 0x48401140098016006c19a8009001e088c0ff828904e20064001820709d21e0c16d88bb01060e3c10082d90842074200cc1ff050a08fc00d800b0032003c01380d50efa007494f982a803b00743698276804f006400783fe8017002c00c8b128017002400d800b047e08f41748026801713bcadc800a804f08fc11e8009001e009c42082e505bd009e00d823d00120b3401380ad097d009e11f8009003608f416680192f3e02b43a696a90066119c0ba80390085006e11e800903fe09fc00d80030296081c27480e10271006e00181ff04fe520411f82710032003c3c182b30c7660ac05f8015316251aa00cc00f284a000400c823d03fe09c413f94810f0610a41594019847a0024ac7804f0012003c0ff828904c609c411f8dc7046609fc98a804f053a14ec00094250792040c0b181cd018a0a42004c23d00120b5c0ff827f047e09941388263024e0b5c0e481c311c634a4013806d290218eca2b4009847e08f400781ff0512098c1388265046609fc00d81cf0efa0b4c097847d0dd60064000802700da0b4c2c2853d2cfe0022013c0cd018a00ba00cc025004e17f400c4027804a013c01780c501020964133926d222e12fcbdf8b3d0065006e298801a804b000c064401b847a0b4c001835305620c8400781ff0f060c7c13f8271047e4b2c01294250002006a012c00303fe09fc119823f047a0a240078027125e00ac01280c901f200d41bf40258b0a14f411b401b863e0b4c00c85fd11ea013c01398d102dd00663408acd0e9a12fc55497bf006605d4012400f801e253c00c801b00fa000c1fd8fe904c2032416b828904c608fc02980292c7a0cec07c83c7010d00a610b82ec803708fc007801b07f200644a7804d1f06003c00d83f9009a00a4bcf806322f23a148ba941328e60a7c26488b308c611bc1f2915722ce45bc033917c80c7003c1fc894f2f7a253c00783f920ee55dc1338e31282651cc14f81a309b60f92026c00f00360fe4bcf801912760e0c00c800f00361f6c3bd83f92f3e24ec1104029929e08f400c800f00360fe449d84bf20be5aa423683812f3e48d200dc94f003201bc17d823f0516008c0148121009a14044588a631b42175c00d946f1892237431c88b31ea901364a7801900de08fc28088b125d2298ca0984630c710066007807307be006402680cf03fe08f4131802f042e08fc6e388e28033003c03983dd07b6253c04a8063011201d4209806f05f621c41d2800304e208fc7da8a6306a60e8c16083110462105ca9b85d71eaa3c2409296210031018e0398095074a000c00783dd07b6253c1e7807d091e3fa424080b30876146c13182712a7606b402f84131f6a018c05796b708b2027c083811280c7105c5508063159a136ca6f40958006003c03983df07b6025403e848f072e3fa4130828904c609c41f585e908224a2431d95b108b102564a7806f05f6022496b863b04e256c2044c073275e07fa039c263129e003c039808703ae09c4037801505b1021e00183fb1fd209840d7407380e6000c03dc4e3017101ce03d8073129e07fc11e823f162649746e383c7091612c404280a707a1021613882b300dd01ee00784f907f2253c0378271017901ce007894f00e613e41fc8077859a21c2039c0f51625003e4a7807301aa003c11f8077047a0b34036819880e70a2411f823d04ca01dc11f823d001e253c03d80a7055a02140e7877d04e201b4039808104b2099c936923d28765aa2039c4ff09ce01cc20e407b80ee08fc11e800f00da253c04082cd051501de11f823d00da253c71f88712902029c069804d02fe05cc040400f847a003c05380d3009a035415693ff129e0b5c0e6828904e2099423e86eb30420b4ca1091ff23c62302007c06d129e054c0378a630cb208fc280803f001e253c0368871058208fc0ff806f05f6371c13a827102a6298c32c852900ee01ec001808702a2072c03993d2810f0a6c036835b06a63c2477f83110bce0274b1093270ee213ec3c2879d29aa093a03dc94f00da01bc131827100ee0bec340985d23ca12cc4c640778e2e515a01fca070a8a2362007c23f00da253c531806f05f614048e3828b007e03fc00792e90d024742037c23d2bc901b60018100807f471c4a78ed302a6312422e83848063017c0da40298046000c0bc803103a602ec01481c7220606aa014c083004602049bf81e901c6000c0bc803103a60d2405d820b005200ac0e0981f03ca06ac38196cf04aa4d0c97081ed0f961f140c4818b25961d843fa8873079e06144ae81450dbe1c7c02e840e806300a400181790056008c15381ab04aa0d143e387cb0f861f14408887d0fea21cc01881c70d1a24644a681e480630d141aa80810056008c9bf81e901c625340f2860d1266246435b81ed0dba1b7c9f092cb085a0f3c20795b9093a1aa423b91d708e500a600181790056136c0e9894d000605e401584db03a613540e3819b0046079404195b925b612b437686eb054e06ac0f084cf068a01ec22282fb042609c417940238046031c00182150692030405483f304aa1f140148873019625641254029b03e07ba011c003042a008c34780288047000c10a8031007e279c011403f85f6000c10a81ff05465904011403183f200c410c85b50152000c10a834501821c341aa953f10da1f0c3e2803f0a2221cc06580558c9a) (q (ReplayFast.packedGroup 6 0x6c0038025004e0914c4a95b90475009ea438272804b088468880372575007e00e801b001e192c0328203000602441a297930f8a21cc00180912b72030c4ac8208803b000c05f401b801e192c032849d00360074007864b00ca127400d82db000602440078083068a5e4c3e387c510fa21cc011968d04b9007616d8083001e000c05f8091068a007a00dc007312a006c00e8a6480471b7402a401f8e120d943e3887d14b6557200ec01d058e0b24184800f0c9601940418709066a12741228003017e024400f8353004609cc3c587870f1a21f43e4979315ca2f8c60f86332c6e17544114023842e2844007864b00ca007419a849d048a02d441f802315ca080c5f18c1f18b2064c0ad92eb0f721ef43a880e90305008e41f800f003a0cd41418281048a192c25a800f01061c241b287c30f6a085c0018091017e002c0038135004618344b08050804732d49758c30803f000c04880bf001e020c3848335093a0d2c1f9801f06ca1f1c3e2887d0f1209cc0968446803f02fc041800f04060c6c0ef842118a64b34010401d8016007445c801b11ca09d40a0800b000e226a00ec01b0012007423280030002002c05f8129206e51aa00ec0a50502006c0048465001e192c12f8515003a000c4fa82b923fe085c18f401d80360c24004401b8482006c00e84250045007600e83670036090416783290046011c6be801f0a49008e007864b001602b4afe401f8502007400d8241059e0c9c16b85f706ce0a64141801f275e55243508b9109d60c8a00fd40500160ffa00ec01b05320904007864b000e49c412f85050a2a007416783672c220ae200ec00b000e10943fd8451080e600c13b401b80360d2c93881110016001c116840504ed006e14c82410502003c325800b000e006c376801d2ace097c18e836705e613ac7e08983040a121c1da86a100c21caa00dc01b003b094c001835280370fcc14c825f069a2dd431589c304821274007864b0016001c25a84692c4e199430294112b621024a658c508033002c79b916e802b002c08b40138016086c759400f800602fc00381ff04ea00640078015275e004c116806b206e2e2c3ee4015801e00640ff82750006024405f808300260d14101842118a5004e0058007023a406c02c8529127e447a007c019001e0cd400d801d0026002c003811105b2579400a829505862662009c01d001e0cd400d801900f2000c05f800b002618f408882d904ee00540348408803b0cd400d8717003a0062009c717000e004c5ba401d83fe001cc4a93af045a377c128401b803207fc00180bf0106002c00380ed18ba064c15584210f8a32bc3c49895048a09cc05a8ca3275e0eac20440198012003e00180bf0016001c00782411d66389c29481ff04ea61f2007c30f01da000c04880bf010631740c98345055610843e28caf0f12095c122810704e5002e0ff800b001e192c03e800700ca007c121400f80060e5c247800703fe003c0ce801909d214dc16f88bb0a32125200cc94d0006002c247819d0e2e01f400380190cca0e1c1214019800e34e4147400f83fe003c00181010016001c00c834b0946006a00cc0030202085c005807d000e0654c0d801d0a0a14dc12182d7084a065c00c401d8006001c28c85c2801f07fc001865d0016001c007801bb12a0802007c0030192003c005807d000e0a0c332824305a20124228812b067e0802007c00b000601f40038243001e0324018801908d2361200cc00b0006001cc4a81ae801f001c07781fd0985002e059805f00fa00261218007801e000c00581ff0f0601ec0078003001607fc3c1801d000e181400481ae8017007411e800b000e181441781ff0012003c3c180848017001c0048a63047e181411e800f03fe002c14591c7003203fa005c00910e2003c160821d000e00240378a630cb208fc01f8500800f001c00e8009001651bc624400b800e002411e800b003a054c6d0806f000608fc2808023140e017400d80bf1dee51cc768401b847a002c00e8009000e08fc2808023140e01746d0806f003651cc4584023801208f400e800702a608fc29d8871000601d42a9802300360ef414580812b720e2c177832e804707fc00780198f06614a003c23d00160064001800f03fe1e0c1039853000614dc0798567000e003c1b6801d001251bc79d8f332f8614a42a28f2105860b34783980113ae58fc3b8864b0ede508c2f78f348033000c003801d0012008a005c0090016009400e8018804b0074005801b00060024007823f004a0b34162853709d223c4152850b03fe1e0cade971100ca22ec16c817b1df1009600480030049006e0018009003a006c1038025800e008ea3784a68037002400cc07702a5002e004801d003208fc005401980320074001820700ae001c0018009040e129c01d93751ffa0e0c3ed877b09c1006600e80090032006c012815280330064161801d0006002400781ff04e207643c18083063640dcb8881d505b1006e00c801b0012007425385351ffa008c47987db0ef653b2011c01d0012129c02b846d1765006e00180090036001c00e81528037000c004853b2b2a0b0c07e87170cda21c414482711199006616982cf001208fc00c8053003a006c001800904c60bbcc7680ee803b09fc0ff401baf3e002445880d1189100660a4823f001207fc13f800b8516) (ReplayFast.packedGroup 6 0xdc2eb826d0c91003e11e807d0016000c16382c9001e00040ff82750026005470c8e511d663ad408a8eac802b000c00a80451c362cf475440158006005471480570082008200ac015167a002c0018e4d022a3a9a00ac00b0006381c7018e151c2e179c2a385d70cae0f642ae4013801600dc34887790eee1d2439988630026006400a91b7217a22647f84019a08e46e44638056802b00dc00a8109001642e408a91b2802b002c7c78fe50d263faa009c0370d221de4399877123d20deca828013207600743e88f7a80271dc48f49505006e000c00c8057002a004c82140198ee247a4a82801f0fa2006481c401f9eee006635581a2801f01f416482c70006471c348877710c6003c00380190016000c0228eb31c36394ca248ea88033003c001821b058e0b2403e8003238e1a443bb8863001e001c137800b000638046f28deb289237e2007c2c900fa0b1c00191c70d221de43a4800b000e006400791b7217a3fc444c91c2801f006400382c900fa0b1c00191c70d221dcc42887790e661dc48f4823d001e00768248057118e46ea007c00f0fa2006e00b903a8033001c164807d058e000c8e386910ee247a411e81ff04de09d400c8fd52fd2042400d4019aa0a3b8c7758b3d1d71005e09d9504802b40f4a828eaa801f3dec25e8fe68017003400a800b000256e2005c00d002a000402780cf04fa02840058cb304b5002e00a80d5001a013c06781ff052e0bac13e831f001e000c121822f024e0b5c005853b04d20cc200ac00f0006002403e82bd057e08f48e381ff0d2209d43b891e9000622e44729505113500460389505023900360ff8009000e2b44006400f8576002600480038022090403c800f002e017c11f8003002a0124adc815512de515a008d81f001d000e00a804900f2090411f800f00be005cadc81ff003200441d5809302aa5d3c4b782b3000620bc1d182cd110a2a4200cc05f2b72049a008c00f048201e400b805f03fe022c00f946f01665e7c13a95b9047e00540248019188e5314008865f30fa0f5476d400f8482003a00ac241003a003c11f804b0a760efc03c801703fe4ebcc0f8015056500760078025047e020402f80b300f2005c0ff827528de5e7c00e80230cbe05dcc3e8f6e804b003ca37805f016601e400b804b0116023c001823f03fe007c0089651004a009c159964129ed009e00180b326fe0e9441b97f5030233640464025804645b200fc3c5016631344228881003e36f2011d71722de408c010c5d730d5007e18b8782803b45b40bb8fc2801f003c03c946f015a00f2007c64b001d0046008802a802b000c073401387b2156a003c00703fd00464d180108017002c16b4007800e0032005d7ed059d001e010801f002a002c00e8007023a01fc7974007803a0ef4010801f0016017cb108007048607fc13a82c90026389c74880450f4a47a43b8944e8027004c003805f0486007416483bd0042007c00581ff04ea5dfc005837b2c42001c110872f0ee247a408395051dd1004e005800700be090c164837b0042007c0098f6531b2411200ec021003e002c02f9621000e090c00a81ff04ea007401280230419009602f81ff04ea005400f801d000e090c0058e85059201148b182c71c35008e00581ff04ea0094a82802323d23cf439082c91ed10096005800720520b1c7bd916305924122011c1ff04ea041cab8401d823a00740384021803e001c02f801503fe09d400580012f3e008408e8071223e406c84995048043001c005801f00020084a3790288043017c000800704860b1c49d800b003e5e7c01091791fe2458c16491c28043002c010946f1d0900860ff82750041007e011946f000e017c121826f004a007c76d8de71dce0ef416480371dba3bac91988590ef6513a00fc1ff28de09bc297802500be09d400580271be2007c6234027804a14bc137805f03fe09d41de802700263d0c01b962a804f175caff95592c5a37ca012c2670a5e008ca37800700be090c0ff827500160004163893b004a009c83c801f1c61009e0ff82bb00020b1c49d80d704ea0884164877123d21e74013831120f654147068e452b9e3a1a013c00124e20ffa012c2c7000214bc0038f6f0576401411082c90eee40ac43185e7111a4092011d46f002a001c13780231db20004808402380be0054038811d0a5207fc13a801e802b002c02f80150002008ca3781b88047002c00a80012f3e07fc13a800704da51bc8149179006e0086b149504802b07fc13a833504d6002c003889b00be239445b950523d2213c3c087330fca3684aff8b932c425764a338015077a3d1200fc5d72bfd007600580071039006e0059506801b000c006801b2b7240da006c00d003e064c00e801b001e0b6c3c1800300420f6cadc831b03bd0036006800301210036041800f0c96019400f88870f8a21cc0c9801d003609d40058007001a009c01180332076532c120802531323aa2013c083001a175400785570ab2007c00e864b00ca221c3e287890f9a10841aa801b0e12194431b86890d1a1a2c014876f0ee2001c27684ef0dde07dc1478245004d00a64d089a726fe26c2006c01d0106003c3258065003e221c3e4886904ea002c00384970cc616cc303860b004a1dc48f485b1001a08ac8224025801e182c00f80830c96019444387c50f121f2c3a08761003a))) (q (ReplayFast.packedGroup 3 0x16c0ba81b308c61d12002c007029e01f411e800f000e0004a3087790e66004400987490ee247a400a801702ea00144679040802f005c7bd401580fa08f4003800128c200443b891e90035004e016901b118e450a008c007029e09b4003800f28c21dc48f48037000208f4001802d03fe09d40089015202e118c2ad4007801e01f400188e5001e01f445c94610ee62144007823d00fa004c003801505960064135801e802b001c00994610ef21ccc007823d00fa0084a3087790e660052010cf5b1dd2231c768401fa036454425e9142803b118cad240199eb63da425e8ee8802b09ac80d805b0951004e007823d04de) (q (ReplayFast.packedGroup 1 0xc038800104da3aca000c0010016000c294826d1ca63aa4757867b003a386a002c007029e003c0038005023a000411e807d04da41148db91bd1fe2) (ReplayFast.packedGroup 0 0x24006807d000608f40078007000a00040b28e3e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40541 : (runProg 6 (evenMask 217) (s40541,get4 s40541 0) p40541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h40 h76 h82 h84 h86 h88 h90 h96 h104 h106 h110 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s40541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,Z7305,(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z4692,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5618 u38 38) u106 106),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u113 Z2958 113),Z6730,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3863,(R Z7458 u116 116),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 Z1158 88),(R Z4871 u38 38),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2214,(R (R Z5736 u96 96) u106 106),Z2214,Z2214⟩,⟨(R Z3121 u116 116),(R Z6844 u110 110),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z354,(R Z4151 u36 36),Z7676,Z354⟩,⟨Z1404,(R (R Z5019 u36 36) u76 76),Z1404,Z1404⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5822 u106 106),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3264,Z6945,Z3264,Z3264⟩⟩,⟨⟨Z589,(R (R Z4520 u38 38) u96 96),Z7785,Z589⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5159 u38 38),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2744 113),Z6287,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3505,Z7071,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,Z7356,(R u65 Z26 65)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R Z4743 u76 76),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨(R u40 Z2040 40),(R (R Z5654 u38 38) u96 96),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3002,Z6769,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z221 65),Z3885,Z7573,(R u65 Z221 65)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z4908 u76 76),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2246,(R (R Z5758 u36 36) u38 38),Z2246,Z2246⟩,⟨(R u127 Z3164 127),(R Z6871 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4324,Z7696,(R u1 Z415 1)⟩,⟨Z1480,(R (R Z5040 u76 76) u106 106),Z1480,Z1480⟩,⟨Z2541,(R Z5850 u106 106),Z2541,Z2541⟩,⟨Z3320,Z6982,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4555 u36 36) u38 38),(R Z7833 u110 110),(R u79 Z658 79)⟩,⟨(R Z1788 u36 36),Z5184,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2796,Z6495,Z2796,Z2796⟩,⟨Z3559,(R Z7114 u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3756,(R Z7393 u110 110),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4803 u36 36),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2130 u106 106),Z5686,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3057 127),Z6792,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z275,Z4018,Z7632,Z275⟩,⟨(R u90 Z1320 90),(R Z4965 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2318,(R Z5777 u36 36),Z2318,Z2318⟩,⟨Z3214,Z6890,Z3214,Z3214⟩⟩,⟨⟨Z470,Z4422,(R Z7724 u116 116),Z470⟩,⟨Z1510,Z5101,Z1510,Z1510⟩,⟨(R u49 Z2595 49),Z5959,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3397,(R Z7005 u110 110),Z3397,Z3397⟩⟩,⟨⟨Z697,(R Z4590 u38 38),(R Z7851 u110 110),Z697⟩,⟨Z1853,(R Z5471 u36 36),Z1853,Z1853⟩,⟨(R u127 Z2840 127),Z6611,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3613,(R Z7133 u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,(R Z7431 u116 116),(R u1 Z103 1)⟩,⟨Z1075,(R (R Z4852 u96 96) u106 106),Z1075,Z1075⟩,⟨Z2148,(R (R Z5717 u38 38) u96 96),Z2148,Z2148⟩,⟨Z3092,Z6824,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4086 u38 38) u76 76),Z7651,(R u15 Z308 15)⟩,⟨Z1355,(R Z5000 u76 76),Z1355,Z1355⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R Z5800 u38 38) u106 106),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3239 63),Z6926,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4478 u38 38),Z7754,(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5139 u38 38) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6071,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3456,(R Z7032 u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z728 15),Z4630,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1905,Z5596,Z1905,Z1905⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6707 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3645,Z7162,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3703,Z7332,(R u1 Z8 1)⟩,⟨(R u15 Z759 15),Z4708,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5625 u106 106),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2971,Z6736,Z2971,Z2971⟩⟩,⟨⟨Z174,Z3873,(R Z7465 u116 116),Z174⟩,⟨Z1167,(R Z4884 u106 106),Z1167,Z1167⟩,⟨Z2223,(R Z5741 u96 96),Z2223,Z2223⟩,⟨(R u63 Z3125 63),Z6848,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4156 u38 38),Z7680,(R Z374 u24 24)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5023 u38 38) u76 76),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2528 113),Z5827,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z6969,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4528 u96 96) u106 106),(R Z7792 u110 110),(R u15 Z619 15)⟩,⟨Z1750,(R Z5165 u106 106),Z1750,Z1750⟩,⟨Z2755,Z6306,Z2755,Z2755⟩,⟨Z3528,(R Z7079 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3730,Z7360,(R u65 Z30 65)⟩,⟨(R (R Z939 u17 17) u20 20),(R Z4748 u76 76),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),(R Z5660 u96 96),(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨(R Z3012 u106 106),Z6778,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z232 65),Z3971,Z7586,(R u65 Z232 65)⟩,⟨(R u90 Z1262 90),(R (R Z4912 u38 38) u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z5762 u36 36),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨Z3182,Z6876,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z437 65),(R Z4334 u38 38),(R Z7701 u110 110),(R u65 Z437 65)⟩,⟨Z1491,(R Z5045 u76 76),Z1491,Z1491⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5855,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3326,Z6987,Z3326,Z3326⟩⟩,⟨⟨Z676,(R Z4560 u36 36),(R Z7838 u110 110),Z676⟩,⟨Z1798,(R Z5436 u106 106),Z1798,Z1798⟩,⟨(R Z2803 u86 86),Z6547,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3575,Z7118,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,Z7397,(R u65 Z63 65)⟩,⟨(R u22 Z1026 22),(R Z4828 u36 36),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2135,Z5693,Z2135,Z2135⟩,⟨Z3068,Z6810,Z3068,Z3068⟩⟩,⟨⟨Z286,Z4030,Z7638,Z286⟩,⟨(R u90 Z1327 90),(R (R Z4982 u38 38) u76 76),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2341,(R Z5782 u36 36),Z2341,Z2341⟩,⟨(R Z3224 u110 110),Z6895,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4436 u38 38),(R Z7728 u110 110),(R Z482 u26 26)⟩,⟨(R u22 Z1520 22),(R Z5120 u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2610 49),Z6007,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,(R Z7012 u110 110),Z3418,Z3418⟩⟩,⟨⟨Z708,(R (R Z4596 u38 38) u106 106),Z708,Z708⟩,⟨(R Z1868 u116 116),(R Z5479 u38 38),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u127 Z2849 127),Z6627,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3617,Z7139,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,Z7435,(R u65 Z117 65)⟩,⟨(R u22 Z1086 22),(R Z4857 u96 96),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2152,(R (R Z5722 u38 38) u96 96),Z2152,Z2152⟩,⟨Z3096,Z6828,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z320 15),(R Z4102 u76 76),(R Z7657 u116 116),(R u15 Z320 15)⟩,⟨Z1369,(R (R Z5004 u76 76) u96 96),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5805 u38 38),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),Z6930,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4486 u106 106),Z7758,(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),(R Z5146 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2706 49),(R Z6091 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,Z7036,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z733 15),Z4648,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1913,(R (R Z5601 u96 96) u106 106),Z1913,Z1913⟩,⟨(R u49 Z2927 49),Z6716,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3661,Z7166,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3710,Z7343,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z764 15),Z4730,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2015,(R Z5636 u106 106),Z2015,Z2015⟩,⟨(R Z2987 u26 26),Z6740,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u84 Z186 84),Z3877,Z7481,(R u84 Z186 84)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4889,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2230,(R Z5746 u96 96),Z2230,Z2230⟩,⟨(R u63 Z3139 63),Z6854,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z390,Z4168,(R Z7684 u110 110),Z390⟩,⟨Z1447,(R (R Z5028 u38 38) u76 76),Z1447,Z1447⟩,⟨(R u113 Z2532 113),Z5835,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),Z6973,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4536 u96 96),Z7796,(R u15 Z634 15)⟩,⟨(R Z1759 u106 106),Z5170,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u22 Z2771 22),(R Z6339 u116 116),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3536,Z7105,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z7369,Z35⟩,⟨(R u84 Z949 84),(R Z4757 u96 96),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2090,(R (R Z5665 u36 36) u106 106),Z2090,Z2090⟩,⟨(R u63 Z3024 63),Z6783,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3998,Z7596,(R u65 Z239 65)⟩,⟨(R u90 Z1268 90),(R Z4919 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2276,(R Z5767 u36 36),Z2276,Z2276⟩,⟨Z3199,(R Z6880 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z447 65),(R Z4343 u106 106),Z7707,(R u65 Z447 65)⟩,⟨Z1497,(R Z5050 u76 76),Z1497,Z1497⟩,⟨(R u49 Z2549 49),Z5862,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,Z6991,Z3353,Z3353⟩⟩,⟨⟨Z689,(R Z4571 u36 36),Z7842,Z689⟩,⟨Z1809,(R (R Z5455 u38 38) u96 96),Z1809,Z1809⟩,⟨(R u63 Z2808 63),Z6563,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3582,Z7123,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,Z7421,(R u65 Z70 65)⟩,⟨Z1063,Z4836,Z1063,Z1063⟩,⟨Z2140,(R (R (R Z5708 u36 36) u38 38) u96 96),Z2140,Z2140⟩,⟨Z3079,(R Z6815 u116 116),Z3079,Z3079⟩⟩,⟨⟨Z295,Z4048,Z7642,Z295⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z4986 u76 76),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z5789 u38 38) u106 106),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z3228 u110 110),Z6899,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u90 Z491 90),Z4458,Z7732,(R u90 Z491 90)⟩,⟨(R u90 Z1545 90),(R Z5128 u36 36),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2635 113),Z6023,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,(R Z7023 u110 110),Z3434,Z3434⟩⟩,⟨⟨Z718,(R Z4611 u38 38),Z718,Z718⟩,⟨(R Z1892 u38 38),(R Z5489 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2859,(R Z6675 u110 110),Z2859,Z2859⟩,⟨Z3632,Z7146,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3845,(R Z7441 u116 116),(R u65 Z128 65)⟩,⟨(R u22 Z1096 22),(R (R Z4861 u36 36) u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2156,(R Z5726 u96 96),Z2156,Z2156⟩,⟨Z3107,Z6833,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z335 79),(R Z4118 u76 76),Z7662,(R u79 Z335 79)⟩,⟨Z1388,(R (R Z5009 u76 76) u96 96),Z1388,Z1388⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R Z5810 u38 38),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨(R u127 Z3252 127),Z6935,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z573,Z4502,Z7762,Z573⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5150 u36 36) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z6135,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,Z7059,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z741 15),(R Z4662 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1920,(R Z5607 u96 96),Z1920,Z1920⟩,⟨(R u113 Z2940 113),Z6721,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3668,(R Z7170 u116 116),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R Z7350 u116 116),(R u65 Z22 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4739 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5646,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2991 u26 26),(R Z6745 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z201 1),Z3881,(R Z7485 u110 110),(R u1 Z201 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4895,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2240 u111 111),(R (R Z5753 u36 36) u38 38),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3153 127),(R Z6860 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4182,Z7691,(R Z401 u104 104)⟩,⟨Z1470,(R Z5033 u76 76),Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R Z5840 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z6978 u110 110),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4548 u96 96),(R Z7814 u110 110),(R u79 Z647 79)⟩,⟨(R Z1763 u106 106),(R Z5176 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2787,Z6474,Z2787,Z2787⟩,⟨Z3542,Z7109,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,(R Z7388 u110 110),(R u1 Z39 1)⟩,⟨(R u84 Z953 84),Z4762,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2109,(R Z5671 u36 36),Z2109,Z2109⟩,⟨(R u127 Z3049 127),Z6788,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u22 Z259 22),(R Z4010 u36 36),(R Z7624 u116 116),(R u22 Z259 22)⟩,⟨Z1287,(R (R Z4956 u36 36) u76 76),Z1287,Z1287⟩,⟨Z2300,(R (R Z5772 u36 36) u106 106),Z2300,Z2300⟩,⟨Z3203,Z6885,Z3203,Z3203⟩⟩,⟨⟨Z455,Z4358,Z7711,Z455⟩,⟨Z1503,(R Z5092 u36 36),Z1503,Z1503⟩,⟨(R u113 Z2573 113),Z5915,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3378,(R Z6997 u110 110),Z3378,Z3378⟩⟩,⟨⟨Z693,(R Z4580 u36 36),(R Z7847 u116 116),Z693⟩,⟨Z1815,(R Z5465 u36 36),Z1815,Z1815⟩,⟨(R u63 Z2820 63),(R Z6587 u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3593,Z7127,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,Z7425,(R u1 Z90 1)⟩,⟨(R Z1070 u86 86),(R Z4842 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2144,(R (R Z5712 u36 36) u96 96),Z2144,Z2144⟩,⟨Z3086,Z6819,Z3086,Z3086⟩⟩,⟨⟨(R Z299 u86 86),(R Z4074 u76 76),Z7647,(R Z299 u86 86)⟩,⟨Z1341,(R (R Z4991 u76 76) u96 96),Z1341,Z1341⟩,⟨Z2358,(R Z5795 u38 38),Z2358,Z2358⟩,⟨(R u63 Z3234 63),Z6921,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4470 u96 96),Z7740,(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5135,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2658,Z6043,Z2658,Z2658⟩,⟨Z3451,(R Z7028 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R Z722 u110 110),(R Z4620 u38 38),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1897,Z5494,Z1897,Z1897⟩,⟨(R u40 Z2876 40),(R (R Z6691 u110 110) u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3639,Z7158,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R Z7450 u116 116),Z141⟩,⟨(R Z1151 u24 24),(R Z4867 u36 36),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2189,(R Z5731 u96 96),Z2189,Z2189⟩,⟨Z3116,Z6837,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z344 79),Z4142,Z7666,(R u79 Z344 79)⟩,⟨Z1393,(R (R (R Z5014 u36 36) u76 76) u106 106),Z1393,Z1393⟩,⟨(R u49 Z2511 49),(R Z5817 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),Z6941,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z582,(R (R Z4514 u36 36) u96 96),(R Z7766 u116 116),Z582⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5155 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R Z6159 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3495,(R Z7065 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z745 79),(R Z4672 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1957,(R Z5611 u36 36),Z1957,Z1957⟩,⟨(R u113 Z2952 113),Z6726,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3690,Z7295,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3697,Z7306,(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z4698,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1973 u104 104),(R Z5619 u38 38),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2961,Z6732,Z2961,Z2961⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3864,Z7459,(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 Z1159 88),(R Z4874 u38 38),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2217,(R (R Z5737 u96 96) u106 106),Z2217,Z2217⟩,⟨(R Z3122 u116 116),(R Z6845 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4152 u36 36),Z7677,(R u40 Z357 40)⟩,⟨Z1413,(R (R Z5020 u36 36) u76 76),Z1413,Z1413⟩,⟨(R u113 Z2525 113),Z5823,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z6959,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z590,(R Z4522 u96 96),Z7786,Z590⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5162 u38 38),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),Z6291,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3506,Z7072,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,Z7357,(R u65 Z27 65)⟩,⟨Z917,(R (R Z4744 u76 76) u106 106),Z917,Z917⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z5655 u96 96),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R u90 Z3004 90),Z6773,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z225 65),Z3886,Z7576,(R u65 Z225 65)⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z4909 u76 76),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2252,(R (R Z5759 u36 36) u38 38),Z2252,Z2252⟩,⟨(R u127 Z3165 127),Z6872,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4326 u96 96),Z7697,(R u1 Z423 1)⟩,⟨Z1481,(R (R Z5041 u76 76) u106 106),Z1481,Z1481⟩,⟨(R u49 Z2542 49),(R Z5851 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,Z6983,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4556 u36 36) u38 38),Z7835,(R u79 Z659 79)⟩,⟨(R Z1789 u36 36),Z5191,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2800,Z6515,Z2800,Z2800⟩,⟨Z3560,(R Z7115 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R Z7394 u110 110),(R u1 Z44 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R Z4804 u38 38),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨(R Z2131 u106 106),(R Z5687 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3061 127),Z6806,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z277,(R Z4022 u106 106),Z7633,Z277⟩,⟨(R u90 Z1321 90),(R Z4979 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2319,(R Z5778 u36 36),Z2319,Z2319⟩,⟨Z3216,Z6891,Z3216,Z3216⟩⟩,⟨⟨Z472,(R Z4426 u96 96),Z7725,Z472⟩,⟨(R u22 Z1514 22),(R Z5116 u96 96),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2596 49),Z5991,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3412,(R Z7006 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z702,(R Z4592 u38 38),(R Z7852 u116 116),Z702⟩,⟨Z1859,(R Z5472 u36 36),Z1859,Z1859⟩,⟨(R u127 Z2841 127),(R Z6615 u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3614,(R Z7134 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,Z7432,(R u1 Z104 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z4853 u96 96),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z2149,(R (R (R Z5718 u38 38) u96 96) u106 106),Z2149,Z2149⟩,⟨Z3093,(R Z6825 u110 110),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4088 u38 38) u76 76),Z7654,(R u15 Z309 15)⟩,⟨Z1364,(R Z5001 u76 76),Z1364,Z1364⟩,⟨(R (R Z2374 u38 38) u48 48),(R (R Z5801 u38 38) u106 106),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3241 63),Z6927,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4480 u38 38),(R Z7755 u110 110),(R u79 Z551 79)⟩,⟨(R Z1627 u24 24),(R Z5140 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6079,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3458,(R Z7033 u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z730 15),Z4632,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1906,(R (R Z5598 u36 36) u96 96),Z1906,Z1906⟩,⟨Z2912,Z6711,Z2912,Z2912⟩,⟨Z3647,(R Z7163 u110 110),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3704,Z7333,(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4722,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,Z5630,Z1977,Z1977⟩,⟨Z2976,Z6737,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z177 84),Z3874,(R Z7476 u116 116),(R u84 Z177 84)⟩,⟨Z1168,(R Z4886 u106 106),Z1168,Z1168⟩,⟨Z2224,(R Z5742 u96 96),Z2224,Z2224⟩,⟨(R u63 Z3126 63),Z6850,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z380,Z4158,Z7681,Z380⟩,⟨(R u90 Z1424 90),(R (R Z5024 u38 38) u76 76),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2529 113),Z5829,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),Z6970,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4530 u96 96),(R Z7793 u110 110),(R u15 Z620 15)⟩,⟨Z1751,Z5166,Z1751,Z1751⟩,⟨(R u22 Z2762 22),Z6311,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3530,Z7080,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,Z7361,(R u65 Z31 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4749 u76 76),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R Z5661 u96 96),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨Z3018,Z6780,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z233 65),(R Z3974 u76 76),Z7587,(R u65 Z233 65)⟩,⟨(R u90 Z1264 90),(R Z4913 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2268 u36 36) u48 48),(R Z5763 u36 36),(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨Z3194,Z6877,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z440 65),(R Z4336 u38 38),(R Z7702 u116 116),(R u65 Z440 65)⟩,⟨Z1494,(R Z5046 u76 76),Z1494,Z1494⟩,⟨(R u49 Z2546 49),Z5856,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,(R Z6988 u110 110),Z3328,Z3328⟩⟩,⟨⟨Z678,(R (R Z4564 u36 36) u106 106),(R Z7839 u110 110),Z678⟩,⟨Z1799,Z5441,Z1799,Z1799⟩,⟨(R Z2804 u86 86),Z6551,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3577,Z7119,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,Z7411,(R u65 Z65 65)⟩,⟨(R u22 Z1027 22),(R Z4829 u38 38),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2137,Z5700,Z2137,Z2137⟩,⟨Z3071,Z6812,Z3071,Z3071⟩⟩,⟨⟨Z288,Z4038,(R Z7639 u110 110),Z288⟩,⟨(R u90 Z1330 90),(R Z4983 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5786 u36 36),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3225,Z6896,Z3225,Z3225⟩⟩,⟨⟨(R Z483 u26 26),Z4438,(R Z7729 u110 110),(R Z483 u26 26)⟩,⟨(R u90 Z1532 90),Z5122,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2632 113),Z6011,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,(R Z7013 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z709,(R Z4600 u38 38),Z709,Z709⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5481 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u127 Z2850 127),(R Z6659 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3618,(R Z7141 u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,Z7436,(R u65 Z118 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z4858 u96 96),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2153,(R (R Z5723 u38 38) u96 96),Z2153,Z2153⟩,⟨Z3097,Z6829,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z328 79),(R Z4110 u76 76),Z7658,(R u79 Z328 79)⟩,⟨Z1381,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1381,Z1381⟩,⟨(R u112 Z2499 112),(R Z5806 u38 38),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u127 Z3248 127),Z6931,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4488 u106 106),(R Z7759 u110 110),(R Z562 u76 76)⟩,⟨(R Z1631 u24 24),(R Z5147 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2707 49),Z6095,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,Z7056,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z734 15),(R Z4652 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1917,(R Z5603 u96 96),Z1917,Z1917⟩,⟨(R u49 Z2929 49),Z6718,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3663,(R (R Z7167 u110 110) u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,Z7344,(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R Z4733 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2016,(R Z5637 u106 106),Z2016,Z2016⟩,⟨(R Z2988 u26 26),Z6742,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z189 u76 76),Z3878,Z7482,(R Z189 u76 76)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4891,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2236 u111 111),(R Z5750 u96 96),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 Z3140 63),Z6855,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4170,(R Z7685 u116 116),(R u88 Z391 88)⟩,⟨Z1464,(R (R Z5029 u76 76) u106 106),Z1464,Z1464⟩,⟨(R u113 Z2533 113),Z5836,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6974,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z643,(R Z4542 u96 96),(R Z7804 u110 110),Z643⟩,⟨(R Z1760 u106 106),Z5171,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2774 u38 38),Z6343,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3538,Z7106,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R Z7373 u110 110),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R Z4758 u36 36),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2104,(R Z5667 u36 36),Z2104,Z2104⟩,⟨(R u63 Z3025 63),Z6784,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z244,Z4002,Z7604,Z244⟩,⟨Z1273,(R Z4920 u76 76),Z1273,Z1273⟩,⟨(R u112 Z2285 112),(R (R Z5768 u36 36) u106 106),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3200,(R Z6881 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z449 65),(R Z4344 u106 106),(R Z7708 u110 110),(R u65 Z449 65)⟩,⟨Z1499,(R Z5054 u76 76),Z1499,Z1499⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5866,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3357,Z6992,Z3357,Z3357⟩⟩,⟨⟨Z690,(R Z4572 u36 36),(R (R Z7843 u110 110) u116 116),Z690⟩,⟨Z1812,(R (R Z5457 u96 96) u106 106),Z1812,Z1812⟩,⟨(R u63 Z2811 63),Z6567,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3585,(R Z7124 u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3795,Z7422,(R Z87 u82 82)⟩,⟨Z1064,Z4837,Z1064,Z1064⟩,⟨Z2141,(R (R Z5709 u36 36) u96 96),Z2141,Z2141⟩,⟨Z3080,Z6816,Z3080,Z3080⟩⟩,⟨⟨(R Z296 u86 86),(R Z4052 u76 76),Z7643,(R Z296 u86 86)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z4988 u76 76),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2347 u111 111),(R Z5791 u38 38),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3229 u110 110),Z6900,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u90 Z502 90),Z4464,Z7733,(R u90 Z502 90)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5129 u38 38),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2636 113),Z6027,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,(R Z7024 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z719 u110 110),(R Z4615 u38 38),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1893 u38 38),(R Z5491 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2860,(R Z6679 u116 116),Z2860,Z2860⟩,⟨Z3633,(R Z7149 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,Z7442,(R u65 Z129 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4863 u36 36),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2157,(R Z5727 u96 96),Z2157,Z2157⟩,⟨Z3109,Z6834,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z340 79),(R Z4120 u76 76),(R Z7663 u110 110),(R u79 Z340 79)⟩,⟨Z1389,(R (R Z5011 u76 76) u96 96),Z1389,Z1389⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R Z5814 u38 38),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 Z3253 127),Z6936,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z579,Z4506,(R (R Z7763 u110 110) u116 116),Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5151 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z6139,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3489,Z7062,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z742 79),(R Z4663 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1922,(R (R Z5608 u36 36) u38 38),Z1922,Z1922⟩,⟨(R u113 Z2943 113),Z6722,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3670,(R Z7171 u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,Z7351,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4740 u76 76) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5650,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2992,Z6746,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z207 1),Z3882,(R Z7486 u116 116),(R u1 Z207 1)⟩,⟨Z1235,Z4896,Z1235,Z1235⟩,⟨(R Z2241 u111 111),(R (R (R Z5754 u36 36) u38 38) u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3154 127),Z6861,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,Z4186,(R Z7693 u110 110),Z406⟩,⟨Z1471,(R Z5034 u76 76),Z1471,Z1471⟩,⟨(R u113 Z2537 113),(R Z5842 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R Z6979 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z648 79),(R Z4550 u96 96),(R Z7815 u116 116),(R u79 Z648 79)⟩,⟨Z1765,(R Z5177 u106 106),Z1765,Z1765⟩,⟨Z2790,Z6475,Z2790,Z2790⟩,⟨Z3543,Z7110,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,Z7390,(R u1 Z40 1)⟩,⟨Z969,Z4763,Z969,Z969⟩,⟨Z2121,(R (R Z5673 u38 38) u106 106),Z2121,Z2121⟩,⟨(R u127 Z3050 127),(R Z6789 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4012 u36 36),Z7626,(R u22 Z261 22)⟩,⟨(R u90 Z1315 90),(R (R Z4957 u38 38) u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2312,(R (R Z5773 u36 36) u106 106),Z2312,Z2312⟩,⟨Z3208,Z6886,Z3208,Z3208⟩⟩,⟨⟨Z459,Z4362,(R Z7720 u116 116),Z459⟩,⟨Z1504,(R Z5093 u38 38),Z1504,Z1504⟩,⟨(R u113 Z2575 113),Z5947,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,(R Z6998 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z694,(R Z4586 u36 36),Z7848,Z694⟩,⟨Z1817,(R (R Z5466 u36 36) u106 106),Z1817,Z1817⟩,⟨(R u63 Z2826 63),Z6595,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3594,Z7128,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,Z7428,(R u1 Z91 1)⟩,⟨(R Z1071 u86 86),Z4848,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2145,(R (R Z5714 u36 36) u96 96),Z2145,Z2145⟩,⟨Z3087,Z6820,Z3087,Z3087⟩⟩,⟨⟨Z300,(R (R Z4078 u76 76) u96 96),(R Z7648 u110 110),Z300⟩,⟨Z1343,(R (R Z4992 u36 36) u76 76),Z1343,Z1343⟩,⟨Z2367,(R (R Z5796 u38 38) u106 106),Z2367,Z2367⟩,⟨(R u63 Z3235 63),Z6922,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4472 u96 96),Z7742,(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5136,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),Z6058,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3452,Z7029,Z3452,Z3452⟩⟩,⟨⟨(R Z723 u110 110),(R Z4622 u106 106),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1899,Z5502,Z1899,Z1899⟩,⟨(R Z2881 u24 24),(R Z6695 u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3641,(R Z7159 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z146,Z3858,Z7451,Z146⟩,⟨(R Z1153 u24 24),(R Z4868 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,(R (R Z5732 u96 96) u106 106),Z2191,Z2191⟩,⟨(R Z3118 u116 116),Z6838,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4146 u96 96),Z7673,(R u79 Z346 79)⟩,⟨Z1394,(R (R Z5015 u36 36) u76 76),Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R Z5818 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R Z6942 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z585,(R (R Z4515 u36 36) u96 96),(R Z7767 u116 116),Z585⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5156 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z6163,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3496,Z7066,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z747 79),Z4676,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1960,(R Z5614 u36 36),Z1960,Z1960⟩,⟨(R u113 Z2953 113),(R Z6727 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3691,Z7296,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3699,Z7322,(R u1 Z5 1)⟩,⟨(R (R u79 Z757 79) u111 111),Z4702,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5623 u38 38),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2965,Z6733,Z2965,Z2965⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3866,Z7460,(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 Z1161 88),Z4877,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2218,(R Z5738 u96 96),Z2218,Z2218⟩,⟨(R Z3123 u116 116),Z6846,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4154 u38 38),(R Z7678 u110 110),(R u40 Z360 40)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5021 u38 38) u76 76),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2526 113),Z5825,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z6960,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z591,(R Z4524 u96 96),Z7790,Z591⟩,⟨(R Z1736 u36 36),(R Z5163 u38 38),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2750,Z6299,Z2750,Z2750⟩,⟨Z3517,Z7077,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R Z7358 u110 110),(R u65 Z28 65)⟩,⟨Z934,(R Z4745 u76 76),Z934,Z934⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R Z5656 u96 96) u106 106),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨(R u90 Z3006 90),(R Z6775 u110 110),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z226 65),Z3895,Z7577,(R u65 Z226 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z4910 u76 76) u96 96),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2258,(R (R Z5760 u36 36) u38 38),Z2258,Z2258⟩,⟨(R u127 Z3166 127),Z6873,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4328 u96 96),Z7699,(R u1 Z426 1)⟩,⟨Z1482,(R Z5042 u76 76),Z1482,Z1482⟩,⟨(R u49 Z2543 49),(R Z5852 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,Z6984,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z660 79),(R Z4558 u36 36),Z7836,(R u79 Z660 79)⟩,⟨Z1796,Z5192,Z1796,Z1796⟩,⟨(R Z2801 u86 86),Z6535,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3561,Z7116,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3765,(R Z7395 u116 116),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1023,(R Z4806 u106 106),Z1023,Z1023⟩,⟨(R Z2133 u106 106),(R Z5690 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3062 127),Z6808,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z282,(R Z4024 u106 106),Z7634,Z282⟩,⟨(R u90 Z1324 90),(R (R Z4980 u76 76) u96 96),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2338,(R Z5780 u36 36),Z2338,Z2338⟩,⟨Z3218,Z6892,Z3218,Z3218⟩⟩,⟨⟨Z477,(R Z4428 u96 96),Z7726,Z477⟩,⟨(R u22 Z1515 22),(R Z5117 u36 36),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2597 49),Z5995,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3413,Z7007,Z3413,Z3413⟩⟩,⟨⟨Z703,(R (R Z4594 u38 38) u106 106),Z703,Z703⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5473 u38 38),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2846 127),(R Z6619 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3615,Z7135,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,Z7433,(R u65 Z115 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z4854 u96 96),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z2150,(R (R Z5719 u38 38) u96 96),Z2150,Z2150⟩,⟨Z3094,(R Z6826 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z314 15),(R Z4090 u76 76),Z7655,(R u15 Z314 15)⟩,⟨Z1366,(R (R (R Z5002 u36 36) u76 76) u96 96),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5802 u38 38),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),(R Z6928 u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4482,(R Z7756 u116 116),(R u79 Z555 79)⟩,⟨(R Z1628 u24 24),(R (R Z5141 u96 96) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6083,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3460,(R Z7034 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z731 15),Z4642,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,(R (R Z5599 u38 38) u96 96),Z1911,Z1911⟩,⟨(R u49 Z2920 49),Z6713,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3649,(R Z7164 u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3706,Z7338,(R u1 Z11 1)⟩,⟨(R u15 Z761 15),Z4726,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1978 40),(R Z5632 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2977,Z6738,Z2977,Z2977⟩⟩,⟨⟨(R u84 Z179 84),Z3875,Z7477,(R u84 Z179 84)⟩,⟨Z1171,(R Z4887 u106 106),Z1171,Z1171⟩,⟨Z2225,(R Z5744 u96 96),Z2225,Z2225⟩,⟨(R u63 Z3127 63),(R Z6852 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4162 u106 106),(R (R Z7682 u110 110) u116 116),(R u88 Z382 88)⟩,⟨(R u84 Z1429 84),(R (R Z5026 u38 38) u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2530 113),Z5830,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),Z6971,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4532 u96 96),(R Z7794 u116 116),(R u15 Z621 15)⟩,⟨Z1754,Z5167,Z1754,Z1754⟩,⟨Z2764,Z6331,Z2764,Z2764⟩,⟨Z3531,Z7081,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R Z7366 u110 110),(R u65 Z32 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4750 u76 76),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2083,(R Z5662 u96 96),Z2083,Z2083⟩,⟨(R u63 Z3019 63),Z6781,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3978,(R Z7594 u116 116),(R u65 Z237 65)⟩,⟨(R u90 Z1265 90),(R (R Z4914 u76 76) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u112 Z2273 112),(R Z5765 u36 36),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3196,(R (R Z6878 u110 110) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z441 65),Z4338,Z7703,(R u65 Z441 65)⟩,⟨Z1495,(R Z5048 u76 76),Z1495,Z1495⟩,⟨(R u49 Z2547 49),Z5860,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R Z6989 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z682,(R Z4568 u36 36),(R Z7840 u116 116),Z682⟩,⟨Z1800,(R Z5447 u106 106),Z1800,Z1800⟩,⟨(R Z2805 u86 86),(R Z6555 u110 110),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3578,Z7120,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,Z7412,(R u65 Z66 65)⟩,⟨(R u22 Z1032 22),(R Z4831 u106 106),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2138,Z5706,Z2138,Z2138⟩,⟨Z3073,Z6813,Z3073,Z3073⟩⟩,⟨⟨Z291,Z4042,(R Z7640 u116 116),Z291⟩,⟨(R u90 Z1333 90),(R (R Z4984 u76 76) u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z5787 u36 36),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R Z3226 u110 110),(R Z6897 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4442 u106 106),(R Z7730 u116 116),(R Z484 u26 26)⟩,⟨(R u90 Z1533 90),Z5125,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2633 113),(R Z6013 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3432,Z7015,Z3432,Z3432⟩⟩,⟨⟨Z711,(R Z4604 u38 38),Z711,Z711⟩,⟨(R (R Z1870 u104 104) u116 116),Z5486,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u127 Z2852 127),Z6667,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3619,Z7143,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,Z7439,(R u65 Z126 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R (R Z4859 u36 36) u38 38),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2154,(R (R Z5724 u38 38) u96 96),Z2154,Z2154⟩,⟨Z3100,Z6830,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z331 79),(R Z4111 u76 76),Z7659,(R u79 Z331 79)⟩,⟨Z1382,(R (R Z5006 u76 76) u96 96),Z1382,Z1382⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R Z5808 u38 38),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 Z3249 127),Z6933,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z567,Z4494,(R Z7760 u116 116),Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5148 u36 36) u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2712 49),Z6099,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3465,Z7057,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z735 15),(R Z4654 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1918,(R Z5605 u96 96),Z1918,Z1918⟩,⟨(R u49 Z2930 49),Z6719,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3665,(R Z7168 u110 110),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7348,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R Z4736 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2019,Z5640,Z2019,Z2019⟩,⟨(R Z2989 u26 26),Z6743,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z194,Z3879,(R (R Z7483 u110 110) u116 116),Z194⟩,⟨(R u88 Z1218 88),Z4892,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2237 u111 111),(R Z5751 u96 96),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3151 127),Z6857,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4172,(R Z7686 u116 116),(R u88 Z393 88)⟩,⟨Z1468,(R Z5030 u76 76),Z1468,Z1468⟩,⟨(R u113 Z2534 113),Z5837,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),Z6976,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4544 u96 96),Z7807,(R u79 Z645 79)⟩,⟨Z1761,(R Z5172 u106 106),Z1761,Z1761⟩,⟨Z2781,Z6443,Z2781,Z2781⟩,⟨Z3539,Z7107,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3742,(R Z7374 u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z951 84),(R Z4759 u38 38),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2107,(R Z5669 u36 36),Z2107,Z2107⟩,⟨(R u63 Z3037 63),Z6785,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z247,(R Z4006 u96 96),(R Z7609 u116 116),Z247⟩,⟨Z1274,(R Z4953 u76 76),Z1274,Z1274⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z5769 u36 36) u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3201,(R Z6882 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z450 65),Z4346,(R Z7709 u116 116),(R u65 Z450 65)⟩,⟨Z1500,(R Z5055 u76 76),Z1500,Z1500⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5868,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3359,Z6995,Z3359,Z3359⟩⟩,⟨⟨Z691,(R Z4578 u36 36),(R Z7845 u110 110),Z691⟩,⟨Z1813,(R Z5462 u96 96),Z1813,Z1813⟩,⟨(R u63 Z2814 63),Z6571,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3589,(R Z7125 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3797,Z7423,Z88⟩,⟨Z1065,(R Z4838 u96 96),Z1065,Z1065⟩,⟨Z2142,(R (R (R Z5710 u36 36) u96 96) u106 106),Z2142,Z2142⟩,⟨Z3084,Z6817,Z3084,Z3084⟩⟩,⟨⟨(R Z297 u86 86),(R Z4062 u76 76),Z7644,(R Z297 u86 86)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4989 u76 76),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2354,(R Z5793 u38 38),Z2354,Z2354⟩,⟨(R u63 Z3232 63),Z6917,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4466,(R Z7737 u110 110),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5130,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2645 u116 116),Z6031,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3439,Z7025,Z3439,Z3439⟩⟩,⟨⟨(R Z720 u110 110),(R Z4616 u38 38),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1894 u38 38),(R Z5492 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u40 Z2865 40),Z6683,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3635,Z7150,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,Z7443,(R u65 Z130 65)⟩,⟨Z1129,(R Z4865 u36 36),Z1129,Z1129⟩,⟨Z2158,(R Z5729 u96 96),Z2158,Z2158⟩,⟨Z3110,(R Z6835 u110 110),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z341 79),Z4130,(R Z7664 u116 116),(R u79 Z341 79)⟩,⟨Z1390,(R (R (R Z5012 u36 36) u38 38) u76 76),Z1390,Z1390⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z5815 u38 38),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u127 Z3254 127),Z6937,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z580,Z4510,(R Z7764 u110 110),Z580⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5152 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z6151,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3491,Z7063,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z743 79),(R Z4664 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,(R Z5609 u36 36),Z1923,Z1923⟩,⟨(R u113 Z2946 113),Z6723,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3686,Z7172,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,Z7352,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4741 u36 36) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5652,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u90 Z2995 90),Z6747,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z211 1),Z3883,(R Z7487 u116 116),(R u1 Z211 1)⟩,⟨Z1247,Z4897,Z1247,Z1247⟩,⟨Z2242,(R (R Z5755 u36 36) u38 38),Z2242,Z2242⟩,⟨(R u127 Z3162 127),Z6862,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4188,(R Z7694 u116 116),(R u1 Z411 1)⟩,⟨Z1478,(R Z5035 u76 76),Z1478,Z1478⟩,⟨(R u113 Z2538 113),(R Z5844 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,Z6980,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z656 79),(R Z4552 u96 96),(R Z7816 u116 116),(R u79 Z656 79)⟩,⟨Z1783,Z5178,Z1783,Z1783⟩,⟨Z2791,Z6487,Z2791,Z2791⟩,⟨Z3553,Z7112,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3747,Z7391,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4766,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2122,(R Z5678 u38 38),Z2122,Z2122⟩,⟨(R u127 Z3051 127),(R Z6790 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u22 Z264 22),(R Z4014 u38 38),(R Z7630 u116 116),(R u22 Z264 22)⟩,⟨(R u90 Z1317 90),(R (R Z4959 u76 76) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2314,(R Z5774 u36 36),Z2314,Z2314⟩,⟨Z3210,Z6888,Z3210,Z3210⟩⟩,⟨⟨Z460,Z4366,Z7721,Z460⟩,⟨(R u22 Z1508 22),(R Z5095 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2593 u82 82) u116 116),Z5951,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3393,Z6999,Z3393,Z3393⟩⟩,⟨⟨Z695,(R Z4587 u36 36),(R (R Z7849 u110 110) u116 116),Z695⟩,⟨Z1846,(R Z5468 u36 36),Z1846,Z1846⟩,⟨(R u127 Z2834 127),Z6599,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3595,Z7131,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,Z7429,(R u1 Z92 1)⟩,⟨(R Z1072 u86 86),(R (R Z4849 u36 36) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2146,(R (R Z5715 u36 36) u96 96),Z2146,Z2146⟩,⟨Z3089,Z6821,Z3089,Z3089⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4080 u76 76) u96 96),(R Z7649 u116 116),(R u15 Z302 15)⟩,⟨Z1344,(R (R Z4993 u38 38) u76 76),Z1344,Z1344⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R Z5797 u38 38) u106 106),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3237 63),Z6923,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4474 u36 36),(R Z7744 u110 110),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5137,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2669 u20 20),Z6063,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3454,Z7030,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z726 15),(R Z4624 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1900,(R Z5587 u96 96),Z1900,Z1900⟩,⟨(R u88 Z2889 88),(R Z6699 u110 110),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3642,(R Z7160 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z152,Z3860,Z7452,Z152⟩,⟨(R Z1154 u24 24),(R (R Z4869 u38 38) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2211,(R (R Z5733 u96 96) u106 106),Z2211,Z2211⟩,⟨(R Z3119 u116 116),Z6840,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z349,(R Z4148 u96 96),(R Z7674 u110 110),Z349⟩,⟨Z1400,(R (R Z5016 u36 36) u76 76),Z1400,Z1400⟩,⟨(R u49 Z2515 49),(R Z5820 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z6943 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z587,(R (R Z4516 u36 36) u96 96),Z7768,Z587⟩,⟨Z1712,(R Z5157 u38 38),Z1712,Z1712⟩,⟨(R u113 Z2739 113),Z6167,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3498,Z7067,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z748 79),Z4682,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1969,(R Z5615 u36 36),Z1969,Z1969⟩,⟨(R u113 Z2955 113),(R Z6728 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3692,Z7297,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3701,Z7331,(R u1 Z7 1)⟩,⟨Z758,Z4706,Z758,Z758⟩,⟨(R Z1975 u110 110),(R Z5624 u38 38),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2966,Z6735,Z2966,Z2966⟩⟩,⟨⟨(R u84 Z173 84),Z3868,(R Z7464 u110 110),(R u84 Z173 84)⟩,⟨(R u88 Z1162 88),(R Z4883 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2219,(R Z5740 u96 96),Z2219,Z2219⟩,⟨Z3124,Z6847,Z3124,Z3124⟩⟩,⟨⟨(R u40 Z366 40),(R Z4155 u38 38),(R Z7679 u116 116),(R u40 Z366 40)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5022 u38 38) u76 76) u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2527 113),Z5826,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),Z6961,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z618,(R (R Z4526 u96 96) u106 106),(R (R Z7791 u110 110) u116 116),Z618⟩,⟨(R Z1737 u38 38),(R Z5164 u38 38),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2753,Z6303,Z2753,Z2753⟩,⟨Z3527,(R Z7078 u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R Z7359 u116 116),(R u65 Z29 65)⟩,⟨Z935,(R Z4746 u76 76),Z935,Z935⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5658 u96 96),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u90 Z3009 90),Z6777,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z227 65),Z3915,(R Z7585 u116 116),(R u65 Z227 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z4911 u36 36) u76 76),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R (R Z2263 u36 36) u48 48),(R (R Z5761 u36 36) u106 106),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3177,(R Z6874 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z434 65),(R Z4332 u36 36),Z7700,(R u65 Z434 65)⟩,⟨Z1490,(R Z5044 u76 76),Z1490,Z1490⟩,⟨(R u49 Z2544 49),Z5854,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z6986,Z3325,Z3325⟩⟩,⟨⟨Z671,(R Z4559 u36 36),(R (R Z7837 u110 110) u116 116),Z671⟩,⟨Z1797,(R Z5432 u96 96),Z1797,Z1797⟩,⟨(R Z2802 u86 86),Z6539,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3572,Z7117,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R Z7396 u116 116),(R u65 Z62 65)⟩,⟨(R u22 Z1025 22),(R Z4827 u96 96),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2134 u106 106),(R Z5692 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3063 127),Z6809,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z284,Z4026,Z7635,Z284⟩,⟨(R u90 Z1326 90),(R (R Z4981 u36 36) u76 76),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2339,(R Z5781 u36 36),Z2339,Z2339⟩,⟨Z3221,Z6893,Z3221,Z3221⟩⟩,⟨⟨(R Z480 u26 26),(R Z4432 u36 36),(R (R Z7727 u110 110) u116 116),(R Z480 u26 26)⟩,⟨Z1516,(R Z5118 u38 38),Z1516,Z1516⟩,⟨(R u49 Z2598 49),Z5999,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,Z7008,Z3417,Z3417⟩⟩,⟨⟨Z705,(R (R Z4595 u38 38) u106 106),Z705,Z705⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5474 u38 38) u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u127 Z2847 127),Z6623,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3616,Z7136,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,Z7434,(R u65 Z116 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z4856 u96 96),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z2151,(R (R Z5720 u38 38) u96 96),Z2151,Z2151⟩,⟨Z3095,Z6827,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4096 u76 76) u106 106),(R Z7656 u110 110),(R u15 Z317 15)⟩,⟨Z1367,(R (R (R Z5003 u38 38) u76 76) u96 96),Z1367,Z1367⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5804 u38 38),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6929 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4484,Z7757,(R u79 Z556 79)⟩,⟨Z1629,(R Z5145 u96 96),Z1629,Z1629⟩,⟨Z2700,(R Z6087 u110 110),Z2700,Z2700⟩,⟨Z3462,(R Z7035 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z732 15),Z4646,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,(R Z5600 u96 96),Z1912,Z1912⟩,⟨(R u49 Z2921 49),Z6715,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3651,Z7165,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,Z7341,(R u1 Z12 1)⟩,⟨(R u15 Z763 15),Z4728,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2003,(R Z5635 u106 106),Z2003,Z2003⟩,⟨Z2986,Z6739,Z2986,Z2986⟩⟩,⟨⟨(R u84 Z183 84),Z3876,(R Z7480 u116 116),(R u84 Z183 84)⟩,⟨Z1181,(R Z4888 u106 106),Z1181,Z1181⟩,⟨Z2229,(R Z5745 u96 96),Z2229,Z2229⟩,⟨(R u63 Z3128 63),(R Z6853 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4164 u106 106),(R Z7683 u110 110),(R u88 Z385 88)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5027 u38 38) u76 76),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2531 113),Z5831,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z6972,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4534 u96 96),(R Z7795 u116 116),(R u15 Z622 15)⟩,⟨Z1757,Z5169,Z1757,Z1757⟩,⟨(R u22 Z2768 22),(R Z6335 u110 110),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3534,(R Z7104 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,Z7368,(R u65 Z34 65)⟩,⟨(R u84 Z948 84),Z4756,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2084,(R Z5664 u36 36),Z2084,Z2084⟩,⟨(R u63 Z3023 63),Z6782,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3990,Z7595,(R u65 Z238 65)⟩,⟨(R u90 Z1267 90),(R Z4918 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u112 Z2274 112),(R Z5766 u36 36),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3198,(R Z6879 u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z446 65),(R Z4342 u106 106),Z7704,(R u65 Z446 65)⟩,⟨Z1496,(R Z5049 u76 76),Z1496,Z1496⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5861,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3352,Z6990,Z3352,Z3352⟩⟩,⟨⟨Z688,(R Z4570 u36 36),(R Z7841 u116 116),Z688⟩,⟨Z1808,(R (R Z5454 u36 36) u96 96),Z1808,Z1808⟩,⟨Z2806,(R Z6559 u116 116),Z2806,Z2806⟩,⟨Z3579,Z7122,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R Z7420 u116 116),(R u65 Z68 65)⟩,⟨(R Z1049 u17 17),Z4832,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2139,Z5707,Z2139,Z2139⟩,⟨Z3075,(R Z6814 u110 110),Z3075,Z3075⟩⟩,⟨⟨(R Z294 u86 86),Z4046,Z7641,(R Z294 u86 86)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z4985 u76 76),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5788 u36 36),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R Z3227 u110 110),(R Z6898 u116 116),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4444 u106 106),(R Z7731 u116 116),(R Z485 u26 26)⟩,⟨Z1536,(R Z5127 u96 96),Z1536,Z1536⟩,⟨(R u113 Z2634 113),(R Z6015 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3433,Z7022,Z3433,Z3433⟩⟩,⟨⟨Z714,(R Z4610 u38 38),Z714,Z714⟩,⟨Z1871,(R Z5488 u106 106),Z1871,Z1871⟩,⟨Z2855,Z6671,Z2855,Z2855⟩,⟨Z3620,Z7144,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R Z7440 u110 110),(R u65 Z127 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z4860 u36 36),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z2155,(R (R Z5725 u96 96) u106 106),Z2155,Z2155⟩,⟨Z3101,Z6831,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z334 79),(R Z4116 u76 76),Z7661,(R u79 Z334 79)⟩,⟨Z1387,(R (R Z5007 u76 76) u96 96),Z1387,Z1387⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R Z5809 u38 38),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 Z3250 127),Z6934,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z568,Z4496,Z7761,Z568⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5149 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2717 49),Z6131,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3467,Z7058,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z737 15),(R Z4656 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1919,(R Z5606 u96 96),Z1919,Z1919⟩,⟨(R u49 Z2932 49),Z6720,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3666,(R Z7169 u110 110),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R Z7349 u110 110),(R u65 Z21 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4738 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5642,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2990 u26 26),(R Z6744 u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z200 1),Z3880,(R Z7484 u110 110),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4893,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2238 u111 111),(R Z5752 u96 96),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3152 127),(R Z6859 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4178,Z7687,(R u88 Z396 88)⟩,⟨Z1469,(R Z5031 u76 76),Z1469,Z1469⟩,⟨(R u113 Z2535 113),(R Z5838 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6977,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4546 u96 96),(R (R Z7812 u110 110) u116 116),(R u79 Z646 79)⟩,⟨(R Z1762 u106 106),(R Z5175 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2782,Z6446,Z2782,Z2782⟩,⟨Z3540,Z7108,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3743,Z7387,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u84 Z952 84),(R Z4761 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2108,(R Z5670 u36 36),Z2108,Z2108⟩,⟨(R u127 Z3045 127),Z6787,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u22 Z250 22),(R Z4008 u96 96),Z7611,(R u22 Z250 22)⟩,⟨Z1280,(R (R Z4955 u76 76) u96 96),Z1280,Z1280⟩,⟨Z2295,(R (R Z5771 u36 36) u106 106),Z2295,Z2295⟩,⟨Z3202,Z6883,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z452 65),Z4350,Z7710,(R u65 Z452 65)⟩,⟨(R u22 Z1502 22),(R Z5056 u76 76),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2572 113),Z5872,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3375,Z6996,Z3375,Z3375⟩⟩,⟨⟨Z692,(R Z4579 u36 36),(R Z7846 u116 116),Z692⟩,⟨Z1814,(R (R Z5464 u36 36) u38 38),Z1814,Z1814⟩,⟨(R u63 Z2815 63),Z6583,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3591,Z7126,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,Z7424,(R u1 Z89 1)⟩,⟨Z1069,(R Z4839 u36 36),Z1069,Z1069⟩,⟨Z2143,(R (R Z5711 u36 36) u96 96),Z2143,Z2143⟩,⟨Z3085,Z6818,Z3085,Z3085⟩⟩,⟨⟨(R Z298 u86 86),(R Z4072 u76 76),Z7646,(R Z298 u86 86)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z4990 u76 76),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2355,(R Z5794 u38 38),Z2355,Z2355⟩,⟨(R u63 Z3233 63),Z6920,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,Z4468,Z7739,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5131 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2652,Z6039,Z2652,Z2652⟩,⟨Z3445,Z7026,Z3445,Z3445⟩⟩,⟨⟨(R Z721 u110 110),(R Z4619 u38 38),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1896 u38 38),(R Z5493 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u40 Z2871 40),Z6687,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3637,Z7151,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,Z3849,(R Z7449 u110 110),Z139⟩,⟨(R Z1150 u24 24),(R Z4866 u36 36),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2159,(R Z5730 u96 96),Z2159,Z2159⟩,⟨Z3113,(R Z6836 u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z343 79),Z4140,Z7665,(R u79 Z343 79)⟩,⟨Z1392,(R (R Z5013 u36 36) u76 76),Z1392,Z1392⟩,⟨(R u49 Z2509 49),(R Z5816 u38 38),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),Z6940,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z581,Z4512,(R Z7765 u110 110),Z581⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5154 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6155 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3493,(R Z7064 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z744 79),(R Z4670 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1956,(R (R Z5610 u36 36) u106 106),Z1956,Z1956⟩,⟨(R u113 Z2947 113),Z6725,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3689,Z7294,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,Z7353,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4742 u38 38) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2029 u111 111),(R (R Z5653 u36 36) u96 96),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u90 Z2998 90),Z6768,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z213 1),Z3884,Z7488,(R u1 Z213 1)⟩,⟨Z1248,Z4903,Z1248,Z1248⟩,⟨Z2245,(R (R Z5756 u36 36) u38 38),Z2245,Z2245⟩,⟨(R u127 Z3163 127),(R Z6870 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4322,Z7695,(R u1 Z414 1)⟩,⟨Z1479,(R (R Z5039 u76 76) u106 106),Z1479,Z1479⟩,⟨(R u113 Z2540 113),(R Z5845 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3319,Z6981,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4554 u36 36) u38 38),Z7817,(R u79 Z657 79)⟩,⟨(R Z1786 u36 36),Z5182,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2793,Z6491,Z2793,Z2793⟩,⟨Z3555,Z7113,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3749,(R (R Z7392 u110 110) u116 116),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4767,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2125,(R Z5679 u38 38),Z2125,Z2125⟩,⟨(R u127 Z3056 127),Z6791,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4016 u38 38),(R Z7631 u116 116),(R Z269 u38 38)⟩,⟨(R u90 Z1318 90),(R Z4964 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2315,(R Z5776 u36 36),Z2315,Z2315⟩,⟨Z3212,Z6889,Z3212,Z3212⟩⟩,⟨⟨Z466,Z4368,Z7722,Z466⟩,⟨(R u22 Z1509 22),Z5097,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2594,Z5955,Z2594,Z2594⟩,⟨Z3395,Z7000,Z3395,Z3395⟩⟩,⟨⟨Z696,(R Z4588 u36 36),(R (R Z7850 u110 110) u116 116),Z696⟩,⟨Z1848,(R Z5470 u36 36),Z1848,Z1848⟩,⟨(R u127 Z2837 127),Z6607,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3596,Z7132,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3814,(R Z7430 u110 110),(R u1 Z101 1)⟩,⟨(R Z1074 u86 86),(R (R Z4850 u38 38) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2147,(R (R Z5716 u36 36) u96 96),Z2147,Z2147⟩,⟨Z3091,Z6823,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4084 u36 36) u76 76),Z7650,(R u15 Z305 15)⟩,⟨Z1349,(R Z4999 u76 76),Z1349,Z1349⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z5799 u38 38) u106 106),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3238 63),Z6924,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4476 u36 36),Z7747,(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5138 u36 36) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6067,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3455,(R (R Z7031 u110 110) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z727 15),Z4626,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1901,Z5593,Z1901,Z1901⟩,⟨(R u88 Z2900 88),(R Z6703 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3644,Z7161,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3861,(R Z7457 u110 110),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 Z1156 88),(R Z4870 u38 38),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2212,(R (R Z5735 u96 96) u106 106),Z2212,Z2212⟩,⟨Z3120,Z6842,Z3120,Z3120⟩⟩,⟨⟨Z353,(R Z4150 u36 36),(R Z7675 u116 116),Z353⟩,⟨Z1401,(R (R Z5018 u36 36) u76 76),Z1401,Z1401⟩,⟨(R u49 Z2518 49),(R Z5821 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6944,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z588,(R (R Z4518 u38 38) u96 96),(R Z7783 u110 110),Z588⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5158 u38 38) u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),Z6235,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3500,Z7070,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z749 79),Z4690,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5616 u36 36),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u113 Z2956 113),Z6729,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3694,(R Z7304 u116 116),Z3694,Z3694⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40541 ok40541)
