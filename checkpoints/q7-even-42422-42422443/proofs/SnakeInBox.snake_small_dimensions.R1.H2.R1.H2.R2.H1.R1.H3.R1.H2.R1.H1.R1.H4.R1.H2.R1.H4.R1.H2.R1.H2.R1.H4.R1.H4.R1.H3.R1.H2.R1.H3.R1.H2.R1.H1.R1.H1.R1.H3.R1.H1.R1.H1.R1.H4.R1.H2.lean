import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s15260 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1004418178778546244) (lf 155653) (lf 155653)) (lf 11745452199) (lf 7047274535) (lf 3277173)) (node (node (lf 13624254603) (lf 990899679288393736) (lf 13624254603) (lf 13624254603)) (lf 565315) (lf 1657386792662171752) (lf 16644407340)) (node (node (lf 1220629) (lf 909808495569223700) (lf 1220629) (lf 1220629)) (lf 59928551661581) (lf 14020102025499227619436) (lf 837768498280611884)) (node (node (lf 10805813393) (lf 120959433244740) (lf 10805813393) (lf 10805813393)) (lf 12765696389844702937114) (lf 3326245) (lf 1062972116733624328))) (node (node (node (lf 1089541) (lf 122609640210514) (lf 1089541) (lf 1089541)) (lf 16107536528) (lf 15906726091) (lf 1597620)) (node (node (lf 95118293049477) (lf 1062924286098735112) (lf 95118293049477) (lf 95118293049477)) (lf 125357547602052) (lf 16846332147) (lf 13423263816)) (node (node (lf 14429905047) (lf 909834881834975268) (lf 14429905047) (lf 14429905047)) (lf 16107815112) (lf 974959) (lf 1135009372759359546)) (node (node (lf 1035927981061849222) (lf 1098993765584797778) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 138553297944732) (lf 3522881) (lf 122610311659540))) (node (node (node (lf 13221666949) (lf 7748263089678137262088) (lf 13221666949) (lf 13221666949)) (lf 16376045716) (lf 110016824868412175078228012) (lf 119852807847971)) (node (node (lf 13892706443) (lf 1098955282677268492) (lf 13892706443) (lf 13892706443)) (lf 8486466157489704943750) (lf 139104933028069) (lf 16107044940)) (node (node (lf 86322065875085) (lf 129749620686884) (lf 86322065875085) (lf 86322065875085)) (lf 102157552558725185994768402) (lf 9445859000902036996286) (lf 117653516222540)) (node (lf 102816082665643) (lf 106994141370981130044981282) (lf 3391821) (lf 122609103093796))) (node (node (node (lf 13356032135) (lf 882780298319003656) (lf 13356032135) (lf 13356032135)) (lf 855786745484361882) (lf 7584211023) (lf 119857237147676)) (node (node (lf 1187977) (lf 909804097522712588) (lf 1187977) (lf 1187977)) (lf 50033081294923) (lf 16712130805) (lf 16913465468)) (node (node (lf 1319063) (lf 120959432949820) (lf 1319063) (lf 1319063)) (lf 1761367) (lf 3318163) (lf 105012487553032)) (node (lf 33538124898317) (lf 7852597349) (lf 3539297) (lf 105014769811498)))) (node (node (node (node (lf 1106053) (lf 1099000917779185732) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 16577781959) (lf 3449251)) (node (node (lf 13624369291) (lf 8707754990291166740488) (lf 13624369291) (lf 13624369291)) (lf 1614019) (lf 16175194349) (lf 16644423726)) (node (node (lf 10182981046450943836164) (lf 1062930883168501780) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12322920488879339945998) (lf 139105067180253) (lf 1135006073687605292)) (node (node (lf 417827) (lf 1098986069003403332) (lf 417827) (lf 417827)) (lf 138003542139083) (lf 3326251) (lf 105012755988492))) (node (node (node (lf 4630585349) (lf 134155385667700) (lf 4630585349) (lf 4630585349)) (lf 102816619602099) (lf 16846250187) (lf 13423370312)) (node (node (lf 774704907278172292) (lf 666609714691473420) (lf 774704907278172292) (lf 774704907278172292)) (lf 47834057990151) (lf 16577880243) (lf 109963645616186)) (node (node (lf 10537361555) (lf 108858631045156) (lf 10537361555) (lf 10537361555)) (lf 131955221397648) (lf 2105583) (lf 102266795819066)) (node (lf 7046750245) (lf 778331) (lf 3260741) (lf 105014500835364))) (node (node (node (lf 4764803079) (lf 9002641686692668473352) (lf 4764803079) (lf 4764803079)) (lf 135801968320663) (lf 139104396091621) (lf 16644177936)) (node (node (lf 7600842263877932630150) (lf 8707628891700623392780) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 57729259986953) (lf 1135043461982863588) (lf 117661569302606)) (node (node (lf 121506840682645) (lf 909818391173873702) (lf 121506840682645) (lf 121506840682645)) (lf 133605361377491) (lf 8657969249) (lf 117654187327564)) (node (lf 129205167038635) (lf 1876163) (lf 3277139) (lf 14967078948))) (node (node (node (lf 79174032212100) (lf 74773770305544) (lf 79174032212100) (lf 79174032212100)) (lf 9224227823600260169882) (lf 16175194343) (lf 138548935098396)) (node (node (lf 5570207763) (lf 1062970467734618124) (lf 5570207763) (lf 5570207763)) (lf 99740291179273090748661770) (lf 8255135803) (lf 900818891990171676)) (node (node (lf 1269911) (lf 120959835652156) (lf 1269911) (lf 1269911)) (lf 16577650887) (lf 3293453) (lf 860285394489851912)) (node (lf 59927477723173) (lf 7315693637) (lf 3309923) (lf 105015306682418)))) (node (node (node (node (lf 1138823) (lf 1062972120894373958) (lf 1138823) (lf 1138823)) (lf 11745468561) (lf 62129454243913) (lf 3506557)) (node (node (lf 42334217707533) (lf 8707773004689676255240) (lf 42334217707533) (lf 42334217707533)) (lf 46734412161093) (lf 2105585) (lf 13423247432)) (node (node (lf 85771907383428) (lf 120957687906340) (lf 85771907383428) (lf 85771907383428)) (lf 13893197967) (lf 139104664527069) (lf 963864884029259820)) (node (node (lf 10773348923200854310916) (lf 945866979402203210) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 138003407855771) (lf 3162419) (lf 105012756545548))) (node (node (node (lf 2483200005) (lf 134155384815720) (lf 2483200005) (lf 2483200005)) (lf 133603213631667) (lf 1941613) (lf 1597536)) (node (node (lf 3154255887) (lf 765688905285795852) (lf 3154255887) (lf 3154255887)) (lf 127007083520135) (lf 2007157) (lf 13422559304)) (node (node (lf 12550627475) (lf 1062960569982205988) (lf 12550627475) (lf 12550627475)) (lf 63227757764691) (lf 2056431) (lf 102261024456762)) (node (lf 303113) (lf 1827023) (lf 3211591) (lf 105015306240036))) (node (node (node (lf 9597689991) (lf 666607515668217864) (lf 9597689991) (lf 9597689991)) (lf 1107989974220062870) (lf 1135039063399416036) (lf 1135006071808557072)) (node (node (lf 1224996691971768328) (lf 120955674787852) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 1646791) (lf 16712130791) (lf 2031700)) (node (node (lf 990879889489084564) (lf 7305793452179133595690) (lf 990879889489084564) (lf 990879889489084564)) (lf 1089988771729391762) (lf 17249050865) (lf 1080983764853276748)) (node (lf 8633913991695816810658) (lf 1892547) (lf 3391835) (lf 134155384815652))) (node (node (node (lf 109960827576452) (lf 7231889363602151653384) (lf 109960827576452) (lf 109960827576452)) (lf 68723570860061) (lf 16040943791) (lf 102266124582956)) (node (node (lf 10403094675) (lf 909808493555646484) (lf 10403094675) (lf 10403094675)) (lf 1053962173398212802) (lf 16980598971) (lf 1116994972638724124)) (node (node (lf 1237135) (lf 134148204068924) (lf 1237135) (lf 1237135)) (lf 16644751560) (lf 3277077) (lf 1004411577682149384)) (node (lf 11611234445) (lf 6778560549) (lf 3342701) (lf 122609640030268)))) (node (node (node (node (lf 1335435) (lf 122609103339594) (lf 1335435) (lf 1335435)) (lf 11678351504) (lf 7315742763) (lf 13087408144)) (node (node (lf 86321394720907) (lf 9002956938666584981512) (lf 86321394720907) (lf 86321394720907)) (lf 125907571875973) (lf 8255332435) (lf 16107602032)) (node (node (lf 12282159251) (lf 14764441636) (lf 12282159251) (lf 12282159251)) (lf 16174932169) (lf 1139548161054703836) (lf 1080958476085887020)) (node (node (lf 127005875298439) (lf 1098989367538286666) (lf 127005875298439) (lf 127005875298439)) (lf 139103053766813) (lf 3350935) (lf 1004396185324437524))) (node (node (node (lf 10000343173) (lf 6272523563778688778248) (lf 10000343173) (lf 10000343173)) (lf 8929061901273685835922) (lf 62129722466349) (lf 16913031292)) (node (node (lf 9731956871) (lf 945832893064970252) (lf 9731956871) (lf 9731956871)) (lf 8486466157489772093634) (lf 13724936101522781798484) (lf 688204)) (node (node (lf 1286173) (lf 1098993765584617508) (lf 1286173) (lf 1286173)) (lf 63228026216531) (lf 2023647) (lf 1135017065582428232)) (node (lf 1400875) (lf 1585337444088922144) (lf 3162443) (lf 122608700391460))) (node (node (node (lf 11208351879) (lf 9002677715489687502856) (lf 11208351879) (lf 11208351879)) (lf 102816351084699) (lf 1135037413930598572) (lf 12080873500)) (node (node (lf 9731940489) (lf 990899679556829196) (lf 9731940489) (lf 9731940489)) (lf 13490495625) (lf 16577880247) (lf 2031712)) (node (node (lf 221199) (lf 1062942977796407338) (lf 221199) (lf 221199)) (lf 46734814781461) (lf 3187075) (lf 1135039055815114828)) (node (lf 1417261) (lf 1990851) (lf 3440993) (lf 1062972118746890278))) (node (node (node (lf 5033517067) (lf 945830694041911304) (lf 5033517067) (lf 5033517067)) (lf 1564859) (lf 8855513644349823500462) (lf 117659287601196)) (node (node (lf 14161207443) (lf 1062930883167944724) (lf 14161207443) (lf 14161207443)) (lf 8634058124478159274122) (lf 16846119099) (lf 1134992876326617116)) (node (node (lf 6509830173) (lf 990902981849858116) (lf 6509830173) (lf 6509830173)) (lf 2031816) (lf 3178789) (lf 120959097962504)) (node (lf 129753983303820) (lf 134156258156740) (lf 3506545) (lf 129757338239036))))) (node (node (node (node (node (lf 90119) (lf 122610312052804) (lf 90119) (lf 90119)) (lf 11745452175) (lf 6912794663) (lf 3309941)) (node (node (lf 11476787339) (lf 882780300735184904) (lf 11476787339) (lf 11476787339)) (lf 581699) (lf 1657395039200723052) (lf 138550008840236)) (node (node (lf 1243008891726479364) (lf 990907376675209236) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1495254455082893324) (lf 14020102025499227553852) (lf 98967589847084)) (node (node (lf 10805805200) (lf 1062970471492714564) (lf 10805805200) (lf 10805805200)) (lf 121510733439179) (lf 3162411) (lf 1098983321566609416))) (node (node (node (lf 872488965) (lf 1062972121699680338) (lf 872488965) (lf 872488965)) (lf 63225878437907) (lf 15906726059) (lf 1491107)) (node (node (lf 702640716170477700) (lf 1098953083654569992) (lf 702640716170477700) (lf 702640716170477700)) (lf 47834058006599) (lf 16443662547) (lf 1491020)) (node (node (lf 963870385950048390) (lf 120959432949796) (lf 963870385950048390) (lf 963870385950048390)) (lf 13826064528) (lf 14093889000144529899614) (lf 119858847760460)) (node (node (lf 8486322024707295297670) (lf 129757136912488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16913244316) (lf 3547567) (lf 105013293416468))) (node (node (node (lf 882786900221427845) (lf 990868892962357256) (lf 882786900221427845) (lf 882786900221427845)) (lf 100617327796375) (lf 139104396091627) (lf 12080775184)) (node (node (lf 11745222791) (lf 747674510937079820) (lf 11745222791) (lf 11745222791)) (lf 1646665) (lf 139104933028021) (lf 2031692)) (node (node (lf 121506572230805) (lf 134148204068900) (lf 121506572230805) (lf 121506572230805)) (lf 102158438002440724053245970) (lf 8658067569) (lf 119852807913548)) (node (lf 96218878664843) (lf 1892581) (lf 3408207) (lf 115461539381284))) (node (node (node (lf 7305658333200028598407) (lf 891787497707962376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1126004372998078634) (lf 7584210991) (lf 10469769244)) (node (node (lf 1319057) (lf 990907376138338316) (lf 1319057) (lf 1319057)) (lf 58829979623499) (lf 17249018101) (lf 810742501396021276)) (node (node (lf 1319055) (lf 107759119401020) (lf 1319055) (lf 1319055)) (lf 14430134471) (lf 3326211) (lf 122604673597448)) (node (lf 59927477723179) (lf 7047258181) (lf 3162467) (lf 1062972119015325738)))) (node (node (node (node (lf 1138821) (lf 122610312069190) (lf 1138821) (lf 1138821)) (lf 16040452239) (lf 16577781927) (lf 3187075)) (node (node (lf 13624500363) (lf 9002902895471056437256) (lf 13624500363) (lf 13624500363)) (lf 1630403) (lf 1974511) (lf 138550143057966)) (node (node (lf 1243039678521843716) (lf 1098959680724336660) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 12322920488879339913230) (lf 141304224719085) (lf 900814489917128748)) (node (node (lf 1368227) (lf 909835983359918150) (lf 1368227) (lf 1368227)) (lf 121510733373595) (lf 3391789) (lf 122604942032908))) (node (node (node (lf 1409392645) (lf 129755190755432) (lf 1409392645) (lf 1409392645)) (lf 100617462112403) (lf 16846250155) (lf 1335372)) (node (node (lf 774704907479523460) (lf 666609717644263436) (lf 774704907479523460) (lf 774704907479523460)) (lf 98531217785703672605851654) (lf 16846315731) (lf 12482871354)) (node (node (lf 10537361547) (lf 1098987168514752548) (lf 10537361547) (lf 10537361547)) (lf 16107765904) (lf 2105567) (lf 16644489292)) (node (lf 319497) (lf 778319) (lf 3293509) (lf 122606686879780))) (node (node (node (lf 4764852231) (lf 666607514057605128) (lf 4764852231) (lf 4764852231)) (lf 855784546461073558) (lf 132507057823917) (lf 810733704497561616)) (node (node (lf 1187857) (lf 882782497342455820) (lf 1187857) (lf 1187857)) (lf 57729259970569) (lf 1117027414004498612) (lf 16644685902)) (node (node (lf 121506840682637) (lf 1098969576328986662) (lf 121506840682637) (lf 121506840682637)) (lf 120410953375891) (lf 1056881) (lf 1080981565829988428)) (node (lf 129205167055019) (lf 1876131) (lf 3342675) (lf 12818645028))) (node (node (node (lf 900799099506311300) (lf 1062924286098178056) (lf 900799099506311300) (lf 900799099506311300)) (lf 4094124077) (lf 16175194319) (lf 95669054717996)) (node (node (lf 5570453523) (lf 1062926485121990668) (lf 5570453523) (lf 5570453523)) (lf 99740291233316286277107722) (lf 16980599027) (lf 98966516170780)) (node (node (lf 1269903) (lf 1062960569982206012) (lf 1269903) (lf 1269903)) (lf 14430036119) (lf 3326221) (lf 882810539452432392)) (node (lf 59926403915789) (lf 7315693605) (lf 3178861) (lf 1062972119552196658)))) (node (node (node (node (lf 1204359) (lf 1004418179181199434) (lf 1204359) (lf 1204359)) (lf 16174669997) (lf 7584161865) (lf 3359103)) (node (node (lf 80999653353768227677749252) (lf 9002920909869565952008) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 97926681079912863791333380) (lf 7852679251) (lf 1474636)) (node (node (lf 98966516703378) (lf 93465468026916) (lf 98966516703378) (lf 98966516703378)) (lf 16040714439) (lf 1153060609606975724) (lf 981879282807177260)) (node (node (lf 1368103) (lf 120959835897930) (lf 1368103) (lf 1368103)) (lf 8191345281055680184474) (lf 3227955) (lf 122604942589964))) (node (node (node (lf 4630683653) (lf 1099008066416705644) (lf 4630683653) (lf 4630683653)) (lf 8929061901273753084066) (lf 68726792478797) (lf 16107724912)) (node (node (lf 5301739535) (lf 76969840771084) (lf 5301739535) (lf 5301739535)) (lf 127008023109831) (lf 13724936101522781798484) (lf 16644636744)) (node (node (lf 14698111123) (lf 1098989367538040868) (lf 14698111123) (lf 14698111123)) (lf 63228026200147) (lf 2056415) (lf 1135009369000935482)) (node (lf 860197) (lf 193522637217886) (lf 3260743) (lf 122607492284452))) (node (node (node (lf 10134560903) (lf 7748299118475156291592) (lf 10134560903) (lf 10134560903)) (lf 1531963) (lf 9298240007368016167084) (lf 963849490866470928)) (node (node (lf 9731956877) (lf 76972793757708) (lf 9731956877) (lf 9731956877)) (lf 13490512009) (lf 16712130775) (lf 119861129461846)) (node (node (lf 990879889489084556) (lf 882798992432857130) (lf 990879889489084556) (lf 990879889489084556)) (lf 1089990970752647314) (lf 17249018097) (lf 1135026961187029068)) (node (lf 8633859947400709554314) (lf 1990891) (lf 3318163) (lf 1004410480183771174))) (node (node (node (lf 1138699) (lf 7305676339897124077576) (lf 1138699) (lf 1138699)) (lf 4094009373) (lf 16040911055) (lf 109962706092076)) (node (node (lf 12013707411) (lf 945837291111481364) (lf 12013707411) (lf 12013707411)) (lf 981897982089117834) (lf 16846315739) (lf 963856087936237596)) (node (node (lf 1564823) (lf 990900782826569796) (lf 1564823) (lf 1564823)) (lf 1753288) (lf 3293461) (lf 909832137216704520)) (node (lf 15906218155) (lf 16443613413) (lf 3285391) (lf 14967078972)))) (node (node (node (node (lf 1597579) (lf 1099000918181838922) (lf 1597579) (lf 1597579)) (lf 16107552940) (lf 7181262891) (lf 11544059948)) (node (node (lf 95118293049483) (lf 120955406712840) (lf 95118293049483) (lf 95118293049483)) (lf 125357748953282) (lf 7718199347) (lf 2031796)) (node (node (lf 14429642899) (lf 6979813412) (lf 14429642899) (lf 14429642899)) (lf 13893181585) (lf 1153060609204256988) (lf 1135001672419639340)) (node (node (lf 819750800901554310) (lf 120960372768850) (lf 819750800901554310) (lf 819750800901554310)) (lf 16913244378) (lf 3408193) (lf 1004410478975811604))) (node (node (node (lf 13221568645) (lf 7231754255613330292744) (lf 13221568645) (lf 13221568645)) (lf 134702322573461) (lf 68726792233005) (lf 109956800512035)) (node (node (lf 11745239183) (lf 120955674591244) (lf 11745239183) (lf 11745239183)) (lf 7896134315035445444742) (lf 139104933028083) (lf 14362001484)) (node (node (lf 15944730714125) (lf 14764802084) (lf 15944730714125) (lf 15944730714125)) (lf 50033618214931) (lf 2023615) (lf 113255335444556)) (node (lf 90068884478223274941366282) (lf 942181) (lf 3260747) (lf 108864469516324))) (node (node (node (lf 13355835527) (lf 747672307484622856) (lf 13355835527) (lf 13355835527)) (lf 138001260109995) (lf 1135039063399366828) (lf 102265050841116)) (node (node (lf 10805715085) (lf 882782499758440460) (lf 10805715085) (lf 10805715085)) (lf 13490495625) (lf 16577781975) (lf 16912449632)) (node (node (lf 188431) (lf 1098971775352242218) (lf 188431) (lf 188431)) (lf 64327135158293) (lf 3219847) (lf 1135020364117311566)) (node (lf 33538124898341) (lf 8929278100447367282850) (lf 3473761) (lf 1004410480452206634))) (node (node (node (lf 9597722763) (lf 120955406352392) (lf 9597722763) (lf 9597722763)) (lf 1564855) (lf 1974385) (lf 119858310889516)) (node (node (lf 12013756563) (lf 1098959680723779604) (lf 12013756563) (lf 12013756563)) (lf 59928551710789) (lf 9298289549712696230074) (lf 9298239962830412316700)) (node (node (lf 270353) (lf 909834883848290372) (lf 270353) (lf 270353)) (lf 1794139) (lf 3227941) (lf 122610311561224)) (node (lf 1433647) (lf 1892455) (lf 3539313) (lf 134155384815676))))) (node (node (node (node (node (lf 155659) (lf 107764958167108) (lf 155659) (lf 155659)) (lf 16040452267) (lf 16040911047) (lf 3342709)) (node (node (lf 13624270987) (lf 8707745983091911983112) (lf 13624270987) (lf 13624270987)) (lf 614467) (lf 1657395039200723048) (lf 12081020974)) (node (node (lf 1243039678521843730) (lf 120956212019220) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 1495254455082844172) (lf 139105067245805) (lf 927840490828185644)) (node (node (lf 303139) (lf 1098999268511744068) (lf 303139) (lf 303139)) (lf 138003542139091) (lf 3244331) (lf 1098953083654496264))) (node (node (node (lf 1409359877) (lf 14967079016) (lf 1409359877) (lf 1409359877)) (lf 1378164161560985618) (lf 16040943819) (lf 1597622)) (node (node (lf 774698310208405636) (lf 9003074032256896827400) (lf 774698310208405636) (lf 774698310208405636)) (lf 56630687899719) (lf 16443662515) (lf 2031798)) (node (node (lf 3959644179) (lf 107759119400996) (lf 3959644179) (lf 3959644179)) (lf 131955221397648) (lf 2105595) (lf 138550545711180)) (node (node (lf 319525) (lf 134155183489128) (lf 319525) (lf 319525)) (lf 1826911) (lf 3178821) (lf 122605479460884))) (node (node (node (lf 1105927) (lf 630578721601978376) (lf 1105927) (lf 1105927)) (lf 135801968418983) (lf 132507057873069) (lf 9664299024)) (node (node (lf 13892706439) (lf 765688906493804556) (lf 13892706439) (lf 13892706439)) (lf 57729259987013) (lf 136905641205941) (lf 16912449612)) (node (node (lf 121506572230797) (lf 1099008059235991588) (lf 121506572230797) (lf 121506572230797)) (lf 102158438020455122562727954) (lf 8658067553) (lf 138546787287116)) (node (lf 129204361732267) (lf 1925349) (lf 3457359) (lf 122609640030244))) (node (node (node (lf 1140924423) (lf 909801896485879816) (lf 1140924423) (lf 1140924423)) (lf 1126004372998078618) (lf 7449731119) (lf 131951865233436)) (node (node (lf 1204243) (lf 945832894541742092) (lf 1204243) (lf 1204243)) (lf 50032947060747) (lf 140754200477940) (lf 774704904257503260)) (node (node (lf 1564833) (lf 1062957271447273532) (lf 1564833) (lf 1564833)) (lf 16577650899) (lf 3178765) (lf 1004393985495842824)) (node (lf 59926403964941) (lf 7047258149) (lf 3195235) (lf 1004410480989077554)))) (node (node (node (node (lf 1204357) (lf 108864469794886) (lf 1204357) (lf 1204357)) (lf 131403384971431) (lf 15503777959) (lf 3391869)) (node (node (lf 7453250302387237781643) (lf 7748542312855034740744) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1663171) (lf 17248952557) (lf 1491124)) (node (node (lf 99516339626131) (lf 91266444738596) (lf 99516339626131) (lf 99516339626131)) (lf 13893198023) (lf 141304224719069) (lf 927836086473424940)) (node (node (lf 1400995) (lf 120959567462470) (lf 1400995) (lf 1400995)) (lf 138003407855819) (lf 3359023) (lf 1004418175020449804))) (node (node (node (lf 2483134469) (lf 129757338239080) (lf 2483134469) (lf 2483134469)) (lf 133602945179827) (lf 15772246187) (lf 1597516)) (node (node (lf 1140973579) (lf 8707529812508821061644) (lf 1140973579) (lf 1140973579)) (lf 98531217821735768159698950) (lf 16846315699) (lf 16644522042)) (node (node (lf 12550643867) (lf 945866977925742628) (lf 12550643867) (lf 12550643867)) (lf 1728595) (lf 2105535) (lf 16644489312)) (node (lf 860199) (lf 1827035) (lf 3342661) (lf 105014769303588))) (node (node (node (lf 4764917767) (lf 6124985639985762959368) (lf 4764917767) (lf 4764917767)) (lf 1107989974220161190) (lf 139104396091565) (lf 810743600102359056)) (node (node (lf 1224996691971784716) (lf 909804095509331980) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 13490512069) (lf 1135041812513980596) (lf 138552290541646)) (node (node (lf 121506572181645) (lf 120957688053802) (lf 121506572181645) (lf 121506572181645)) (lf 1089990970954113218) (lf 1056865) (lf 1135024762163740748)) (node (lf 129204361715851) (lf 1925351) (lf 3391829) (lf 129755190755364))) (node (node (node (lf 900799099506311300) (lf 1098953083654012936) (lf 900799099506311300) (lf 900799099506311300)) (lf 4094124061) (lf 16175194287) (lf 12081004588)) (node (node (lf 82814444134824463330082835) (lf 1098955282677825548) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 99740291233317385788735498) (lf 16980599019) (lf 1135006072613863452)) (node (node (lf 1564827) (lf 14764802108) (lf 1564827) (lf 1564827)) (lf 9076798001593970114710) (lf 3457297) (lf 1004410478170505224)) (node (lf 59927477723149) (lf 7852564549) (lf 3244397) (lf 122608700391484)))) (node (node (node (node (lf 1597575) (lf 122610312101962) (lf 1597575) (lf 1597575)) (lf 16174669969) (lf 1925227) (lf 3383707)) (node (node (lf 81000834017446539126980612) (lf 990907375869902856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 97926681115941660810297348) (lf 7852679219) (lf 1474644)) (node (node (lf 98966046916740) (lf 1062942977795899428) (lf 98966046916740) (lf 98966046916740)) (lf 13893165199) (lf 1153060609606975708) (lf 94564443062316)) (node (node (lf 100617059360903) (lf 1062970471895367754) (lf 100617059360903) (lf 100617059360903)) (lf 9224371956933029675162) (lf 3277107) (lf 122605478903828))) (node (node (node (lf 4630814725) (lf 5460866824533992112136) (lf 4630814725) (lf 4630814725)) (lf 8929043885775664726162) (lf 68727060930637) (lf 2031779)) (node (node (lf 5301985295) (lf 882782497342259212) (lf 5301985295) (lf 5301985295)) (lf 118211393151111) (lf 1675407238955417700) (lf 138551887888456)) (node (node (lf 12550627467) (lf 120960372588580) (lf 12550627467) (lf 12550627467)) (lf 50033483997203) (lf 2056383) (lf 1135043458022473786)) (node (lf 7046733833) (lf 1585337444088922144) (lf 3293511) (lf 14965768228))) (node (node (node (lf 11208302727) (lf 990873291008933896) (lf 11208302727) (lf 11208302727)) (lf 33539064487979) (lf 1080994218402152620) (lf 94568469331996)) (node (node (lf 1187983) (lf 1062926485121630220) (lf 1187983) (lf 1187983)) (lf 13490512009) (lf 16712130743) (lf 138553095848026)) (node (node (lf 990878240020267148) (lf 891806191687614506) (lf 990878240020267148) (lf 990878240020267148)) (lf 8929206034056095482002) (lf 141304157634800) (lf 131948912312396)) (node (lf 8633913990596238000266) (lf 1925315) (lf 3375457) (lf 122610311807014))) (node (node (node (lf 2885787659) (lf 765686710423339016) (lf 2885787659) (lf 2885787659)) (lf 8389107757) (lf 16040911023) (lf 11543347244)) (node (node (lf 14161191059) (lf 120956211462164) (lf 14161191059) (lf 14161191059)) (lf 1053955576127045770) (lf 16846250203) (lf 981870486714155036)) (node (node (lf 8191210140627507527822) (lf 891820485338775620) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 2031830) (lf 3326229) (lf 1004413776705437704)) (node (lf 130303739125901) (lf 15906676933) (lf 3457393) (lf 12818645052)))) (node (node (node (node (lf 1597587) (lf 122610312167506) (lf 1597587) (lf 1597587)) (lf 131953073684624) (lf 16040960235) (lf 13087637548)) (node (node (lf 86321394720901) (lf 1062970467466182664) (lf 86321394720901) (lf 86321394720901)) (lf 109964384813188) (lf 111830139851395719213236274) (lf 16912908412)) (node (node (lf 12282159239) (lf 129749620326436) (lf 12282159239) (lf 12282159239)) (lf 16174932113) (lf 1056879) (lf 1117005968963125294)) (node (node (lf 1035927981531652258) (lf 1098999269451268178) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 14832844956) (lf 3473729) (lf 1004411578487455764))) (node (node (node (lf 10000375941) (lf 7305541231908302716936) (lf 10000375941) (lf 10000375941)) (lf 12148162708) (lf 110016824881924623630630956) (lf 5637767203)) (node (node (lf 13892722831) (lf 76972793561100) (lf 13892722831) (lf 13892722831)) (lf 8486430125394151096454) (lf 136905641320629) (lf 14630469708)) (node (node (lf 18143888187405) (lf 129757136912420) (lf 18143888187405) (lf 18143888187405)) (lf 63228026183699) (lf 1958111) (lf 963883575726948428)) (node (lf 90068884532266470469812234) (lf 942183) (lf 3293515) (lf 122608834625572))) (node (node (node (lf 11208417415) (lf 765686706262540296) (lf 11208417415) (lf 11208417415)) (lf 138001260109979) (lf 7584211051) (lf 10469605404)) (node (node (lf 1187981) (lf 891789699013197836) (lf 1187981) (lf 1187981)) (lf 1646729) (lf 16577781943) (lf 16644964464)) (node (node (lf 10551960966120767406094) (lf 882803390479368242) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 64327135043605) (lf 3285391) (lf 1135039055815114848)) (node (lf 24741897609229) (lf 1876069) (lf 3490145) (lf 891817740988891178))) (node (node (node (lf 10403029131) (lf 74773770502152) (lf 10403029131) (lf 10403029131)) (lf 1564847) (lf 62129856946281) (lf 11543511084)) (node (node (lf 14161240211) (lf 990899680093700116) (lf 14161240211) (lf 14161240211)) (lf 42336231399437) (lf 2072701) (lf 1135043456009207836)) (node (node (lf 6509830161) (lf 990907379896434756) (lf 6509830161) (lf 6509830161)) (lf 67626072694859) (lf 3260709) (lf 105012488110088)) (node (lf 1360147563759878158) (lf 7986815079) (lf 3424627) (lf 1004411581708681284))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 122608700686404) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11745419407) (lf 16040911015) (lf 3252619)) (node (node (lf 11476885643) (lf 990900778800037896) (lf 11476885643) (lf 11476885643)) (lf 680003) (lf 1657395039200706664) (lf 11677564974)) (node (node (lf 1243039678052057092) (lf 1098999265290518548) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 1695823) (lf 139105067245789) (lf 981883686356729900)) (node (node (lf 352291) (lf 1062957271447568452) (lf 352291) (lf 352291)) (lf 121510733439131) (lf 3260715) (lf 1099000913752653832))) (node (node (node (lf 2483101701) (lf 129757339156588) (lf 2483101701) (lf 2483101701)) (lf 11289920815357025861650) (lf 16040943787) (lf 13087752250)) (node (node (lf 774704907479523466) (lf 666609713080860684) (lf 774704907479523466) (lf 774704907479523466)) (lf 47833655336967) (lf 16577880275) (lf 16912924796)) (node (node (lf 6107389979) (lf 1062957271447273508) (lf 6107389979) (lf 6107389979)) (lf 16107815056) (lf 2105591) (lf 138550545711188)) (node (node (lf 2617548809) (lf 1099008059235991656) (lf 2617548809) (lf 2617548809)) (lf 794719) (lf 3227973) (lf 1062972117538930708))) (node (node (node (lf 2617319431) (lf 8707493781512778776584) (lf 2617319431) (lf 2617319431)) (lf 135801968418967) (lf 139104127639725) (lf 9664462864)) (node (node (lf 13892968591) (lf 990885385905455116) (lf 13892968591) (lf 13892968591)) (lf 40136939708425) (lf 139104664461493) (lf 13825114190)) (node (node (lf 88521223348365) (lf 882796793409601574) (lf 88521223348365) (lf 88521223348365)) (lf 102158438020456222074355730) (lf 1056893) (lf 981902372551442508)) (node (lf 102815948431499) (lf 1990885) (lf 3162451) (lf 14765514788))) (node (node (node (lf 1140924421) (lf 120955406155784) (lf 1140924421) (lf 1140924421)) (lf 1126004372998013082) (lf 16175194347) (lf 16644276252)) (node (node (lf 3422724115) (lf 120955675148300) (lf 3422724115) (lf 3422724115)) (lf 58829979639883) (lf 8255332411) (lf 837768497206870044)) (node (node (lf 1826977) (lf 945866977925742652) (lf 1826977) (lf 1826977)) (lf 14430134423) (lf 3244301) (lf 860280996443275272)) (node (lf 33538124849165) (lf 7852630117) (lf 3260771) (lf 122610311905330)))) (node (node (node (node (lf 1597573) (lf 1062958376529264710) (lf 1597573) (lf 1597573)) (lf 8781505959233624260750) (lf 1108016365720617126) (lf 3416479)) (node (node (lf 1155085) (lf 909801898499457032) (lf 1155085) (lf 1155085)) (lf 1728707) (lf 1974509) (lf 12483723322)) (node (node (lf 99516339626117) (lf 93462515236900) (lf 99516339626117) (lf 99516339626117)) (lf 16040714443) (lf 141304224653533) (lf 94563637755948)) (node (node (lf 1466531) (lf 1062958370959196230) (lf 1466531) (lf 1466531)) (lf 120410684874907) (lf 3457327) (lf 122610311593996))) (node (node (node (lf 4630618117) (lf 134153237332072) (lf 4630618117) (lf 4630618117)) (lf 102816619585683) (lf 9224444023324234301610) (lf 13826023502)) (node (node (lf 1140973575) (lf 9002677717688710758412) (lf 1140973575) (lf 1140973575)) (lf 118210990497927) (lf 16309182643) (lf 138550948364346)) (node (node (lf 14698127515) (lf 111057654333476) (lf 14698127515) (lf 14698127515)) (lf 50033618231379) (lf 2056439) (lf 102260219150394)) (node (lf 7046750217) (lf 1827031) (lf 3162439) (lf 122606955348004))) (node (node (node (lf 4765048839) (lf 6272559592575707807752) (lf 4765048839) (lf 4765048839)) (lf 1107989974220161174) (lf 139104127590573) (lf 837768496401563664)) (node (node (lf 1224996691971784712) (lf 945832893065166860) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 13490512069) (lf 16712130803) (lf 14630469716)) (node (node (lf 720662262378037388) (lf 1062942977796046890) (lf 720662262378037388) (lf 720662262378037388)) (lf 981902380672499858) (lf 17249050873) (lf 119853210615884)) (node (lf 6862972516324592599178) (lf 1990887) (lf 3359067) (lf 129757338239012))) (node (node (node (lf 109960827576454) (lf 747672311913824264) (lf 109960827576454) (lf 109960827576454)) (lf 8389107771) (lf 16040943823) (lf 12215222316)) (node (node (lf 10134659219) (lf 891794094777729044) (lf 10134659219) (lf 10134659219)) (lf 120410416439435) (lf 16980599003) (lf 837755298235498524)) (node (node (lf 1826971) (lf 129757136912444) (lf 1826971) (lf 1826971)) (lf 16711868617) (lf 3522835) (lf 891817738707189768)) (node (lf 11068532857727317475340) (lf 7852564517) (lf 3309933) (lf 122609103093820)))) (node (node (node (node (lf 1204363) (lf 111063493050442) (lf 1204363) (lf 1204363)) (lf 16174653585) (lf 7315742795) (lf 3506559)) (node (node (lf 81000834017453136196747268) (lf 8707809033486695284744) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 97926681115943859833552900) (lf 7986896979) (lf 1474656)) (node (node (lf 98966516703364) (lf 115454224334884) (lf 98966516703364) (lf 98966516703364)) (lf 8781650092016033906830) (lf 1153060609606910172) (lf 136350985191468)) (node (node (lf 127005875364007) (lf 1062960569982451786) (lf 127005875364007) (lf 127005875364007)) (lf 9224371956382669815962) (lf 3359035) (lf 1004393986301149204))) (node (node (node (lf 9463472261) (lf 630578717038575624) (lf 9463472261) (lf 9463472261)) (lf 8929061900174174208146) (lf 68727060930605) (lf 2031811)) (node (node (lf 9731956875) (lf 909804095509135372) (lf 9731956875) (lf 9731956875)) (lf 127007486173319) (lf 1675403390463279188) (lf 13825065036)) (node (node (lf 14698373275) (lf 1062964968028782628) (lf 14698373275) (lf 14698373275)) (lf 63227623530515) (lf 2023663) (lf 109956800544840)) (node (lf 860169) (lf 1585337444088922144) (lf 3342663) (lf 107764957872164))) (node (node (node (lf 13355786375) (lf 8707529810309797806088) (lf 13355786375) (lf 13355786375)) (lf 11585104750433446281242) (lf 1135039063399415980) (lf 95667980976156)) (node (node (lf 9731940489) (lf 7305793435686459179020) (lf 9731940489) (lf 9731940489)) (lf 1646789) (lf 16577880279) (lf 16107044960)) (node (node (lf 990879889489035404) (lf 1062970469747884074) (lf 990879889489035404) (lf 990879889489035404)) (lf 64327135158341) (lf 3162371) (lf 138546787385420)) (node (lf 8633913991695749628042) (lf 1925283) (lf 3408225) (lf 105014501376038))) (node (node (node (lf 5033271307) (lf 8707628889501600137224) (lf 5033271307) (lf 5033271307)) (lf 8389107741) (lf 16040714415) (lf 113261241024556)) (node (node (lf 12013723795) (lf 81370840072212) (lf 12013723795) (lf 12013723795)) (lf 1053962173196812426) (lf 16846250171) (lf 1134992876326518812)) (node (node (lf 270365) (lf 8707755023276515573828) (lf 270365) (lf 270365)) (lf 16644751560) (lf 3490079) (lf 945860934235734024)) (node (lf 15906218125) (lf 16443547845) (lf 3482023) (lf 14966128700)))) (node (node (node (node (lf 7158066364012550996100) (lf 115461539561554) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 16107552912) (lf 16846266603) (lf 13087653934)) (node (node (lf 95118293082253) (lf 1098999264485212168) (lf 95118293082253) (lf 95118293082253)) (lf 1026930679425286276) (lf 16577896691) (lf 12483739706)) (node (node (lf 14429642887) (lf 891820483057057828) (lf 14429642887) (lf 14429642887)) (lf 16174882961) (lf 1007727) (lf 900822192135667770)) (node (node (lf 1035923583015338118) (lf 1062964968028962898) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 138553297944732) (lf 3506497) (lf 1004418175557320724))) (node (node (node (lf 13221601413) (lf 7453115184498247565320) (lf 13221601413) (lf 13221601413)) (lf 16376045746) (lf 110016382146554406048989228) (lf 117653516156963)) (node (node (lf 11745222795) (lf 1062926485121433612) (lf 11745222795) (lf 11745222795)) (lf 8486466154191170060422) (lf 139104664576181) (lf 786508)) (node (node (lf 33537050976269) (lf 134155183489060) (lf 33537050976269) (lf 33537050976269)) (lf 102158438020456222141603906) (lf 1958079) (lf 981897974504865868)) (node (lf 90068884532267569981440010) (lf 942187) (lf 3342667) (lf 111063492804644))) (node (node (node (lf 13355901063) (lf 74770817515528) (lf 13355901063) (lf 13355901063)) (lf 138001260044443) (lf 7584211047) (lf 113260167282716)) (node (node (lf 10805715081) (lf 990902978091761676) (lf 10805715081) (lf 10805715081)) (lf 1663051) (lf 16577650871) (lf 138554572243056)) (node (node (lf 1319067) (lf 909834881834975292) (lf 1319067) (lf 1319067)) (lf 1531287650685190164) (lf 3293443) (lf 1004384089891045384)) (node (lf 59926403964965) (lf 7315726437) (lf 3514795) (lf 122610311839786))) (node (node (node (lf 11476770955) (lf 1098953083654209544) (lf 11476770955) (lf 11476770955)) (lf 175930450870304) (lf 70926084186217) (lf 131952938975276)) (node (node (lf 14161436819) (lf 882786897804951572) (lf 14161436819) (lf 14161436819)) (lf 59928551710733) (lf 68727329366077) (lf 810743601981407276)) (node (node (lf 794657) (lf 945863680867319876) (lf 794657) (lf 794657)) (lf 12765696389844703002650) (lf 3309861) (lf 1062954524547579912)) (node (lf 1360147563759845390) (lf 7047274567) (lf 3178869) (lf 1004413780731969604))))))
set_option maxRecDepth 524288 in
private def p15260 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8da28dc03d0a3517de1f989fa8beb062c50d45f387de27422efc2ff1305174e0148a0c8b4713b44f245a1831626721d5c1eb14050ea614089f685070a0c4e141178062045a00cc28d003106360c689c4837b061c0de41bf830e06fa0ddc18703750bb614282ec85d30a141744191830a0642113c189044d0a4e1408292852f0a0414b4343850e0d0a155c28305550ab614182ac867f0a1c19f4347850e0d1a1a0c28706810e061d4838086130eac18440ed8b4603b22ccc5a30b4105762ef815c800f166400345818b3216022b5c5990ad5157e2e9855e8ad3174c2b445e98bee17d22e2c5f70b89163e2fb858e893b182424e45e78c1e18322e8c60f0ba1173630785cc8b83183c2e0458b8c1e162a2f1c6150bc5173e30a85ce8b2f18542cb45e58be618022b3c6070acd15be305856e8aaf182c2ab45c78c16171a291c6170a45178e3098522893b17f424e43c18bce0f022bbc5e5078115be2f183c08ac717a41e0415d8aee0572076c56f01d9001e2b180068abf157c00345578aae001a1d9c18507ce277a1d3c0410b790dfe1d4837e86170eac18542eb850a0baa1a2c28706890a861d383b285130a241504a3384f228ca14fc289053d26a614489a8942b09e450a4a25851e2892524c17d076d282e20d8a0a93e70a344f949f5851a27d24fcc4af13f127a614689e893b30fac4ec49cb831e272a4f7c28d13dd26e61cc89b8853b010414e420f84fa083a18bc3b1062d073e0c681ce83a706340e941d1831a074214dc28905350be614682f885e70a3417942f1851a0bc2126c27b0499094613d825084d309e4134426384f2098a130c27904c106860c581a0833b062c0ce41a38316068a0eac18d03a908d60c7823486ab0a3c1aa434f851e0d3a0cdc18b03350afe14582be86db0ebc1b6424b84f6092a127c27b049d08e60c782388467063c1194237831e08da0ebc18d03ad0af614582bc85730a2c15c42bb85160aea17ac28d05e90bde14682f686a70a3c1a94397875a0e5a1cac3ad07290e4e1d6839293670a344d942c185160b021a6c28f0699273e13d89ce8b2701042c9403380660a5244fc109113e0a52523c12d029d29160738a289487102c2724a41888611241ed42c180c210341604a3f831e13c42758238947b030c05f801e852b0a0414a4a3b87a200540cf43b5874e15341da49af826a26ba1a8c28f06a128e61398a3492fb0d6c4be4a3786ba0d6c4bf4a3582fe167a519c4f104c50ee61d383b8853f00ec14f4a3188d2119c1ed4a2f874e05e41da4a2d813e0552515c055007201a24cec20103a12616483898506b22672514c2810066041c44f829486a312bc1a84a278aa21134289435181fe0d422cfc3a70a9a0ed42cf827e84cb09e413245898b321622512c0f506a5286e50c8a1a944700e40888a21802601a250fc3af06e9287609a8266943701540d0434d875a0ebc1a64a198816101c2a042258312089250bc28f01ea0d4250ac4f104c927962a889e494270a3c1a84a11816207fa133c27904cd283e13c84f104cd23a6096815288e311d423883da91bf061c03a81bc91b3237c46c82fb11d1283616583e30529260e17e89829417061c03c81bc8b57174c2d545738ba615ca44fc5ad0aeb16642ba4895912a227c1ab8880941322541ad889e89f70f341e784fa940f0f141e384fa936f10344db41fd88c602c40fe43b7874e15241db451b813e026c28d8059003d27861f3802713c128161f384ff0881280e1f58419030e01d44ec81bb0b0615e2500c0ab0a9e15024ffc28b07620ebc16045918c1616424fec9fd086e10e43ab49fd8e2a10d438d49fb87b612ec22849f981fe0d524fbc029052527d604082f293e704bc09582f293e30ebc08d801f025205d22c6c6150b1902ae27684eb07b5029e053800b0155067e0c5819e93df020417a49b7831626da00cc42905ea0bc400c84f307b527b627783990a2d27ae231848493d3020417b49e7873214622cfc59f0bbb177c2ee49e588ce15024f1c3ad04f213e42a04157893e0f6c26884ca82ab05540af815693c306144efc1e903212776278854093b717b42bd49d9830a00b40f5819093a700dc4e949d781c201a24eac0d900d1274e06c80a48bdb181c2f649d189fe12e24e7c4df0242093a4e6c011001601b24e5c4ad09f208da2b8c35b01d2042208bc3ef0321044e2f9857080e3045c006811280df01c4004806e93930a34216808b05e9271e1ed8479094215024e2c07f0402074a4d5c0f101de05d22e4c3b108ee0c5a2dcc1e31221146e0a08147013605d407785b88a331464292851a8b73062c051801f0282051c4d545b58ba616d214ec289053916be30585b88ab315642d745838c16160a150c3f505410a7616b829c8abb15742e449c387fe0aaa4e0c0f5022116c600b81108b2b15742ca455b8ab616c24dfc289053926f6144829e8b7b0a241504543888210fc2a184848b270a241fb82a08ac315842de45858b26181c2c240d181a215b62ed845b8bee15b208dc11b023e007a22bc45b078a115a4ddc11d0232007a4dcc4ef025e0e524dbc061034126d60b0816902a526ce095812f05ed257e180895e9363058c0b58152935f14b429281c704cd26b602c89ab80ba05d24d4c03f0541009601289a90046009c45349a9804a212c0168834804b00940158031106d) (q (ReplayFast.packedGroup 6 0xd841bd82bf05ee237447082e50e6e0a9420b85b50781172e074804911ba0afc1b083430aeb172c083c575020d1fa60c2849301d20a1c2ab84b78bfe12da3f0c7d7092603a43ee83430b96171c2ba85ff0ae212e409c84fd074624ea3eec36106e51f5e249818503d61f5c08b47cd9212242c47b88ab09261f5c4ec47c3898e144a2efc4df0bbd16561e283c3061a0af400882f48b0f00d40c843bb838e04d413041bd81d6089c3e18190806300c412a80e7037a161c2c185950af2089c1dd81908f8f005c05247c38b2215e23dfc0dd014d1eee28887b187e613323d6c2dd00dd1ea609c85708f2300440524789806e29aa3bfc00d002e028a3b9c77310091df61ad849313a11dde0d280288ee706a4014476f80ae01aa3b5c9db087d1d9e1e6845885bf074453681ce805329c401482df07ca0f8c3db42df900a0fc43e5402994e21ea401482df0ece1d74537880d100a1df41638049006a09ec13e819b033a1dbc00883cd07f61fa43b5848f04351dae13c827d03ae1f840ec81910fea15e412a85830ab2282c1558817060e0bd23b4c3cd08a11ca61208729047d1d9e3d481b305bd1d861f984c907a61142394c27904f616de07982388b6b179425b42df8eba1f2c0db876085070d745224233801206260098114805300a440287b70eba06d43b54029846629bc3b484950b6e00a43dd81b514de203c16f82830ee6106453c87dc805316dc01487cd036a1dda014c5b7058a0ffc24a8189050209e413d827d0ece1d743b080490052066c0ce8011079a075c3d684190e52158c3df85b50efe0bd23b3c49504f209ec13e81b5033606743ae828300220f3420c81d70ecd16de53785b68ed31da43b787e88ed31da43b7c27904f609f43c8819a846709e413d827d0ede08cc3b487890f23004c11c83cf03391e2613d827d03351da613d827d0f62066c02a81b50ed108ce13c827b100a1f2c417882b0fd200d453084a5046608e411d881f01ca1e8c3fa835903d2298c0c8476f94de1dbc40285b7901a1f2c415875d0efa0b1c2db879106020ea42d6858113b116de537880d058e012401a827b04fa16dc40b819d04f209f41e683fb0e521f8403f81d68b6f29bc40682c7009200d453c87e103be29bc406827b04fa06743c485b70b0206423c4c3cd07f627bc3bfc30705551de603a80948edf1e243e1876f0eba1daa3b7c76f0eef1d743bf476f85be1dcc53c876f08321f1a3b7c2df0ee60a0c24d876e8ee71d743b9476f84f609f40cd819d0eba00441e6877705ee0e0c3bc428385be0a0453f81890aee156c537827b04fa066c0ce875d008a00441e6876f0ee60bd4162830705050b7e16f8a7b14f929fe537827b04fa0fec1ff81a300aa1dba53dc53504f214fc13d827d03b229ec1e6842f034600440e74a7d85f600d453781910afe16ac14982c50eba1dba53dc27904fa07640ef81d10f8f1d743b347c38f121d743b04789831229bc13c827b04fa06d40cd819d0f6e1eec3e6804500220f341e783fb050200a416581d70f5a106439487bf05ea0c1c14185590ab616942bb83a909361e243e1472988320a040c4827904f60bec03c82930b4a15bc2ab82230e511e2613d827d06021f1c3c4838301020d4c17b8013079a068a53cc27904fa29de216808b03ad29c63d4827b04fa29c41e1819c94eb09ec3524a73879a0bd2538ca710f510c9618380cb08f60c92538c27b04fa16f4004819a94df09ec13e840d00c2068a536c3cd0022068a535c06b14d300440514a6789860de2532c2d70535298e2bf8573020d1cce13682770e6526a61fb89a894c309e413d8a5f81fe12bc11c4a5d8842114216dc27904fa0b6a4fec4a5046527ee13687208acf159c2bd49958dce09bc37642db80fe073a14fc3f705b60a7a4bcc1910faf12dc2f2857c8f531ea40d987d691b3128c512475d84f609f402a819a8eab12b44fd40b7816e02e400f47199376007c115824e887710ec4fe8718887727f43ae843b0ea9177e090836c81fb23642ef89790602265207cc0fd01f205d252dc2d9149d296613c812d02e9285e09682668adb15b4066471d8382099a2f1c4e9019d171629784d909be285c1ca45658b8a176a2a1c0b301621c7212bc1b709090496092825687fb15942b4856f0bde117c2a183fd0bc5295e2b585ac94ab14d428b4289807e0a22529c0390c16007a528c60b00d1293e01d89be949b0f141e984ca9497277c14a4a1b825204ac00f45d182ea090c10745c38ba2170a508c12d141d27de23180b10baa176c2c6845b0bd207f44fb80cc941b149c29785168be315ac2f84a0389e2145a26bc4d70a810c261708465061127ee254854093ef079424149eb805e025a28ec2770a39270e05880cc8bcf06541288537041d06be2ed85e908b617542c680b108c627ac50881af019d166e13b89c28a07151c13f85030bce166a307c60f0905279601f89be93bf16042d644e98ada0ee21c0c4e905c20e024e2c9bb04a10c2e05a830a938705dc2cf499d89f20e5a4c1c03d0145185e1fa829a8a3b151c13f4487881a0afa240c4870a3a120230ac1770c27152c13f45fb8b3217ea036c60b00d9183e1dc85f98bba17e2306c0e100dd07fe23281fe81a305f404880d10771182e028805302e9157e2af85628c13004403446078a8a0ee2300c84b06b621b22fec0ff095e) (ReplayFast.packedGroup 6 0x16bc142809505d1019617e802f05120f8c153881d00ee0a141d783ad076201943a087430e7618f414b833906760b9c2d280958aae15bc02282a90a6501962ba82fd005e0a241f182a7103a01dc14283af0aee06f4413841704e20df41978333066a1d2431f80950e9610fc2f58571042e155c3bd80650ca5025620b8285074a0ec423d854905420c9c2ea85db019617a41fe809484e3105c1f18285075e0eb4320874705d60cc42d785610b4a17ac2b18293082210fa0dec2a7103a15d42bb84b1011e10c42e38271037a1f22138c3af02ce05bc1be832f0e921d342a285010c22177451783be837b15d404783af075a1d1c3a9833102ce05bc1d681530fe61bd413881bd0e4608ec3f345c788620a9c40e816702de0eb41d88153089a172c197874f0e7e1bd42e387508b970ebc1d886f30e921cf43a585c782f211842d9c5490c1d15de1d783ad0e260cbc38845758f92079c3f94571875e0b741b9455d8f72079c3f6455b87ca00b40c8453387f627fc4054523894a03cc11d8236896f0fc42c342999352059c0b783ad0b260a62259c04f08060aaa24cc2c306e5125e1d882d701ba0c8a243c3af05ae0dca23fc3c30ecd11f628882d488670fd41d343c185fa0a5a1a6c3af075a0ec417982f1002e0f4c1aa42f9875a0ec4045842d05f10b86252823685130a2427e882505ab0eb41cd42898512209416a85330a560eb41cd82e10d7a1ae41978821069a128c28942e1875a0e6c41685330a560b84403835b10320bfc3c989a90a250d6e1d683b105e60bc400583c50b790b861e082fb10310a261448825075a0b8436a851110620a7440380f50d9e0d5c41042e182ba206414482d5076203d4219832f10410a261d683b102ba206414486d50d9a0b8436242898f4a057440c8825075a0ec4288883106b60a24403835d0d9e10ce35c82e10d8d0d6e3fb87a502ce05bc1d683b10f26053c09f865d0cc20b8432f41a7875e0eb40d34347875e0eb41d882b905760f3400882f885ab0d1c412413b85aa04ea1a3c3ad073a0ebc0b3816f075a0ec436986c90d760d6c1a382e10f2620b440c830105e2201c0a783c5074d0ef61de83b887830eb41d889f502ba1e4c180882c877f054c37943bd8bf212121a3c3b1075e1b241d686d302ba0d1a1adc3b1075e1b241d686d313ea0d1e35d82e110310cfe00483c313790cb602a83258072275a187c511073503d61d783ad01e90a9e251834c8533053c1ce40f581ea0d3a0d3c28f13f105761d683b1027b1084178413b80ae0aea083c4f9026e099a026c061090d012e2a889dc807f077443b403b88420bd2010c3cd033d001621682f6800700fc01d80410042002c004832d07ba0f141fb83f50532041c002835b034e0cfc4528a090c021e143c388490f0607ac4ec85790afe15ec2ac85af0ad217b41a383bf077a125c19884990212224c17b82f507120c34187830711160ab4001804d00960c9409c813d02760e8c0ae84fd054d0c961928092868f27642bd85ed0afe15a42bc85c70b5e07ac074810911260bdc1bd87dd068d0cfe004800b004200141ad81b7034d0a961ce83a309de0a942894109882e0bfc089810901290a9e21e847f08fa148a0d3c3c3134e250c47681a71145025603b82ff0129069e00481a71296067c0fd82010756256a002c3c5054e242448588f7115607ac4ec89050af215fc2d78569067e240417b82f507120dec45589050b5e0cfc48085c709261e8c3d2830f05ca1e8c3d2832b061e032c1b982e306c2001219fc07705fe044c19f8094854f0f0c0db8857109620d40d4884d033e07ec10083ab109d00161a38541000a0a9a1a2c39b025e0e8a1a1c39b07460d060978396867f0c1c0658322864b032c19582e589221504171c37909a60dca153c09302720e8c152c54f06f10426192843e820f00840058009054a041c08482a7115a229c457849305c615f42f285f311510b8e1d988a8854f0a9c0da88f8854f0f141ee83c3036a23ec24982a711de0af415f8595060e0d8447881130b7617942ae833f06f612cc47a84fd07350a9e249828707fe0b2431d873705fe23c417a8307068216cc2ad85e50aee10cc259411380ee105c172410990ae212c42c8835092627642be85e50be62142083c3c507ba0f0c010800b0012041c0db811310d620dc084885e8227124c0748287030a0a9c42382e306860d141b0837b057e0bdc41e883f07fe105c1e088430bca044c25c8571074313f409c83a0854f124c15382e38b8e12da153c7d7030a124c074828706860d141b0837b057e0bdc444889107fe01dc3f4889d054e1cdc17183c102261ea41ce434187fe0b2402482aa82131df409f86030ae615c2083c107118206d44244107820e25140da88a4820f008408380e910da27642bf8573021204fc43f410781d20f141e18021001600240da810705fe24cc17b82f50b2a0dec183892b07fe0b2402482ab0b6615743ee8340820f03a439b82c912560af41868307126601dc20b82e9020e16fa172c2ff05d10a961ee87cd054a269c4a188ed01d200844ec857f0ae6042409f8970854b03a41e283dd078600840058009054a250445088eb0aea124c0748021001600241a1834506c20dec15f82f7131e265c02480770fd10a9624980e9078a0f741e182870fc222f442281850b961fa42ba8343068a))) (q (ReplayFast.packedGroup 6 0x126e2b283b8893308a450a8169049d02a6004801101510c2e21b84390e490a8e15183b90aca0c2a23ec3cf07a611e2237c6e304da1c02220c24f049a04740cf443f85a20db220dc3d508f1105611482648823062c0c7824c812b109c04a44018a6214a428943ff883a115209dc47302750c264b5830912c90ff630d861d07b50f8649482c712490f060648174877f020c0e94127824e170c16a43b1872e05a41b643ad84ee1b921d4c229139d0e960c081bc87430b2c164891e870326ac091437d84b205d21adc0fb02e90d36450888f05fe2112098c13702620d4a1a3c12104a10cf64508987058e263a19dc5310a521f0a19cc05d03410cc649388bf05fa24c2197c061033d017e02f836b057d0cb616482cb12ed08361068478864b233417d88ca861f0c3c49082ff11690c3e18082fb116d0c2617e88d480ff01fc05242f98302053a175c18b0a350b663ae85f4809709e402542d5816a0c22093c12707010b060bd89c2855305f42cf429387e20a4a150c2730c290a7e0bb851c822f061408b418d83e2063214cc3ad13710a4e01a8292807300e408a42978382041a140c12f0729094e02f82ba844b1d5411b41bd876202f40ba418983160a2c20680aa82cf258417d896882bb10b4045839905ed04ee23783da822702241c582f681af01fc0ea405580aa06cc0db87b9053e1d8a02ac0d707c60b1402a811303661ed43c58023005604fc07580e9113d044e02a80d7058a0f8c153878d004600ac07582950b5a16041f182a70f8a1fc40f3858680ab03d40d981b700aa1d8a07ac1b30f5503ae0d9848701d61ee41ae87d081d703ac15387c481d7121c1ac87b881af035c1d783b106f9035e07581b501ad03ae09d81b30f79015602a803713a9035e1d783b10ee20b043b2409580fe074a03ac0d71455013e1d8848f01ba0c9a023c14d0541008e011815d012a013c01182890f920be43d7835b0f720c0401783df008e0a4c2b882c3058a0b2c1a38770808f10640f28075060200bc02340958f9e013e0118289009e044c04a87a702ce03ac07a882282cf0ebc1d8840107fe06f2075c18905f203ac1f28185075a0ec40b3841505e1062617c80eb0af2156a0b3c2870b0615bc46f849b0926094c3f5852310650256089802305f2013c0758289012a062411283b1075e0a5c3cf81a90f2e0b043ce841900ea00b41f28185036a1d7c070816706460c0416c879a844b0be404781f883130d340114167850e0ebc1d683b10e261c34388833b05520ce42af40958226008c17c804f01d600b414483e5075a0ec417883c502ce276420c83b10afe15ec2b485ed0ef2025421f416786020e9c0da81a90501044e01182f9009e03ac3cc87e302260be41d6839d0fbd044e09c802d022615fc4ec41138ad20be41d683b105e60bc403983c5012e0e9c18087da81d707ac0ee87e2809f05740114047875a0622022c5af0225008e02283ad02ce011c02780eb044a0bfc0118077082e0a241ef829909fa11042f78569012e04e41ce429985aa0112140c76d065a1f4a112c02301d61f0411289d905120a042b88774850315fc2d583df05321ffc18082cb07510896144881b0fde03d4409849307be13fc1d9857d0bca12d20c4c5ad0b4e15ac2f6809707421102011c02d004600bc3dc8a5b0ec503ae0758781051206d43e740eb807203ac0c48324837b204416087d881d703d44118289037a08ec3e787eb0ab603ac24d85790b2208920dec52b0a7206f2027c047009e1fe40f387ce837b139450f404f83da07ac3da404782ce01142198047037a00b402741bd85020bac07a87c5051210cc0de847d065e1f442d48357092616d2175c47d03ce0a041448433037a03d419787fb051210cc0de80f50fe20d5c07a87f1092616d42d44281886615720dec3e507c61ee2027c02f0f71011e0228167008e0a2423e843301ea0a040f9833c808f03d41d6830f005a0a241f28433008e0cbc2d685810ab5011e016828907ca061417584330ffe20040de87e5050a01dc075849b0ab615e42c885570ade089c20a841b04a61f6c0f985a10fa6011c027876d02761ff2175c4330512069c19882eb03e60a040c283e5005a156c2bc857f0b560cbc3ff8809100206f43ed82850926106c2b7432f85120cbc1d2881306ae206a1d2c3af05fa1264149432f87620f0414a832f058603841914281875e0ec43dc87d10f8a1f043d7828107c600bc24983570782061c20d85a50ade10041ff837d8f560b043de42eb8662069c21982eb067b1ee43e887c50f820d5c17e870e8663129411d87ba865f204c3ff877510360a1c1ab85d285d706cc14442e994ae0a4a173c557067a15ba0b3c04502ce05bc047814f05430eb41ce4045808a1e8214bc3af076210041ff879705821e72138c2dd0c1904ee1d783b1027506f61d783b108020ffc3e982c10ff901960798236808b01940224095819611ec1934045808a00b43e44045905203d440e849305120f8440a8077008a06f4219880306ae0bf41d783ad07621d043a1873b052e0cec17380950b49011603b828510520a2441382ff01ea20741f083af075a0a742b888030ef60d5c16583a90e821d0c31e80450b4906f60c287c880cb1e842c9881500ca200a022c33b0aae011440580490ae21dea022c045075e0ec416082bb0faa0b4c023877a812b) (q (ReplayFast.packedGroup 6 0xb0c145828f0e1a1892007c4850c52007400a801b001e095c318861902fa0c64210862f076a17542ed858d08b60f541e883c907b202cc14683fd019e06ac05a873a851b024406642578c6218643198a4902fa15242ed81af0bd2187c146862f0bc6118412b44858c4a18a431b84d5063618c424282150c4228ec2da85cd0c721bcc31344858c6e13541ec83c907aa0f44318862f0c6615340bf84610c420edc2cf85d50bb616342f48485035a16d405a86390c3e09d410883fc8b6b153c2da45e38166178a01fc5f5007d145629885148e930b2c4aa474789aa09423a1c52f0a29059e0b3896e8e830c1c193473f863e0de239ec881110e0b1444d4465845208f2151c46505451cee109861e8e6f02f418b416f82de150239ac48f0441161626a824c844f0954113858514151b5600385bf05d91b4e36a86d28b9b08a4126824b0a5e1732391c52f0a2502c6058856d82fa15b41dc471388c616ca388c17d0b650a3623b828b051a031c18b470f82d205840a845b98e1e16e449e470f83b607a44ab470d8bbe0dca37ec98111021bd616489728de709bc51a45c9818e1722378c22901d51b9626a824d14861102094c129021a0542198c4350b650c3e18783308dab09dc4ca46d393f62652363c541071a0c42251c50f0a12150220fc41d083e15021e0c51b07810df6121837c87d313141fc43e589460d4a1efc3e507d2249c1ef8924884712ec26083da8707074c0e78265885609920fac5110cc1000e4df80030535035e21181f501ad0d3e1c18576822703e41c1834f0d8e0d9c1e9811281bf037c4e64113822605d2367c42907120bda366c30d0be50c462538352810b021418882f28d930e24082438b8716050c1ce45958b2a0c344de8009001629cc15e46c787060d4a2c8c591139d135e1e283d309990ebe1d784d68c8f1d5411c4451878e11420c6c207033d00861008021031917360b4826486bf0ee41af85cd0bad18b616883168ba70f0c1e784cc8acf174c52444b5839e020c25a4497879a0f4c11b8440892715dc2ef44218c5a18ac00f437789be0dda1f7c42105ed0e061c0817486b714bc1b64119917e076c46440938aee236411f402d805a06442b3809281eb09ec08c835b01d7135412740978ee61eda015c02b027e025a01cc9ab007101d60bd8646809f1f2403a804f092e200a027c035009d01d63c7802d009f01d43f981e703d21e3c027882680eb0a240da81a90ef6015407a8829092601d407583ee80eb1e8401180750f1d124e24a84930fce069c40e447584fa11d42a046bd8302027c0a946bb859e197a330c3f308a1190609b864106a2198235cc1370cc313e4132465f87ee0a6a329c17106d9190609b899c89e713cc27a83da8b63002c2d8463f84220b9a31ec4890a8113fe009811087cf13fc1f3843c8c7712ec260813a8c3b09ec26a8540800b022c00245f380c217ca309c4d309c917e600687c68bdf26b40d143e192a2254c1648870874317bc1d083e08be7103415e45ef90d22184162886287df0fbc4bc44a78956129c2a044a186ae24d224fc4a1093e150227bc9e909ee10b413341ff821a043c51e40b5816a07fa267c4d1099e0f6a2bec4470af917462a98a41099e12ec27242d385a61dba15dc4090a81016e02d82ba88a70f0c1e684528ad705ac0a8410b8e0209bc38440b782c605ac04f82f90ad6043c05b4041808226fa082c42905e1015602a82888003042c00081048a8b0d1417c83a28903104c24043f1838e2872106c42704190fa61f883e8868f13ac2a2432f89be0d1a173c40d065d0a1e14382e68b8709f42e8458182420dca29ec5ef03c7078c29e4575928217cc47541e383da078c0f488b08a7b14f445981df118914f60f58612883728941cc89c08677038424585c30a6214a42fc85810a26130c1ba833b097e0374108841b0a7a14fc0d2453d824214f229fc407033914f629f853d0a5214dc20882510276101c2ba81f88b0317e4108841b034a062c20385810aca067230dc229146518562ef8374841b101c10645f98bf20692309c1e503da243a2fac5f503ca07ac42e45c38b860de22fdc5fb0c25184641e82c5108917ee2fd84828c1f04841ba44b7896e0fc401a8a4a86b303a41ac8a28852712dc4ef8292834b183c0d28869035a216a0d2c1b3034a21ba307c1b7035606c448643e987d20f8c4a043e587ca0fac1f889868c07101c0cf460186da0dd225cc49309710ef62a483bc8bf3082410d45f59072077c41b45f383ba256201fc847007e21aa2bbc4af0aed17ae29885290a2d106e18d841a893715242f542d589360b522f7c8d5129e077448e434f81f20d3a2f5c4390c1d1776481835711f9120e2a584828ba717e424045cb81e604422e3c2c711b9170e29485370b6b130c27245ad84e609b4338417782fe05dc33145ab8382285a2d4c4750b5212fc2c045a98a6214a4289833b097e11c22d3c5a704de09dc37845a78dfa09b439a45918bfa177a2c3c41d08a1160620e857d889e0f6a2bbc0ff06a501ae01b806a8aeb109c4e342b5856a018a2b7c00914d115ae086814e876314c429b83b0877708a41dd4565897e08b411f455d810e109c0eb455b880a0ae22abc0b9023a018a2a2c4bf144d106e1e8841a8a67109417a451d931a0b1c4c0451b80fa01ec0ba4501884e074a25ac08702e9) (ReplayFast.packedGroup 6 0x8e41e38586843308640e8821a8bfb135423885fc8ce71ccc33941e38e6209bc3ab411983c604622fec5fd00a914f60b4853c8ebf00dc30480a488fb124c1ba40fb846e11f411240f781ee03ea338c67108ad17f60cb80ce85e30cb417843918bfa177a07cc39101f11d7619682f6884b153c272432d884a0cb23a7c181148d1d2626b86608e370d6438c46f787861da2379c44f0cb51bbe28f85028dc7153c32d45c784f6171a36ac44708ea1abe19d84a28cf713542fa434f939e0d3c2ef4677825a1652002c0050d7229da339c6ef04de1bda229c5b508a519c61f9850b083e1152228c3d308a119ae0068a208a7b05840a7446f8a7a11ba20ac4a5082916a61da85a88353064c0d44627850a1b521bec27b06f917d620885f48843093c208842084971d240c5824a8c3300440cf45fd895e04c42fe4269882218620e3c1c704d103ee07d8046863f189c18f45ad8aa6139218fc31f0d5d108e28c84230739165604381d6875f2614379897d0b2903e607c8310863f09b43a7431d813226d2179c3af009d085e10b870885ab154428b42a381120bca04ec5c3033d026604c809d003d085e13b86e2842b13c43a641d189160c7c18e875d03a2085c10a82d50ce60a8c2d6804b09a61a0216ac491091e0c740e88217042a19c44f6866b0cfa19d433b867b0a9a05fc16a46718922038c24580dd063e0c743ae8215042e0744151868109a619c430e88e885470a8c33e46718d0609bc33843ad875a1c6a33cc10d021e007a2d6c5ad0ca919ce34182770ca90a8e0bf854d0cf219ac33982a30ced1d76070873f8e7e246c0d8887c8e7f06cc0db885e8e2b119c23484f9080906a601481a88ddb28d438a46e787120e6a0f3c91910f606d44b641e19176078448841db83ce076c463457584ea1bb229ec26b04e61b9a26dc94d11a2077448c41d1891e074216fc4db081d097e1da800f0a25046629e811903c2079c48a41e589be0dd20e8c0dd03ca1cfc16f8553063e076410a80d50916038c1ac842b03a2097c1b942df81ba0b7a192c75d06490b7e16f81e581c200fe01f81b7036215d445e81e512250b7e39f855303b2085407080e305bd1d7617f895e8eab0e7421183a284bf09ec09084df008e097c027433f833a0cfc0cd42df834a06b43a982df04be18423a9c1a50ea306b40d4819c8e9f189c334474d8aa2144a256c4ad047d1d2e22184490156171a3a4c475049d020604083168c23170c0cd44878352121a1cac39501f9171e23a804e85930b2430882cb0b8d1cee26a85b48e4f153c1ac471983520682164c8d711b60b2441d46f38b2a0d744c243af875e136c1ed46eb86f2184c1b946c7801e1012253c4a709bb03e4509447589ba13641ed43e183aa0f4c11c433d88ea003a196c429009d0b1619e832d110a0b1444442c787c20b1c3a48872858f0b1416388748cb7133c2724459883e128c22c463b8c7614bc2da464786ce18f600d839c8c77130c31cc54f0a2518de0d0861f0842011a312c52f0a4a1392311c14b028a011a30ec04b13c60e6a305c4cf00a9036e28d80a481a7036c069804687230e440b745ef84be075a2f1c1070aed17761ec820e885b080421645c380ba016402345a3865e0d42019c3ed0065045600b81148b2b17744834571810e011a1cac2f505e610a41ca40238046188a15dc0230575150601186248357008c0d543c180460f0220fc023083d14e601186c68623008c18844a38046128a1bec02306f90e060118380896b008c25a452b8046191a089c023022511d601184748073008c01c40f5804603d2112c0230449146e011851a894f008c253449f8046127a243c0230bdd01b6011806c86b3008c30e404b8046012a172c02305c90bae0118a5881f3008c07c42d98046178a153c0230b850a26011860a8507008c2d141a9804628620d3c02305b105d601182ea80ab008c2ca404f80461502023c175004715c4011402d83ce00b2011ca1f004614ac29c84e48047008c14481a900a9008e3b18023090e069c14440238f2a0404011878b008e013a0d3c7b907c60b2c1ac87c5054e069c3e882830f6518d610081f885070fb41414633802e075227fc00909fd18c61e983c708a90fd61fa8a648c5f00243c8462983e201fa15ec9bf053600241e182bc869b06cc0d8834c835b1ddc0d6462784ee09bc32d4625891a18f2304c00b0c11188e01b8a5089f3131425e83da882b041c11c4137826e13e420a442d811610b40e9443988c210e42fd4621818a007a211c4ef0a25101629b852909c90aee20282ba801f003c211457d801e15f22d4c00f0b5113ce00784f28c3f003c50d40b7801e02da2e8c00f0ba1133e00784ce83ff003c0ff4619801e27122fbc00f0c7504ee007813a8beb003c38c4471801e11c22f1c00f14a5167e0078a3085d7003c1754595801e28022b5c00f0bed121600789f082af003c0ab40ab801e02aa210c00f1375046e007811a803f003c00f43db801e0f6a0d6c029035a1f2a0b7c16d02dd037e16e80de80eb05fc03a43fd859a16521ecc00f076a28f2018c1db00610f561cc86bc87a303740fc43c984260c9a1dac18f0316188c2c28634851f05c4107428d886207e2145c4770a65095e100821a835713842718540819f1344207401d82c615aa00dc397072613bc1d140158e4e09dc375400f801e)))) (q (q (ReplayFast.packedGroup 6 0x145c25d89ed13d2028404d815105ba07fa0a8c04b064211140c4853f062e10840b5816300ca0542222c1d1034a1dbc20741678b72059a204c29b137e0f0c204443f806e03640364427819e011a077c2010349034e07780d2839f07540e783cd084e09f402a443381ba1cd2215c2470ef50fc6087804286471a8c2e6869285d3161434d402f805e0ba44f5417f82fe1afa190c32103a20c8a1f7c5a30bc5032602880c886b7172418b816b02c605c41ad8486839b073427940878422021c17c43e186f210fc1ba43bf8a7a12d429e82ea819f0d9c26e40bf876a033c05f84f884cb0efc13284b485770aec15f430f869a0c3a1a5c4e309c2107c2b581e708e614140d5425f8362220a0b7c51104bd021e043816f085617ba00dc34b00350f6624989ce87230b5c4f242f58a1a141c0b7408981120bd212cc391139d03de04380f704b20f821c5c52d14a9085e1c5821683bb0e8416381dd05910bf617e82ff12f50c96026820f0ece156a184c32506110c0647389a30602260206dc0a70296036a1c5c2730ae90cf613a8502824f1c1438186ff0e0e049c38042b9802a115a10dc0150e69062e2368602818f06642fa4015891e086c063801503e61d840c5872e8437123c00a80c70986087c13e81e683ff1be444d81b310cd031e0ff848f018d07fe1da838b03fe123422584450cb507fe0f98015047e090410f84050c4a10cc1da86f708a20cf40ff82290e3a285c0b584ff057107fe11f824106de0d440ff8a23094219ca0ffc23f0482087c1b78351080a076416183b503fe083c515821a867b08fc12083a3068a1d8c0ff8149054e16da00ac69b002a138c270833d089a12243d883d5835a127a19ec3b50e92087c223850506790056247869b076a00541c5c447089e1b8a00ac38b07aa07dc0aa81f305ae0b7400a43d587161a6c0fb81f308a201c44da83d500ca03ac34643d58c4a285a1c5c21f07360a5c16e82630e7d079e3b0866109c6138420f401583ce01c400a425f888e143c37941a984f6097a0c5c18b03510a8e4e482a285bf04bc1ea41cd88e60b7a05fc0bf03990d5e04f874e835f15240d74299831618da147c1690c8d097e2a8874a83c3153c12f41db840a076a083c10703c2136a0a9c61f02a5082e2fc80a7142208e20edc633009d031e0638220820f076c26d4105879e136422040f386ae12e2063c0f3018e060c34d810f076a07cc508823f043e082c2db8a5f079e0a643bc813d07de11dc14740c788a2060c34d80f3021a043c0f981f70716087c08280c714b904164da89b1076a1ba400f81050bce16da082c23f04521de2063c3c5136a1144394823f0aaa1bdc08789b3020a16dc06385c504a206543be85f4818f04f45038477018e091402741058452285c08381050a620fbc147c28f018d0e2e0f984510d361ca40c180f3021a043c1cd81070b6e087c1ec860f0e890a3e00881a08517273c1ba421b89421be425b420b845608b42b240f381e6060e120869a81e701c410f823f086203cc114828f07461b6436e86490ace169c0d9891881e709f411f80f303061bdc2aa821b0382082a0c1c23f01e628fc0f981830a2a0a2c14b8a0f07e20fbc0b5862c851716dc1e7820b89fe15f20c1c0f3147e060c13e850f0ec60dd42d8852b0716082c1458647008d0e2e1c587788afb06843974565889e15f4238819703e6177223ac477064d0a3e2278447076a11d40f985650afa087c2388197051e0942332c6df04ee1992374c12b011914fe4db85c90a7d03e61b3836501f100e601c814e8237043c08d8744896f220425b88668a771abc287853a8da7026c050801e8353141428584bf035105d60c9802902e904c638f826d0dd1005600a86d302620eba316c62d064d18860b58163029d14fe173819b0a7e016418b40c18182188228ac5290a291dee07b852a8e87149c3a142df85660b7a0d4c1a90af91d160a48143008d045600581148dab09ec22786d48dc31b8413b86668e5f1dec10f41ff816e07fc10f46738ce6079a250c895094206d439744a1927e1284491472f934a26041ab899a8503272c140468f841e087a255c74504de1cba131c68f04de1a72098c1070aee098c13084ab02611e060da88f48efb0bbc1934779843e1de4193477b8ece0c9a29dc52f0a6e14ec17947798ece26dc2e445e38bc6297a3bbc837036e22f217ec2fd0602265a1e0c1930052052c0a285c3078110a621489ee8783052c0a283c08df306c40db893a8c6710ac12d86330a550e5e2798396875b0eb413a82730df11dd610c848b041d15c62a883a28a2702ac2894083810615c237ec2c505920c0437e476b858a0b1c0ef83a08d8f012c233c3b508ce11a4363432d8c4a1d3208fc32d13d1031608f80c4895b12b42db441988321daa15ac3011101020603d8080818b031415a4105942e041c08242a3941e041c151477380221b3a3b8c21305cd1db6050809b04d116162c2868c8ed70fac3b581908ed307241ed45b7847e16dc1204175821a05d2204c009057d0ae60d0820e84a717cc12942af832a0862031c2af00c507360e6820e81f303e40234253865e0ae4129840904a11d9e23b80c7818e083a3b2c2010431105620a823c8a03088428082188ec7041c50b839c8a0303541074205840a1402399c47104311cc607b82368b0f041c4f4421b8a56) (q (ReplayFast.packedGroup 6 0x21144768009001a23941838a13022e0d841b1857911ba17242ac8049055a100c0cf88c28003044417d81eb0722000401b825e8003044417d81eb0722009c04b822d000200c40a2814b05122752018c0d90ade2752013c1df01b6254a000c00103d60fac08882fb0722220c01381910af617b42bc85af045a0374051807300fd00060f583eb02220bec1c88883004e06442bf85730af2160c0008989012e08b420b8139029a23fc1da896301ba18a44a98079037600c40fd895d094a040c07280e912fe0d4405283ef06ce03041e0400182220bec1c8822d03d6034c47f8053110601ec04f813912c627842bf85730001027e3df80dd02220bec1c880d311fe07ac0ec822d022e15e405180730af617b42d783eb00ff105c1d1839d09fa0dec21e82ed08f61d0203dc3eb082e01ec1d1839d09fa0dec3df81d9022e15e42bd85af0bda10f423d80dd064e028c183807305d901ee44184170296258c0f489e10af215ec2ac85ed07ce11ec04f80dd146e025c03f807b12a612bc073895c813f052c0a28097013e0cac19382c305a20c1c4ba85c9009212cc155894707f60272029c09701b2014a069c11105f60e4404b80d3045b044417f82fb13020e4447341eb82220bec0f58924844f0e642bb40e781ce125411341eb82220bfc1c888bc82230444470843105fa0a74480811111c210c417e892f03d608b44c88a5b111e0b5c532865f064226fc1b983c313320c1c004836106c6045c4c585c90af201242ac82ad0806067c4a4422d85ae000a0e3c48b0655044606e88171326014c088888e80a70b740294111836224ba078c2a50746143428382e3009d034e0a6811101e2034c3bf40db81ba18a2052c14b019e188a03dc0a501b601ec067418d80b2063209ac135038d06be0be81ae841b09ec2fe4153876a054a0f9c20d03e5085607081a483e707cc10c420d81c203ba0fbc6930d861cec35141f5883a11e203ac17d09d201d20e6c54b0a8e1d620e2c2d1061a0c820e1c1f70865066601b82d280d711ac172405d87620d0418b852f0ca5016e0e682f280a701ac3c4805100a6188a014c193005215bc02c805d0c450136026876700b60c920c4c7750441049627382230249042e085870904d61c82085c4fd04ea042a0b9c5d3148505b602382670856013a0aec5d305c211020abc22d020905462a78422828f08fc01e814d0b9500ce1ae803282830b442f9413d85a21b3209dc4d5084904363ae80170621033602781ab149a055a043c2d107b1019619782e70b21003e00780cd0d1900e6316832a801f033434d80cd01260ed42a784d509ca130425d803909e213b428380ab010e065c007811500ca10840508150810f13543b689b50e8d003e0438a2d001e087a01cc54f09aa139425d84c1012609ec06683b5009e167c238813b00720834508810d01d60b840098602821b090c0fc80a10136108201cc4d504f61db43a3816902c205c401c81a4819b033411e810d07320334049863b0d4a29d4120850d0a0e0dd423e832f09be0b9c2d4804e821b0334049870f141a18ec086855113da08f42bb83e0821b033411e8a2d0126146425f801d0e1e05542f58a0d0c76043407f83e0821b02841da809b003e07c40c4821f1422065411c40cd81260ed408680cd071604f404d8175028e050416c81a4827b024c0668519141a26d426384bf021a043c31d813d05be0f941f0413d812607e42f58a0d076a04f410f81c30402071400f83db081e0ac415b8328827b024c4da838b0bd628342a889ed06220f82066c1490286043c049863b019a0d1c109841b04e206940c987710052185430840cd812618ec1bc82dd012618ec1bc813d012618ec0a6837905a203340ae81f8819b033410f413d8292050c1cc80930c760844168837507b229d430881a4812704f4049860c827b1134049832b01260ed40b98093076a060404f813d02da043c190833b016e111c35e815313660c5c03081a482db024c2268447089e0ed40cc86bd02da0c8434d834b0dc5066604983b502e705bc1bc413d812611342238a2d03ea143c3754093889a111c1da8015012628b40fa816f0305024e00a80e1002a027c0c08447089e084404985110a1614144da88e90a46092c3a940938126143c0ff4093876a113c22386e3002a0b7c04f8181042a043408780b706760c6c0f9813d012608fc50886e9003e06642e385b70ef612a40b983e083330ed405584ad056206642ab4215876a113c22386e30d35021e1fa808707ee2992043c29d08020e440fc86210a32057404383170429021e1c8853d03f201544f38401059a0a6c4df83c5078e002c006835307c2153c31c808709e20cac10981d6842b0b5c19040cd8b920f2203ac075019906260f8868e80ab149c391400f8916003a011c06f0349003e1da821300460f0c1e283f9001e0154278837504e206941738591033901561da802307f20f0c1e2800f0aa206b402781e50aa2084c22240238aa2015401183d50995008e02a8551042607441da85190a2608543a683cd0a5e14d4196814b028a008c29a81a5031218442c88374865b084c0e881f903ae004400b82250c1206940cd824f022a14f202ac32d0aa2084c02a85070e4e11163a8828384e2069202ac21307162834141804b00aa05460aa81f9022a075a02ac551141a0ed41c580550506) (ReplayFast.packedGroup 6 0xb441b940778a5e134c141406d809e13cc125401d818a0c82006c049094a00341e284c7003a08dc00b800f03aa17e400fc1190d010076508800d098e0124252800f06ea086410081a5065e19ac11a400d809212940c780770aa2167c00e801f0a0e0034508800f0432072c034c1ed06e9003625280770aa2007400f818f0b3e141c027806d001a08e42a88507009e137c0248374801b00340098069034901b6122840b0342004c088401f9406148c0aa401d80ee1544024801f141a0b5450185230e1e00740368a5f147e005c00781db031226dc300406d803e01dc2a88a030a461c3c252818f141a009c028c251001e031a00fc4a5031e01dc2cf85510092141c0a584cb009e01b4123822b048a099407381a500a200dc00f406d829605142a881eb034a00dc0368629041605b4109809b0632032203bc00f044101ce049848f0442070c288809303e601240838680809313040248505076a01cc22184cf032101ce02483b50a0a1304261854f019a0124260809307fd017e1da8470809312ec26084c30a9e0ed402f84f114221384066800f0d8e11c41028095043a04540c0804880bf153c26184c1097601cc02f81550a0e003c1da87330199017e03b800f00e6153c4f683b50982130c08a81cf0232020c26181150a9e164c12580fd00bd020e03984c1076a01dc00784c3022a073c08c854f13da12ec283804f0bee11c40934077801e148c2a789ed076a1304261852f0a6e134c2678a0d09aa050c0a48233022605c40558085085d01ce00780dd00a6088202fc71709861c0a02dc6250449014e029850704e207fa029c4c1076a12ec2cf8164809706740d240438a0a014a01ec52f03a217e405383c308fe06ec02580d70bba083c01e801c807f03640cc403186360c6415c402f8282177a016c1ed00b60e242798385081a177c13e40198d1a03ac34d400581c206040e880dd000a00640078211034a07840ce812b025e0f34016833f0d461bdc17b830e805b001400c8211034a06741e1819b001206040f080dd001e074418d89f30d461bdc2de830e80330694002818103a21a34352801901aa00bc19c82eb005900be2058452805b001400c86a50d1a074422b8631098616da00cc00501ba00c43374005805a1a6c26a80190422003c0d280dd0302035407a80050302074404e844102d204b424b808304be11440fc400581ba069400c800f042200b434980d5030207441e183cd0dee07e433b814f074e011c1878243000900b60d280190422003c0e8802d0dee060404e81e70482050c0ff402d81ba00640fc821102ae0ed405b800f034a00fc016812d0b2a010c1e284d5099100b60c080dd034a00640078211076a02dc0fc803f09621cfc17381d9019604e40de809d05f219e41e183a7020201cc1dd808b07be0c3c01683a1005d00b60d881b3005a2112017c1d1039a12ac0f1817f06be0a4c0178776808708440b4812d0aba093c291807702a900fe120823f048609ac0ff4019834a03741da818103a2086412b80d5041206540cb804306360b5c02f83f10c3e06ac02382a7011a0924069803f0d020fa400c8165047d034e101823e80bf074434d866d09aa00fc22b82030849010e1da81a50432065c0ca80d3057e060406e80d503a2095c36686e901be017c0c1804307e209ac083866c8307034c0d28219032e065415f836901ba074412b829d0d760a942128182854b0da40e88457007e1a0403d81fe81a703540c0837307b2177c1a4812f01a50a664468899112e214c420802b10f106b624581ac829f07c433b814e80db00dc0a2806c80c7065403141eb837a07aa0d6c111047903c60d680f0804f06b40134053835a014a0b6c1ad02d9016e0d6805a80d706b403540cd835a0332144c1ad087d04360d6810c809306b40244283835a0aea13ec1ad06b509ee0d6834a81ef06b407b40cf835a033a04ec1ad0139079e0d681e683b706b40ed40f9835a03e208dc1ad023509e60d6853a84d706b43a2411f835a047a132c1ad0c45097e0d68730849706b43ae40fb835a03ea117c1ad0d5d08b60d682f0844b06b438d4203835a19c20f6c1ad05e507ae0d6871883c306b430841c5835a182a0dec1ad0b8506ee0d68458835706b414c4191835a15020b2c1ad035505360d68538822f06b42514113835a0e02088c1ad0a55040e0d6811281d306b411240e7835a146a036c1ad00d903960d681bc81bf06b4242404f835a013a023c1ad008d036e0d684a681a706b42134083835a020c0eb40c7832e0862060c40b018d02ae0d6816b04060992052c00d045e1082022c0450af1028e34e82770cb1027e2c381f8812f11b423a407f835a14440f3407b86c6071403c8625084a0d0a03cc2d106e60b4419083150626071435d836306d60da415980770c7a0de42718079008e188c1d281ab076a0cac283861d07360e5c27a83f307d201fc085807b06120464376407f8ee20a0a03dc1d50b42037c0d2407986f218f413e827b02ca09e429a83430a22003c53381e113fa10bc16d8383022a053a03bc2f50689014e1f9859f035500ae17f81ed082e01dc50285f10055012631083be806300fc3b281a4804f0f6c055841f0a2d000608882ff03d6000401381e911a5009e08882fb05fe000446d81eb004e0a74455402785ae299452d865f137e000c19083c3078e))) (q (q (ReplayFast.packedGroup 6 0x1b451a406f8d4e09bc34f403d8c7e0692005c4c3004e16d2004c25302420964023400385ae03840018009007a0dca004c1a504220cfa001c37300060c8405e806f0b9211dc4df829b0012002c1e183c505ee03840d280e3040206844e785df071e0a9a037c03d0cbe07441bc89bf05361014004800b07860f140e981a30a0100f632f8003064202f44e781210bbe03fc257837906a6101418b838f0079017618081b700dd0086010800d07350086135837306d6008402e82ef076a0dcc08d826b02421a3203ac0fd0d2500c60188769046d01b60e8867f04e61bea034c0b300e901461c88154809711bc278821680770cac014c04900510056012801480230024008819504d100c61e9823103ad00be10d802581c20744012807f03fd0096012821100760dbc01881d100d21bdc0fa8215033a067c01780b90aaa038c036403b81c200940e880690dee00ec108804a8077009410a80e10062074403486f706ea189426a82110882067c1a8801100760142018c03100d30094223844f00d2153c272840509a20ed40e24069804a024c0bb81d10862084436e86d90e261a22012c1d108ae009407081fe80ab0cec03440278e86009c02a40738a0e0e7a022c4630b1e17a40fe8045090501be42182b51139005e00b80a480c705ac031405b82e2016a00dc133003501b607c80da80c7057c07b405b82c2033a02cc6ef0bf500de0908062803b07dc36286bf003a166c32e401d83ee1b1401b82750cea016413786ab03821a1c0bf86bf003a1b041db81af000a191202cc00503ee1b1402c826f0d261aac096826104521a8a02cc64505521afa01bca350d7d007600e86bf03a219140bd81f70d8a181c51a85d504ea09bc2c686750d56084c19186870632064c01b401d8d8607440e3806f0c56154c0fb86930d4613541ac85ad098a00740ff4051868607fa022c1b90519010e236846908d61864299403d81c60392015c3d707961152013c3b50a2200ac01386d50079009e284850f004a1444015822f0676185c0e8802703e60ed435286a10c2605bc268866f043202ec026820f034e068405481dc807b010c08b802503a200f41bb40438a22101419d869a804b07cc284851105a20c6c3b18043004a04ec01581d10c6216da012c1d1004e05dc1ba802509be08bc2c840258dba009423086ca80870ed4021816f06e9010e2278447076a0dbc13c869a80830d64337403d88ae1354101813a805700f434d40258e561cb4340849b0db9000e167802b004a296c0018617126e267c0da889680570b3c1b18408804b0b3c52782cf05360f0c4df8009057e0d8c020800313ca1aec0158025134206d444c40258d760b3c4f2800300820a6c1e189bf00120afc1b1802b057a0c1c01288cf07fa27640228966804b1aec16789e50006010414d83c3137e002415f8363005600941d9857b0bda15fc2b485790b5e07a41ee82bd08620ff418982990086105c08483e711c611ec1958545001a03c2021c1b5132100ae45c893911e6245c1fe802b125900fe0ef8418801b00340248029004d00f609d868c80530ed4212802900a9009e00780050441003600683990d4a0de40438374801b1a6c01f83b50d4a003c021821904421544236804f09d600f428c800d098e09340cb8026807b010c2a8846d009e06a40288197007a26d2021ca0d00e61d0a01fc69b0d4a003c021807300b200fc1178245047d00fe1da818102521d0c01f809902aa043c0a9405983a2003c021833b03e61402021c6a505161a940078043044e016402d824307c10186283850d009d016e352832f06e901660f286a480870ed40c081290a32283424c804304a2093c2918155055e0262021c3b5023a0c7201fc00900220abc1344037816a1ada016c38d021900a62e8844308920f3c02186e2804710dc19e402186ce0dca00ec321073613d401683728027007410980130aa607443d681a5006e014c2e98022803b0e440e8875f0c5e06940c5848f0aa600a4270805303a21d7c0d2862f0042004c00e89e3023e187401f401d82161cfa009c05b03a2004c1da87150052138400e80a7043201643b284c50aa617e431783210102172433c806d0496065c20a405b83a2004c3af83b50e2a00a40b280a70432007402c82070bf218bc1b7805b032e048c13281fe80b7131402983b509e60e6c0ff4059876a1c540d280bf13a500a60e8862f0aa6016c3af81a48027084c0e88059034a004c011c029033d004e011848b0426154c02c81a5006e123c009816508520dbc25e863b00c2004400b807d013616c40cd8a130c7a0e4c11e822909f501861098059034a123c31d81d100c201de1d181fe80c30284060819b005300a40ff405983a21eb2011c1d10632004c0114057832a19ea009c4910426004c01bc4e50c4a13543a8401380a6084c00e849109160744190808100ae004c11e81751305004e0e8848b0922007410980530642015c11d801309aa00da009c1f10922123c0ce819b0a7e0f34009809f035900de0e8848b0922007410980530642015c11d84c501020ed4232822b006e0c5c0b5816300b20a24369831f0e7d00de027806d0d9e030401b81fe80af05cc26b818d033a067c18b84d50882004c014856f13d20534140403f8d26059c336401d85a200fc2a9801d00ee139403c81fe803b018402b82d1003a) (ReplayFast.packedGroup 6 0xb02000c001001d006600080388027000434c400580020012006c00100350026000800c80071b74000c01d0012000c2478013000206c44a04013836e002613880030026123c1a68013091e012443540038012006401f8319000600f200cc02d0ae20062016c03f063218340ff4019807e002418c865f0061002601f83190c1a069402084910032010c109802d001200d41d1834f003e0dc2016c03f063211ac0208013000600bc1718373136a00b41b64043891e0b1400982c9034a086421681fb058e0eac1d04019807e0c6400c4041861a00fe19082d7007e0b74190403f9392004c24781f9007e1a0401f89c90082011c009848f03f219d2020c03f034a010c2a989c90026123c36481f90081006600c86a0808f004c247805c80830104340403f8026123c08c89c906320764216860d034900d63a887730335004e1388013006a0c6404780210db2153402386ca806b00d41c881a5091e086410086b30d021dac01a8391034a08641038201007e123c026813d136e0484132868102ce1b0a01fc7bf006b0e44109808f006a1acc18c80210db215342a1856c806b123c0d2877107420b140f882c708f606c40d98883006a00fc14886d0809320dc17f88648007000c19086e7005d00f614e8050803f007c01586250c71007e02984c30092007c006403b87da03ca01bc0c3006d00c60158754805f0c64035402b891e00bc006401f80620e8c27080610056119c00f403189c60b4402780310076133401e83d4807712ec01d868c806301c416e804b00621a5c342854d146a02c409f8658809f130434b80a31469012e42a87811209003e10480048007000c0074047800601a2022c3b50da500f600180968073000c01c403b876a0832018c0030c8500ae1da85f68053000c327402780061942012c0030c99008e001864a8043000c324401f80060c9a00dc0030441006635880190d6600a426a85b50d8e04c451a40198d6a1a4451a837304de0ea4354400f80760de2006c0030655002e047804480131cf428e82cb0de9001610f8003804e007c10880e301aa037400d800b00061a3434980f509aa003418d836f0d2a003c2718021092e00641a8800501fa022401140058012001200cc027003e002c3468211001e138c00486930006003434a831b01ba006c00c810502d2016c0118005800a0e8a011c395022a0eba010c00f0a4a000c006831b003e002c349868d04220374004801b0042006435c8105026a05a402d839b0729008600f800f135e009c2718529001a0b44005868d09aa104407180d501ea084400d800307f20f44018837d081d003e00680270636007c005868d09aa038c06a80f50422002400d81d109ca05742e984d7088211e41ac825b07a10036013801f00161a3407180d501ea0844011800d080a1b941ac800f04ba03a2006c00301ba006c00f800b0d26003407e8321004e1a3426a80e301aa03d41088009074600841ab815c8047000c06e801b00161a4c00680fd0642009c34684d50a521cdc03d8372801b002c190868d01c6035406e801b00060384186800d02061c32007c00b0d1a038c06a8581008d003634886fd0d250026005869b001a12ec260802300be14dc2a7801f001e006c00581d101aa038c346841101ea17dc004836f004a03ec2f582a30c820e72012c68d0a6e110420382e88047003425d854f003e003c00d800b0006037406a80e309c2013c27784f100e6097c34689cf06e60c6c1168074801b006c0068151004d007e01280230036002c0068027003e012c31c402580161a5c011802700160124012402780161a6a012c66d1472196200fca350d2d002600483728037007c00d81f3004a002c0e884570e9208443128373004e1a34032825904cd009e0e8801f08ae038401e401f803600940e8854f0642007c015802503a209ec375401f8a9e111c22783b504f6196a00dc02506f1002e02c800b00360094533401b81ba0164005801b14ce0c6c01389c90986007a013c027047a0ed402c800b0986006c1ba81d1000a000c02a86810d4a1b0c03e816680ab130c1ba84c70676141c286839d00aa013c1e6842f09be0d9403183968037009c02c800b097e130c263833b000a0ed45338375063608f41e889c900da141c286839d00aa013c00d81c909be08e2036c0590016299c18d83d11392130c00186c301ba03f2013c059001608ec2618375139e1a92005c05903a20904013800b00da009428c814706ea1a0408c86a500fb095c197406d80b2002c1bc402780da0de407180d501ba01b402c8027000a009418d851903f227241ce8375051e011c1c383e080db002c02cc0230422001402c806d0dc228d2036c059000a01b4345859b0cad01b6036800502ee0164011800308c6007419885b3077a28d4353843108260c7c26a81570752005c1dd86f10d6a04dc1aa816901ba0c6c1d1839480db016400281d10cca28d202cc6db00da00140bb807d0cc609dc02c407d80da10d400e406d83a21b5a011c1d100da1b5c036800500fa0eb40bb81d10876152c13f85fb0b3a147c2f48481004501f6036800503a20c6c0bb867d075a01f421d805880fb1d6c21c875680db01b403c807c80db00140368669000a05dc03e854d077217842cc82a080fb1a0c002859b0ca9008e38580230e7101b60e8867f00da01e613a8a3480db)) (q (ReplayFast.packedGroup 4 0x4439f801f00ee026c05080130032001403740038006001a002c00b0009004e0028057000d00461038004800709c400280ef0006199c352873f04da1b8430d86ac801704b414b84f680070de400383750006008416e86d91492176c22d86a5139e08ac197801b0d020084001802b0016003c02280370d11003e31a8004800f001c336869b0026003c34b802b003e005c0128027146a09bc0088028802f003c34286970552004c00f802b04c600462d581c10d1a14bc00b8011008a07e2009c6970026008c154869b003e028a009c69b003e1a5c0bc8013076e17842cc8139003a028c154401d853e009a003c013005a0c2c003801d005a1c92003c697003a001c013802d803e1a6a003c54902fa29243888567012203442ec85d50bae17844fb85210a3e118422f845d0ada165c2e7858b0b8205640ad80ad015e019c1818305050a0b2c1f18031005e0dfc17686270b7e1584016856304460494003849c805f0a1401782ed0c4e16bc2b085a50ac60cdc14a4031830a061c0f7402f850e169414a83350666157a003c3e305960a14017802d036a07bc0c38255000e00c417685bb0b5e17942d2803b006603b2018c37f050e17fc01d402f8b7e1814176803b06fd00b62c481bf036a07ba00ec0790d2d006e0ec800c801f07ec002400b8016) (ReplayFast.packedGroup 0 0x3400482dd002a000c0d2800f0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15260 : (runProg 6 (evenMask 217) (s15260,get4 s15260 0) p15260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h28 h32 h44 h46 h76 h82 h84 h88 h94 h96 h102 h104 h106 h108 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u32 (R u28 (R u20 Z1399 20) 28) 32)
  have u26 := (R u32 (R u28 (R u20 Z1405 20) 28) 32)
  have u12 := (R u32 (R u28 (R u20 Z1411 20) 28) 32)
  have u60 := (R u32 (R u28 (R u20 Z1412 20) 28) 32)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s15260 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6548,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u88 Z1156 88),(R u49 Z2598 49),Z3847⟩,⟨⟨(R u65 Z227 65),(R Z6844 u46 46),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z2882 u24 24) u40 40),(R (R (R Z4950 u12 12) u60 60) u76 76)⟩,⟨⟨Z459,(R Z7149 u116 116),Z459,Z459⟩,Z1943,(R Z3198 u46 46),(R Z5328 u26 26)⟩,⟨⟨(R u79 Z786 79),(R (R Z7763 u46 46) u116 116),(R u79 Z786 79),(R u79 Z786 79)⟩,(R Z2319 u46 46),Z3496,Z6024⟩⟩,⟨⟨⟨Z35,(R Z6664 u116 116),Z35,Z35⟩,(R (R u88 (R Z1234 u84 84) 88) u96 96),(R u113 Z2732 113),(R (R (R Z4068 u12 12) u26 26) u76 76)⟩,⟨⟨Z290,(R Z6881 u116 116),Z290,Z290⟩,(R (R Z1763 u102 102) u106 106),(R u113 Z2943 113),(R (R (R Z4981 u12 12) u27 27) u76 76)⟩,⟨⟨(R u79 Z557 79),(R Z7249 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R u63 Z3241 63),(R Z5531 u26 26)⟩,⟨⟨(R Z967 u84 84),(R Z7841 u116 116),(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R Z2399 u102 102) u106 106),Z3619,(R Z6156 u46 46)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6725,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1340 u82 82) u92 92) u94 94),Z2778,(R Z4601 u102 102)⟩,⟨⟨(R u79 Z341 79),(R Z6916 u82 82),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1817,Z3002,(R (R (R Z5026 u12 12) u76 76) u102 102)⟩,⟨⟨Z702,(R (R Z7290 u82 82) u116 116),Z702,Z702⟩,Z2105,(R u127 Z3263 127),(R (R Z5796 u102 102) u106 106)⟩,⟨Z1051,(R u49 Z2524 49),Z3672,(R Z6204 u82 82)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6754 u82 82),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1494 u94 94),(R u63 Z2814 63),(R (R Z4916 u12 12) u76 76)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z7013 u116 116),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,Z1873,(R u108 Z3100 108),(R (R (R Z5056 u12 12) u60 60) u76 76)⟩,⟨⟨(R u79 Z743 79),(R (R Z7693 u46 46) u94 94),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2189,Z3326,(R Z5962 u82 82)⟩,⟨Z1084,(R u49 Z2543 49),Z3764,(R Z6338 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6568,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u88 Z1162 88),(R u113 Z2634 113),Z3861⟩,⟨⟨(R u65 Z238 65),Z6854,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u113 (R u65 Z1695 65) 113),(R u88 Z2889 88),(R (R (R Z4964 u12 12) u60 60) u76 76)⟩,⟨⟨(R Z484 u26 26),(R Z7170 u116 116),(R Z484 u26 26),(R Z484 u26 26)⟩,(R Z2001 u40 40),Z3211,(R Z5339 u26 26)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7767 u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2329,Z3525,(R Z6034 u82 82)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6700 u46 46),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1262,(R u113 Z2743 113),(R (R Z4084 u12 12) u76 76)⟩,⟨⟨(R Z298 u102 102),(R Z6890 u94 94),(R Z298 u102 102),(R Z298 u102 102)⟩,Z1783,(R u113 Z2953 113),(R (R Z4992 u12 12) u76 76)⟩,⟨⟨(R u79 Z645 79),(R (R Z7262 u82 82) u116 116),(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R u104 Z2081 104) u112 112),(R u127 Z3250 127),(R (R Z5589 u27 27) u102 102)⟩,⟨(R u20 Z974 20),(R u63 (R u15 Z2417 15) 63),Z3637,(R Z6170 u82 82)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6730,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1387,Z2790,(R (R (R Z4749 u12 12) u60 60) u76 76)⟩,⟨⟨Z349,Z6944,Z349,Z349⟩,Z1828,(R Z3012 u106 106),(R (R Z5030 u12 12) u76 76)⟩,⟨⟨Z710,(R Z7374 u116 116),Z710,Z710⟩,Z2121,(R u63 Z3272 63),(R (R Z5803 u102 102) u112 112)⟩,⟨Z1058,(R u113 Z2528 113),Z3703,(R (R Z6220 u46 46) u82 82)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z6761 u82 82) u116 116),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1499,(R u127 Z2837 127),(R (R Z4920 u12 12) u76 76)⟩,⟨⟨(R u1 Z415 1),(R Z7032 u46 46),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1894,(R u63 Z3140 63),(R Z5105 u26 26)⟩,⟨⟨(R u79 Z747 79),(R (R Z7708 u46 46) u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u108 Z2223 108),Z3378,Z5978⟩,⟨Z1094,(R u49 Z2547 49),Z3773,(R Z6438 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6596,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u88 Z1211 88),Z2653,Z3878⟩,⟨⟨Z263,Z6861,Z263,Z263⟩,Z1723,(R u104 (R u88 Z2905 88) 104),(R (R (R Z4969 u12 12) u26 26) u76 76)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z7198 u46 46) u82 82),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R u104 Z2007 104),Z3220,(R Z5384 u102 102)⟩,⟨⟨(R Z889 u26 26),(R Z7805 u116 116),(R Z889 u26 26),(R Z889 u26 26)⟩,Z2340,Z3553,(R Z6090 u116 116)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6708 u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1274,Z2753,(R (R (R Z4108 u12 12) u76 76) u112 112)⟩,⟨⟨(R u15 Z308 15),(R Z6902 u82 82),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1801,Z2965,(R (R (R Z5017 u12 12) u76 76) u112 112)⟩,⟨⟨(R u79 Z656 79),(R Z7270 u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2086,(R u127 Z3254 127),(R (R Z5676 u102 102) u112 112)⟩,⟨(R u28 (R u20 Z984 20) 28),(R u127 (R u79 Z2447 79) 127),Z3644,(R Z6182 u82 82)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6737 u94 94),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1392 u92 92),(R Z2800 u102 102),(R Z4825 u26 26)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z6988 u46 46) u94 94),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,(R u108 (R u104 Z1849 104) 108),(R u127 Z3049 127),(R (R (R (R Z5040 u12 12) u60 60) u76 76) u106 106)⟩,⟨⟨(R Z720 u94 94),Z7444,(R Z720 u94 94),(R Z720 u94 94)⟩,(R Z2133 u106 106),(R u127 Z3292 127),(R Z5808 u102 102)⟩,⟨Z1071,(R u113 Z2532 113),Z3735,(R Z6232 u82 82)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z6783,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,Z1510,(R u127 Z2847 127),(R (R Z4940 u12 12) u76 76)⟩,⟨⟨(R u65 Z437 65),(R Z7045 u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1918 u102 102),(R u127 Z3154 127),(R Z5136 u60 60)⟩,⟨⟨(R u79 Z751 79),(R (R Z7731 u94 94) u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R u108 (R Z2289 u106 106) 108) u112 112),Z3417,Z5996⟩,⟨(R u88 Z1105 88),(R u49 Z2551 49),Z3817,(R Z6512 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6620 u116 116),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R u88 (R Z1229 u84 84) 88) u96 96),(R u49 Z2707 49),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z275,Z6873,Z275,Z275⟩,Z1754,(R u49 Z2929 49),(R (R (R Z4976 u12 12) u26 26) u76 76)⟩,⟨⟨(R u79 Z550 79),(R (R (R Z7244 u46 46) u82 82) u94 94),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u104 Z2062 104),(R Z3228 u94 94),(R Z5412 u112 112)⟩,⟨⟨Z963,(R Z7816 u116 116),Z963,Z963⟩,Z2384,Z3613,Z6112⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6716,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1287,Z2769,(R (R Z4120 u12 12) u76 76)⟩,⟨⟨(R u79 Z331 79),(R Z6911 u82 82),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1812,(R Z2990 u26 26),(R (R (R (R Z5022 u12 12) u76 76) u102 102) u106 106)⟩,⟨⟨Z671,(R Z7282 u82 82),Z671,Z671⟩,Z2095,(R u127 Z3258 127),(R Z5785 u112 112)⟩,⟨Z1023,(R (R Z2479 u40 40) u44 44),Z3661,(R Z6196 u82 82)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6747,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1490,(R Z2804 u102 102),(R (R (R Z4907 u12 12) u26 26) u76 76)⟩,⟨⟨(R u104 Z392 104),(R Z6997 u46 46),(R u104 Z392 104),(R u104 Z392 104)⟩,(R u104 Z1857 104),(R u127 Z3057 127),(R (R (R (R Z5052 u12 12) u60 60) u76 76) u112 112)⟩,⟨⟨(R u15 Z732 15),(R Z7486 u116 116),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2145,Z3318,(R Z5815 u102 102)⟩,⟨Z1076,(R u113 Z2537 113),Z3760,Z6288⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6833 u94 94),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u127 (R u79 Z1595 79) 127),Z2855,(R (R Z4946 u12 12) u76 76)⟩,⟨⟨(R u65 Z447 65),(R Z7051 u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1923,(R u127 Z3166 127),(R Z5189 u112 112)⟩,⟨⟨(R u15 Z762 15),(R Z7744 u46 46),(R u15 Z762 15),(R u15 Z762 15)⟩,(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u112 112),Z3488,(R Z6014 u46 46)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z2593 u82 82) u116 116),Z3831,(R Z6528 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6556 u46 46),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u88 Z1158 88),(R u49 Z2610 49),Z3848⟩,⟨⟨(R u65 Z232 65),(R Z6845 u116 116),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2883 u24 24) u40 40),(R (R Z4951 u12 12) u76 76)⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z7159 u46 46),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,(R (R Z1948 u40 40) u46 46),(R Z3201 u46 46),(R (R Z5331 u26 26) u102 102)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z7764 u46 46),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,Z2326,Z3517,Z6026⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6668,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1254,(R u113 Z2733 113),(R (R (R Z4070 u12 12) u27 27) u76 76)⟩,⟨⟨(R Z295 u102 102),(R Z6882 u116 116),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1770,(R u113 Z2946 113),(R (R (R (R Z4982 u12 12) u27 27) u76 76) u102 102)⟩,⟨⟨(R Z562 u76 76),(R (R Z7253 u46 46) u82 82),(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R u63 (R Z3247 u31 31) 63),(R (R Z5554 u26 26) u102 102)⟩,⟨⟨Z969,(R (R Z7849 u46 46) u116 116),Z969,Z969⟩,(R (R (R Z2400 u102 102) u106 106) u112 112),Z3620,(R Z6158 u116 116)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z6727 u46 46),(R Z87 u82 82),(R Z87 u82 82)⟩,Z1381,Z2781,(R (R (R Z4737 u12 12) u26 26) u76 76)⟩,⟨⟨(R u79 Z343 79),(R Z6929 u116 116),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1818,Z3004,(R (R (R (R Z5027 u12 12) u60 60) u76 76) u102 102)⟩,⟨⟨Z704,(R (R Z7291 u82 82) u116 116),Z704,Z704⟩,Z2107,(R u63 Z3266 63),(R (R Z5797 u102 102) u106 106)⟩,⟨Z1052,(R u113 Z2525 113),Z3682,(R Z6210 u82 82)⟩⟩,⟨⟨⟨Z139,(R Z6755 u82 82),Z139,Z139⟩,(R Z1495 u94 94),(R u63 Z2815 63),(R (R (R Z4917 u12 12) u76 76) u112 112)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z7023 u46 46),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,Z1879,(R u108 Z3109 108),(R Z5074 u26 26)⟩,⟨⟨(R u79 Z744 79),(R (R Z7694 u94 94) u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u108 Z2217 108),Z3327,(R Z5964 u82 82)⟩,⟨Z1085,(R u49 Z2544 49),Z3765,Z6344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6588 u46 46),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u88 Z1165 88),(R u113 Z2635 113),Z3866⟩,⟨⟨(R u65 Z239 65),Z6855,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u113 (R u65 Z1701 65) 113),(R u104 (R u88 Z2895 88) 104),(R (R Z4965 u12 12) u76 76)⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z7171 u116 116),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,(R Z2002 u40 40),Z3214,(R Z5378 u112 112)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7773 u116 116),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2330,Z3528,(R Z6036 u82 82)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6702 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1264,(R u113 Z2744 113),(R (R (R Z4086 u12 12) u76 76) u102 102)⟩,⟨⟨(R Z299 u102 102),(R Z6898 u116 116),(R Z299 u102 102),(R Z299 u102 102)⟩,Z1788,(R u113 Z2955 113),(R (R (R Z4993 u12 12) u76 76) u102 102)⟩,⟨⟨(R u79 Z646 79),(R Z7264 u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R u127 Z3251 127),(R (R (R Z5623 u27 27) u60 60) u102 102)⟩,⟨(R u28 (R u20 Z978 20) 28),(R u63 (R u15 Z2421 15) 63),Z3639,(R Z6172 u82 82)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6731 u82 82),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1388 u92 92),Z2792,(R Z4754 u26 26)⟩,⟨⟨Z353,(R Z6982 u94 94),Z353,Z353⟩,Z1834,(R Z3015 u106 106),(R (R (R Z5034 u12 12) u60 60) u76 76)⟩,⟨⟨Z712,(R Z7396 u116 116),Z712,Z712⟩,Z2122,(R u63 (R u32 Z3273 32) 63),(R Z5804 u102 102)⟩,⟨Z1064,(R u113 Z2529 113),Z3706,(R (R Z6222 u82 82) u116 116)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z6762 u82 82),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u32 Z1502 32),(R u127 Z2840 127),(R (R Z4937 u12 12) u76 76)⟩,⟨⟨(R u1 Z426 1),(R Z7034 u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1896,(R u127 Z3151 127),(R (R Z5108 u26 26) u106 106)⟩,⟨⟨(R u79 Z748 79),(R Z7710 u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u108 Z2224 108),Z3380,Z5990⟩,⟨Z1095,(R u49 Z2548 49),Z3810,Z6444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6608,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u88 Z1212 88),(R u20 Z2666 20),Z3880⟩,⟨⟨Z268,Z6862,Z268,Z268⟩,Z1735,(R u49 Z2920 49),(R (R (R (R Z4970 u12 12) u26 26) u76 76) u102 102)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z7199 u82 82) u116 116),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R u104 Z2009 104),(R Z3225 u94 94),(R Z5385 u102 102)⟩,⟨⟨Z917,(R (R Z7812 u46 46) u116 116),Z917,Z917⟩,Z2343,Z3557,(R Z6092 u116 116)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6712,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1283,Z2761,(R (R Z4112 u12 12) u76 76)⟩,⟨⟨(R u15 Z309 15),(R (R Z6906 u82 82) u94 94),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1808,(R Z2986 u60 60),(R (R (R Z5019 u12 12) u60 60) u76 76)⟩,⟨⟨(R u79 Z657 79),(R Z7271 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2089,(R u127 Z3255 127),(R Z5692 u106 106)⟩,⟨(R u28 (R u20 Z985 20) 28),(R (R (R Z2475 u40 40) u44 44) u46 46),Z3647,(R Z6184 u82 82)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6742,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1447,Z2801,(R Z4870 u102 102)⟩,⟨⟨(R u88 Z382 88),(R (R Z6989 u94 94) u116 116),(R u88 Z382 88),(R u88 Z382 88)⟩,(R u104 Z1851 104),(R u127 Z3050 127),(R (R Z5042 u12 12) u76 76)⟩,⟨⟨(R Z721 u94 94),(R Z7450 u116 116),(R Z721 u94 94),(R Z721 u94 94)⟩,(R Z2134 u106 106),(R u127 Z3295 127),(R Z5810 u102 102)⟩,⟨Z1072,(R u113 Z2534 113),Z3756,Z6256⟩⟩,⟨⟨⟨Z194,Z6784,Z194,Z194⟩,(R u32 Z1514 32),(R u127 Z2849 127),(R (R Z4942 u12 12) u76 76)⟩,⟨⟨(R u65 Z440 65),(R Z7047 u82 82),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1919 u102 102),(R u127 Z3162 127),(R Z5159 u102 102)⟩,⟨⟨(R u79 Z752 79),(R Z7737 u46 46),(R u79 Z752 79),(R u79 Z752 79)⟩,(R (R u108 (R (R Z2290 u76 76) u106 106) 108) u112 112),Z3418,Z5998⟩,⟨(R u88 Z1106 88),(R u113 Z2572 113),Z3823,(R (R Z6520 u46 46) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6628,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R u88 (R Z1230 u84 84) 88) u96 96),(R u49 Z2719 49),(R (R Z4058 u12 12) u76 76)⟩,⟨⟨Z281,(R (R Z6878 u46 46) u116 116),Z281,Z281⟩,(R (R Z1759 u102 102) u106 106),(R u49 Z2932 49),(R (R (R (R Z4977 u12 12) u26 26) u60 60) u76 76)⟩,⟨⟨(R u79 Z551 79),(R (R (R Z7245 u82 82) u94 94) u116 116),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u104 Z2063 104),(R Z3229 u94 94),(R Z5414 u112 112)⟩,⟨⟨(R Z964 u84 84),(R (R Z7837 u46 46) u116 116),(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R (R Z2395 u102 102) u106 106) u112 112),Z3615,Z6132⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6721,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1324,Z2773,(R Z4561 u106 106)⟩,⟨⟨(R u79 Z334 79),(R (R Z6913 u46 46) u82 82),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1813,Z2992,(R (R (R Z5023 u12 12) u76 76) u102 102)⟩,⟨⟨Z676,(R (R (R Z7287 u46 46) u82 82) u116 116),Z676,Z676⟩,Z2096,(R u127 Z3259 127),(R (R Z5789 u102 102) u106 106)⟩,⟨Z1046,(R u49 Z2511 49),Z3666,(R Z6198 u82 82)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6748 u82 82),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1491,(R Z2805 u102 102),(R (R Z4909 u12 12) u76 76)⟩,⟨⟨(R u88 Z393 88),(R Z6998 u116 116),(R u88 Z393 88),(R u88 Z393 88)⟩,(R u108 Z1859 108),(R u127 Z3061 127),(R (R (R Z5053 u12 12) u76 76) u112 112)⟩,⟨⟨(R u15 Z735 15),(R Z7487 u116 116),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2146,Z3320,(R Z5834 u112 112)⟩,⟨Z1081,(R u113 Z2540 113),Z3761,Z6312⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6835 u46 46) u94 94),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u127 (R u79 Z1598 79) 127),Z2859,(R (R Z4947 u12 12) u76 76)⟩,⟨⟨(R u65 Z449 65),(R Z7052 u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1930,Z3175,Z5191⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z7745 u116 116),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,Z2295,Z3491,(R Z6016 u46 46)⟩,⟨Z1129,Z2594,Z3832,(R Z6532 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6558 u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u88 Z1159 88),(R u113 Z2632 113),Z3849⟩,⟨⟨(R u65 Z233 65),Z6846,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u49 (R u1 Z1678 1) 49),(R (R Z2884 u24 24) u40 40),(R (R (R Z4952 u12 12) u26 26) u76 76)⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z7167 u46 46) u116 116),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,(R (R Z1950 u40 40) u46 46),Z3208,(R Z5332 u26 26)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7765 u46 46),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2327,Z3521,Z6027⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6692 u46 46) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1259 u26 26) u27 27),(R u113 Z2738 113),(R (R (R Z4072 u12 12) u27 27) u76 76)⟩,⟨⟨(R Z296 u102 102),Z6883,(R Z296 u102 102),(R Z296 u102 102)⟩,Z1773,(R u113 Z2947 113),(R (R (R (R Z4989 u12 12) u27 27) u60 60) u76 76)⟩,⟨⟨(R u15 Z630 15),(R (R Z7254 u82 82) u116 116),(R u15 Z630 15),(R u15 Z630 15)⟩,(R u104 (R Z2079 u102 102) 104),(R u127 Z3248 127),(R (R Z5558 u26 26) u102 102)⟩,⟨⟨(R u28 (R u20 Z972 20) 28),(R (R Z7850 u46 46) u116 116),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,Z2401,Z3632,(R Z6160 u116 116)⟩⟩,⟨⟨⟨Z88,(R Z6728 u116 116),Z88,Z88⟩,Z1382,Z2783,(R (R (R Z4742 u12 12) u76 76) u102 102)⟩,⟨⟨(R u79 Z344 79),(R Z6935 u94 94),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1821,Z3006,(R (R (R Z5028 u12 12) u76 76) u102 102)⟩,⟨⟨Z706,(R Z7292 u82 82),Z706,Z706⟩,Z2108,(R u63 Z3267 63),(R (R Z5801 u102 102) u106 106)⟩,⟨Z1053,(R u113 Z2526 113),Z3684,(R Z6212 u82 82)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z6756 u82 82),(R u20 Z147 20),(R u20 Z147 20)⟩,(R Z1496 u94 94),(R u63 Z2826 63),(R (R Z4918 u12 12) u76 76)⟩,⟨⟨Z406,(R Z7024 u116 116),Z406,Z406⟩,Z1880,(R (R Z3119 u92 92) u116 116),(R Z5084 u112 112)⟩,⟨⟨(R u79 Z745 79),(R Z7695 u94 94),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u108 Z2218 108),Z3372,Z5968⟩,⟨Z1086,(R u49 Z2545 49),Z3767,Z6412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6590 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1168,(R u113 Z2636 113),Z3874⟩,⟨⟨Z244,Z6857,Z244,Z244⟩,(R u113 (R u65 Z1704 65) 113),(R u88 Z2900 88),(R (R (R (R Z4966 u12 12) u26 26) u27 27) u76 76)⟩,⟨⟨Z491,(R (R Z7185 u82 82) u116 116),Z491,Z491⟩,(R u104 Z2004 104),Z3215,(R Z5382 u102 102)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z7791 u46 46) u116 116),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2338,Z3536,Z6080⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6704 u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1265,(R u113 Z2745 113),(R (R (R Z4088 u12 12) u76 76) u102 102)⟩,⟨⟨(R u15 Z302 15),Z6899,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1791,(R u113 Z2956 113),(R (R (R Z5000 u12 12) u60 60) u76 76)⟩,⟨⟨(R u79 Z647 79),(R Z7266 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2083,(R u127 Z3252 127),(R (R (R Z5648 u27 27) u60 60) u112 112)⟩,⟨(R u28 (R u20 Z979 20) 28),(R u127 (R u79 Z2443 79) 127),Z3641,(R Z6174 u82 82)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6732,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1389 u92 92),Z2794,(R Z4799 u26 26)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z6984 u94 94),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R u104 Z1845 104),(R Z3016 u106 106),(R (R Z5035 u12 12) u76 76)⟩,⟨⟨Z715,(R (R Z7440 u46 46) u94 94),Z715,Z715⟩,(R Z2130 u106 106),(R u63 (R u32 Z3274 32) 63),(R Z5806 u102 102)⟩,⟨Z1065,(R u113 Z2530 113),Z3708,(R Z6226 u82 82)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6763 u82 82),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u32 Z1503 32),(R u127 Z2841 127),(R (R (R Z4938 u12 12) u26 26) u76 76)⟩,⟨⟨Z429,(R Z7035 u116 116),Z429,Z429⟩,Z1897,(R u127 Z3152 127),(R Z5114 u26 26)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z7727 u46 46) u94 94) u116 116),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2241,Z3395,Z5992⟩,⟨Z1096,(R u49 Z2549 49),Z3813,(R Z6496 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6616 u46 46),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u88 Z1218 88),Z2700,Z3881⟩,⟨⟨Z270,(R Z6870 u46 46),Z270,Z270⟩,Z1736,(R u49 Z2921 49),(R (R (R (R Z4972 u12 12) u26 26) u76 76) u106 106)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z7200 u82 82),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u104 Z2010 104),(R Z3226 u94 94),(R (R Z5386 u102 102) u112 112)⟩,⟨⟨Z960,(R Z7813 u46 46),Z960,Z960⟩,Z2344,Z3559,(R Z6104 u82 82)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6713,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1285,Z2767,(R (R (R Z4114 u12 12) u60 60) u76 76)⟩,⟨⟨(R u15 Z320 15),(R Z6907 u82 82),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1809,(R (R Z2987 u26 26) u60 60),(R (R Z5020 u12 12) u76 76)⟩,⟨⟨(R u79 Z658 79),(R (R Z7279 u46 46) u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2090,(R u127 Z3256 127),(R Z5707 u60 60)⟩,⟨(R u20 Z986 20),(R (R Z2477 u44 44) u46 46),Z3649,(R (R Z6192 u82 82) u94 94)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6744 u46 46),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1452,(R Z2802 u102 102),(R (R Z4905 u12 12) u76 76)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z6990 u94 94),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,(R u108 Z1853 108),(R u127 Z3051 127),(R (R Z5050 u12 12) u76 76)⟩,⟨⟨(R Z722 u94 94),(R Z7458 u116 116),(R Z722 u94 94),(R Z722 u94 94)⟩,Z2135,(R (R Z3316 u96 96) u112 112),(R (R Z5811 u102 102) u112 112)⟩,⟨Z1074,(R u113 Z2535 113),Z3758,(R Z6280 u46 46)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6790 u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u32 Z1515 32),(R u127 Z2850 127),(R (R (R Z4943 u12 12) u76 76) u102 102)⟩,⟨⟨(R u65 Z441 65),(R (R Z7049 u46 46) u82 82),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1920 u102 102),(R u127 Z3164 127),(R Z5160 u102 102)⟩,⟨⟨(R u79 Z757 79),(R Z7738 u116 116),(R u79 Z757 79),(R u79 Z757 79)⟩,(R (R u108 (R (R Z2291 u76 76) u106 106) 108) u112 112),Z3420,Z6000⟩,⟨Z1112,(R u113 Z2573 113),Z3829,(R (R Z6522 u94 94) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6660 u46 46),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u88 (R Z1231 u84 84) 88),(R u113 Z2727 113),(R (R Z4060 u12 12) u76 76)⟩,⟨⟨Z284,(R Z6879 u46 46),Z284,Z284⟩,(R (R Z1760 u102 102) u106 106),Z2935,(R (R (R Z4978 u12 12) u26 26) u76 76)⟩,⟨⟨(R u79 Z555 79),(R (R Z7246 u82 82) u94 94),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u104 Z2066 104),(R u63 Z3234 63),(R Z5486 u60 60)⟩,⟨⟨(R Z965 u84 84),(R Z7839 u46 46),(R Z965 u84 84),(R Z965 u84 84)⟩,(R (R (R Z2396 u102 102) u106 106) u112 112),Z3617,Z6136⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6722,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1335 u82 82) u92 92) u94 94),Z2775,(R (R Z4593 u102 102) u106 106)⟩,⟨⟨(R u79 Z335 79),(R (R Z6914 u82 82) u116 116),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1814,Z2995,(R (R (R Z5024 u12 12) u76 76) u102 102)⟩,⟨⟨Z682,(R (R Z7288 u46 46) u82 82),Z682,Z682⟩,Z2102,(R u127 Z3260 127),(R Z5790 u102 102)⟩,⟨Z1048,(R u49 Z2515 49),Z3668,(R Z6200 u82 82)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6749 u82 82),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1492,(R u63 Z2808 63),(R (R (R Z4912 u12 12) u76 76) u102 102)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z7006 u116 116),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,(R u108 (R u104 Z1862 104) 108),(R u127 Z3062 127),(R (R (R Z5054 u12 12) u60 60) u76 76)⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z7594 u116 116),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,Z2156,Z3324,(R Z5870 u112 112)⟩,⟨Z1082,Z2541,Z3762,Z6314⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6836 u94 94) u116 116),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u127 (R u79 Z1599 79) 127),Z2860,(R (R (R Z4948 u12 12) u76 76) u112 112)⟩,⟨⟨(R u65 Z450 65),(R Z7133 u46 46),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1931,Z3177,(R Z5192 u60 60)⟩,⟨⟨(R u15 Z767 15),(R Z7755 u46 46),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2312,Z3493,(R Z6018 u116 116)⟩,⟨(R (R Z1153 u24 24) u31 31),(R u49 Z2596 49),Z3837,Z6536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6560 u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u88 Z1161 88),(R u113 Z2633 113),Z3854⟩,⟨⟨(R u65 Z237 65),(R Z6852 u46 46),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z2885 u24 24) u40 40),(R (R (R Z4957 u12 12) u76 76) u102 102)⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z7169 u46 46),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,Z1977,Z3209,(R Z5335 u26 26)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7766 u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2328,Z3522,Z6028⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6696 u46 46),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1260 u26 26),(R u113 Z2739 113),(R (R Z4076 u12 12) u76 76)⟩,⟨⟨(R Z297 u102 102),(R Z6884 u82 82),(R Z297 u102 102),(R Z297 u102 102)⟩,Z1774,(R u113 Z2952 113),(R (R (R Z4990 u12 12) u27 27) u76 76)⟩,⟨⟨(R u15 Z634 15),(R Z7255 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R u127 Z3249 127),(R (R Z5571 u26 26) u106 106)⟩,⟨⟨(R u20 Z973 20),(R Z7852 u116 116),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u63 (R u15 Z2411 15) 63),Z3635,Z6164⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6729,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1383,Z2788,(R (R (R Z4747 u12 12) u76 76) u112 112)⟩,⟨⟨(R u79 Z346 79),(R Z6942 u46 46),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1822,Z3009,(R (R (R Z5029 u12 12) u76 76) u106 106)⟩,⟨⟨Z708,(R Z7359 u116 116),Z708,Z708⟩,Z2109,(R u63 (R u32 Z3268 32) 63),(R Z5802 u102 102)⟩,⟨Z1057,(R u113 Z2527 113),Z3697,(R (R Z6218 u46 46) u82 82)⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z6760 u46 46) u82 82),(R u20 Z153 20),(R u20 Z153 20)⟩,(R Z1497 u94 94),(R u127 Z2834 127),(R (R (R Z4919 u12 12) u60 60) u76 76)⟩,⟨⟨(R u1 Z414 1),(R (R Z7031 u46 46) u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1885,(R u63 Z3137 63),(R Z5103 u26 26)⟩,⟨⟨(R u79 Z746 79),(R Z7706 u94 94),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u108 Z2219 108),Z3375,Z5970⟩,⟨Z1093,(R u49 Z2546 49),Z3771,(R Z6436 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6594,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1181,(R Z2645 u116 116),Z3875⟩,⟨⟨Z247,(R Z6860 u116 116),Z247,Z247⟩,(R u113 (R u65 Z1705 65) 113),(R u104 (R u88 Z2901 88) 104),(R (R (R Z4967 u12 12) u26 26) u76 76)⟩,⟨⟨Z502,(R (R Z7191 u82 82) u94 94),Z502,Z502⟩,(R u104 Z2006 104),Z3217,(R (R Z5383 u102 102) u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7794 u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2339,Z3540,(R Z6088 u46 46)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6706 u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1273,Z2750,(R (R Z4092 u12 12) u76 76)⟩,⟨⟨(R u15 Z305 15),Z6900,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1800,(R u113 Z2958 113),(R (R Z5001 u12 12) u76 76)⟩,⟨⟨(R u79 Z648 79),(R (R Z7269 u82 82) u116 116),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2084,(R u127 Z3253 127),(R (R Z5673 u102 102) u106 106)⟩,⟨(R u20 Z980 20),(R u127 (R u79 Z2446 79) 127),Z3642,(R Z6176 u82 82)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6733,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1390 u92 92),Z2797,(R Z4814 u26 26)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z6986 u94 94),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R u108 Z1846 108),(R u127 Z3045 127),(R (R (R Z5037 u12 12) u76 76) u106 106)⟩,⟨⟨(R Z718 u94 94),(R Z7442 u94 94),(R Z718 u94 94),(R Z718 u94 94)⟩,(R Z2131 u106 106),(R u127 Z3291 127),(R (R Z5807 u102 102) u112 112)⟩,⟨Z1070,(R u113 Z2531 113),Z3733,(R Z6228 u82 82)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z6776 u116 116),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u32 Z1504 32),(R u127 Z2846 127),(R (R (R Z4939 u12 12) u27 27) u76 76)⟩,⟨⟨(R u65 Z434 65),(R Z7044 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1912,(R u127 Z3153 127),(R Z5131 u106 106)⟩,⟨⟨(R u79 Z750 79),(R (R Z7728 u46 46) u94 94),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u108 Z2276 108),Z3410,Z5994⟩,⟨(R Z1099 u24 24),(R u49 Z2550 49),Z3816,(R Z6504 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6618 u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u88 Z1224 88),(R u49 Z2706 49),Z3885⟩,⟨⟨Z272,Z6872,Z272,Z272⟩,Z1737,(R u49 Z2926 49),(R (R (R (R Z4975 u12 12) u26 26) u76 76) u112 112)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z7242 u82 82) u94 94),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,Z2029,(R Z3227 u94 94),(R (R Z5388 u60 60) u102 102)⟩,⟨⟨Z961,(R Z7815 u116 116),Z961,Z961⟩,Z2347,Z3589,Z6108⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6714 u82 82),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1286,Z2768,(R (R (R Z4116 u12 12) u60 60) u76 76)⟩,⟨⟨(R u79 Z328 79),(R Z6909 u82 82),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1810,(R (R Z2989 u26 26) u60 60),(R (R (R Z5021 u12 12) u76 76) u102 102)⟩,⟨⟨(R u79 Z660 79),(R Z7281 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2093,(R u127 Z3257 127),(R (R Z5754 u102 102) u106 106)⟩,⟨(R u28 (R u20 Z990 20) 28),(R (R Z2478 u40 40) u46 46),Z3651,(R Z6194 u82 82)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6746,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1470 u31 31),(R Z2803 u102 102),(R (R Z4906 u12 12) u76 76)⟩,⟨⟨(R u88 Z391 88),Z6992,(R u88 Z391 88),(R u88 Z391 88)⟩,(R u108 (R u104 Z1855 104) 108),(R u127 Z3056 127),(R (R (R Z5051 u12 12) u76 76) u112 112)⟩,⟨⟨(R Z723 u94 94),(R Z7484 u46 46),(R Z723 u94 94),(R Z723 u94 94)⟩,Z2144,Z3317,(R (R Z5813 u102 102) u112 112)⟩,⟨Z1075,(R u113 Z2536 113),Z3759,(R Z6282 u116 116)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6791,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u32 Z1516 32),(R u127 Z2852 127),(R (R Z4944 u12 12) u76 76)⟩,⟨⟨(R u65 Z446 65),(R (R Z7050 u82 82) u116 116),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1922 u102 102),(R u127 Z3165 127),(R Z5177 u106 106)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z7739,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,(R u108 (R (R Z2292 u76 76) u106 106) 108),Z3465,Z6006⟩,⟨(R u88 Z1118 88),(R u113 Z2575 113),Z3830,(R (R Z6524 u94 94) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6662 u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R u113 Z2731 113),(R (R Z4064 u12 12) u76 76)⟩,⟨⟨Z287,(R Z6880 u46 46),Z287,Z287⟩,(R Z1762 u106 106),(R u113 Z2940 113),(R (R (R Z4979 u12 12) u27 27) u76 76)⟩,⟨⟨(R u79 Z556 79),(R Z7248 u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u104 Z2075 104),(R u63 Z3238 63),(R Z5522 u26 26)⟩,⟨⟨(R Z966 u84 84),(R Z7840 u116 116),(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R Z2397 u106 106) u112 112),Z3618,Z6148⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6723,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1336 u82 82) u92 92) u94 94),Z2776,(R Z4597 u102 102)⟩,⟨⟨(R u79 Z340 79),(R Z6915 u82 82),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1815,Z2998,(R (R (R (R Z5025 u12 12) u76 76) u102 102) u112 112)⟩,⟨⟨Z688,(R (R Z7289 u46 46) u82 82),Z688,Z688⟩,Z2104,(R u127 Z3261 127),(R Z5791 u102 102)⟩,⟨Z1049,(R u49 Z2518 49),Z3670,(R Z6202 u82 82)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6753 u82 82) u94 94),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1493,(R u63 Z2811 63),(R (R Z4913 u12 12) u76 76)⟩,⟨⟨(R u104 Z397 104),(R Z7012 u46 46),(R u104 Z397 104),(R u104 Z397 104)⟩,Z1871,(R u127 Z3063 127),(R (R Z5055 u12 12) u76 76)⟩,⟨⟨(R u79 Z742 79),(R Z7689 u94 94),(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R Z2162 u44 44) u46 46),Z3325,Z5960⟩,⟨Z1083,(R u49 Z2542 49),Z3763,(R Z6336 u46 46)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6838 u94 94),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 (R (R Z1630 u24 24) u31 31) 32),Z2870,(R (R Z4949 u12 12) u76 76)⟩,⟨⟨(R u65 Z452 65),(R Z7134 u116 116),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1934,Z3195,(R Z5313 u26 26)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z7756 u116 116),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,(R Z2318 u46 46),Z3495,Z6022⟩,⟨(R (R Z1154 u24 24) u31 31),(R u49 Z2597 49),Z3842,Z6540⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15260 ok15260)
