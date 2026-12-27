import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30821 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 57349) (lf 57349)) (node (lf 12953329809) (lf 13423050780) (lf 12953329809) (lf 12953329809)) (node (lf 7896134315035445444742) (lf 1062930883168428052) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927727) (lf 8560036929110215540756) (lf 7449927727) (lf 7449927727))) (node (node (lf 109960827576452) (lf 105564055535640) (lf 109960827576452) (lf 109960827576452)) (node (lf 96218744414351) (lf 981894681607225390) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512453668972421186) (lf 122609103093820) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445950943288) (lf 990883183661121574) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731940489) (lf 16913031292) (lf 9731940489) (lf 9731940489)) (node (lf 65424767508519) (lf 9298023806540972556346) (lf 65424767508519) (lf 65424767508519)) (node (lf 139103053652125) (lf 122609640308818) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105473) (lf 101162854875192) (lf 2105473) (lf 2105473))) (node (node (lf 14698127515) (lf 109963377033240) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026805) (lf 9298276037806919712880) (lf 35738222026805) (lf 35738222026805)) (node (lf 66527500754985) (lf 909801896486076424) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522857) (lf 127551134302296) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1204363) (lf 3228009) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 864790088797028392) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328513094792527882) (lf 122606687125542) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323242088) (lf 8707691946493453205524) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 1335336) (lf 13624369291) (lf 13624369291)) (node (lf 63225878470707) (lf 100067638165556) (lf 63225878470707) (lf 63225878470707)) (node (lf 14765670548) (lf 122608834625604) (lf 14765670548) (lf 14765670548)) (node (lf 16980599019) (lf 1044926380800540710) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 100065222246416) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1117002671636545600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13060808272824844976194) (lf 1062977070374420584) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3219847) (lf 1062950674377670712) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280084) (lf 119860189937688) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 909832137216704520) (lf 532543) (lf 532543)) (node (lf 1080992019110461640) (lf 1062924286098604040) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3522871))) (node (node (node (lf 9463472261) (lf 3178869) (lf 9463472261) (lf 9463472261)) (node (lf 10920940896786378440712) (lf 1080966172666970152) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 130306960629963) (lf 1004423674591936554) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846315731) (lf 909808496374530068) (lf 16846315731) (lf 16846315731))) (node (node (lf 13758472331) (lf 1080966176089964602) (lf 13758472331) (lf 13758472331)) (node (lf 8929043885775664726162) (lf 1135017069340753972) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 129749620613188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419772) (lf 93466273480746) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12147925125) (lf 117657408552976) (lf 12147925125) (lf 12147925125)) (node (lf 66524816023605) (lf 131955087179888) (lf 66524816023605) (lf 66524816023605)) (node (lf 8929278100447367282850) (lf 666607516205088776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 108857557303356) (lf 3408145) (lf 3408145))) (node (node (lf 990879889489035404) (lf 837755296490520604) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17248559289) (lf 105012756250636) (lf 17248559289) (lf 17248559289)) (node (lf 16040943819) (lf 8560036924712169029644) (lf 16040943819) (lf 16040943819)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 1941675) (lf 136353133035560) (lf 1941675) (lf 1941675)) (node (lf 113813078204559) (lf 122607492825138) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130803) (lf 7453286337776762372134) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956875) (lf 136352865214584) (lf 9731956875) (lf 9731956875)) (node (lf 3825639445) (lf 963880283634581558) (lf 3825639445) (lf 3825639445)) (node (lf 9224371956933029675210) (lf 122608835002438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 1062947375842623538) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48930482233365) (lf 105557411561496) (lf 48930482233365) (lf 48930482233365)) (node (lf 136352328261814) (lf 16644669560) (lf 136352328261814) (lf 136352328261814)) (node (lf 7047274535) (lf 8560054936911655288840) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 111056580591684) (lf 3359007) (lf 3359007))) (node (node (lf 1826971) (lf 7084369465202851627036) (lf 1826971) (lf 1826971)) (node (lf 56630687948871) (lf 860285395295158292) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484331) (lf 990868890009960460) (lf 16980484331) (lf 16980484331)) (lf 3457359)))) (node (node (node (node (lf 90119) (lf 3244381) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 1117004868243882012) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 81371645861908) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194319) (lf 765693305077186580) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885787659) (lf 89620666974236) (lf 2885787659) (lf 2885787659)) (node (lf 1974447) (lf 1080976072432812078) (lf 1974447) (lf 1974447)) (node (lf 14698602707) (lf 14965997628) (lf 14698602707) (lf 14698602707)) (node (lf 140754200477928) (lf 909818389160558630) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1204243) (lf 7084252365015470014480) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 13691732026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 127558314950744) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 101160975892536) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111115) (lf 1135007169977434136) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860085) (lf 666607518017028104) (lf 68723570860085) (lf 68723570860085)) (node (lf 108807751488355205487820840) (lf 1062924286098374664) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309867))) (node (node (node (lf 1597587) (lf 3195245) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652258) (lf 1135006070465789992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813212455051) (lf 1004418176765280294) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175177961) (lf 909808493555843092) (lf 16175177961) (lf 16175177961))) (node (node (lf 15944059559947) (lf 864790095440904244) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920815357093109778) (lf 900822192135553076) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 48934106587159) (lf 115461539381316) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846315707) (lf 828755793951522858) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 1117004870659801152) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876163) (lf 129757338304620) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 990893080876646456) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 113263388508184) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581247) (lf 1004423672310235144) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 1044909888126124040) (lf 1925227) (lf 1925227)) (lf 3506491))) (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (node (lf 1342104577880973322) (lf 12885426216) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 129757137707210) (lf 105015306321970) (lf 129757137707210) (lf 129757137707210)) (node (lf 68727329415221) (lf 1044916485195890708) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13758505101) (lf 927848738507571264) (lf 13758505101) (lf 13758505101)) (node (lf 3825639475) (lf 117659824472116) (lf 3825639475) (lf 3825639475)) (node (lf 51133398278219) (lf 14966227012) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653533) (lf 1062942978333311018) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1677910023) (lf 9298275985030361579536) (lf 1677910023) (lf 1677910023)) (node (lf 35737953443865) (lf 14362935382) (lf 35737953443865) (lf 35737953443865)) (node (lf 7047258181) (lf 6789149491433807593480) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 111058459639868) (lf 3178773) (lf 3178773))) (node (node (lf 778267) (lf 10469310492) (lf 778267) (lf 778267)) (node (lf 581699) (lf 1004418175020449804) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 765688910251900940) (lf 15772246187) (lf 15772246187)) (lf 3260741))) (node (node (node (lf 22541129293831) (lf 3408255) (lf 22541129293831) (lf 22541129293831)) (node (lf 1433647) (lf 16107044904) (lf 1433647) (lf 1433647)) (node (lf 999912930287337614) (lf 122607895085112) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880279) (lf 801732000922091558) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 13825761358) (lf 11745222795) (lf 11745222795)) (node (lf 7852236853) (lf 113261912113206) (lf 7852236853) (lf 7852236853)) (node (lf 9224371956382669815962) (lf 1044946177043005514) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 945853786067976242) (lf 2105567) (lf 2105567))) (node (node (lf 84626873552489231146975240) (lf 327704) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064422427) (lf 117661569302606) (lf 33539064422427) (lf 33539064422427)) (node (lf 16040927463) (lf 801715505026449416) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 120952453791812) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 918836589034422300) (lf 1564815) (lf 1564815)) (node (lf 12027736546106338197510) (lf 122605479100436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091597) (lf 891789696731480076) (lf 139104396091597) (lf 139104396091597)) (lf 3260753)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 160535408967720) (lf 131951865233436) (lf 160535408967720) (lf 160535408967720)) (node (lf 127556839325832) (lf 860285396503117862) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040911055) (lf 801722101559345172) (lf 16040911055) (lf 16040911055))) (node (node (lf 80396297311661228071944203) (lf 10940022812) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1581201) (lf 119858445107246) (lf 1581201) (lf 1581201)) (node (lf 14698569875) (lf 127558314950716) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315186360) (lf 1044926379994939430) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5570256915) (lf 837748699420753936) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669491) (lf 117660227125306) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 7785406552) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 101162854940728) (lf 17249050865) (lf 17249050865))) (node (node (lf 15944730714125) (lf 1135009369000722456) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311901) (lf 860288693024784392) (lf 68723839311901) (lf 68723839311901)) (node (lf 132506789404873) (lf 1044909887320522760) (lf 132506789404873) (lf 132506789404873)) (lf 3522863))) (node (node (node (lf 73733) (lf 3285391) (lf 73733) (lf 73733)) (node (lf 3825541159) (lf 112162400288808) (lf 3825541159) (lf 3825541159)) (node (lf 129207314800843) (lf 105014501474342) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 81371645575188) (lf 1990771) (lf 1990771))) (node (node (lf 1206980094371930122) (lf 981884785264377910) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102816485367955) (lf 900825490670485556) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164807) (lf 6376063044) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 828755795830571050) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836929063844724740) (lf 13422952464) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953558569) (lf 119859653066816) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892547) (lf 630578718649188360) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 108856349327420) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682645) (lf 13825064984) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 1062924286098661384) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 8559955859918876213260) (lf 7315742763) (lf 7315742763)) (lf 3326269))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 12550791339) (lf 13691846696) (lf 12550791339) (lf 12550791339)) (node (lf 1062970472097464460) (lf 891817741525762098) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13724918087124272316468) (lf 765703200144965670) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13758603405) (lf 1080969474624847936) (lf 13758603405) (lf 13758603405)) (node (lf 33538661834773) (lf 138550545711156) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439179) (lf 122608834773062) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606910172) (lf 97861098766386) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5838921751) (lf 864776894657298456) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719541) (lf 16913072252) (lf 106115288719541) (lf 106115288719541)) (node (lf 893029) (lf 8117315064743311228936) (lf 893029) (lf 893029)) (node (lf 3375385) (lf 1044956066809086012) (lf 3375385) (lf 3375385))) (node (node (lf 1319067) (lf 95667980976156) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 1044912086343999500) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 828739301813977100) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211591))) (node (node (node (lf 9740061023700435124228) (lf 1335363) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142328850567594852390) (lf 900818893197967406) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7583948817) (lf 122607895248952) (lf 7583948817) (lf 7583948817)) (node (lf 16577650871) (lf 828753596807315494) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 14631067738) (lf 13892968591) (lf 13892968591)) (node (lf 12349513906) (lf 138550679928886) (lf 12349513906) (lf 12349513906)) (node (lf 14832853197) (lf 111058459811914) (lf 14832853197) (lf 14832853197)) (node (lf 2056415) (lf 990889782341763122) (lf 2056415) (lf 2056415))) (node (node (lf 84628054252200188107194376) (lf 819754091852234776) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260109995) (lf 9298276019115222040654) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911047) (lf 828737102253850632) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 1062977062656868420) (lf 3227941) (lf 3227941))) (node (node (lf 2214830105) (lf 9297996768450533867548) (lf 2214830105) (lf 2214830105)) (node (lf 113812943986823) (lf 1004411578487455764) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980484325) (lf 1044912086343778316) (lf 16980484325) (lf 16980484325)) (lf 3293523)))) (node (node (node (node (lf 1138823) (lf 3424615) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 9298275991627431346204) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1004403883113906214) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 801722105317441556) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 105564055535656) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 6863008549512073887796) (lf 1466419) (lf 1466419)) (node (lf 14832787605) (lf 7785406524) (lf 14832787605) (lf 14832787605)) (node (lf 8389615707) (lf 1044926379995103270) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 95667175669776) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 9298239979323086733370) (lf 100617327796375) (lf 100617327796375)) (node (lf 876647) (lf 1062970465587028060) (lf 876647) (lf 876647)) (node (lf 17248952513) (lf 891813889074315320) (lf 17248952513) (lf 17248952513))) (node (node (lf 51131384569877) (lf 1116998268757737496) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900736126696767516) (lf 74773166587912) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 136904835899593) (lf 909801897425715208) (lf 136904835899593) (lf 136904835899593)) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 864793387331960872) (lf 57727112241161) (lf 57727112241161)) (node (lf 8043708269824413548682) (lf 105014769516586) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7718199347) (lf 1062930883168206868) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940491) (lf 109964250529850) (lf 9731940491) (lf 9731940491)) (node (lf 133603213631667) (lf 9298023803242437673012) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951430) (lf 127556167467076) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366077) (lf 93463052255274) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12147925139) (lf 963882480107700240) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136297) (lf 138551351017536) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925283) (lf 8559919828922833928200) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 120952453627964) (lf 3244301) (lf 3244301))) (node (node (lf 8117288054694580748428) (lf 16643981336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 1004384090159480844) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 747674507984289804) (lf 16040960235) (lf 16040960235)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 15772115115) (lf 131954818023464) (lf 15772115115) (lf 15772115115)) (node (lf 7449731143) (lf 1044940128856637490) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 8560054953404329705510) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 117661167542358) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412501) (lf 918839889314185270) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733373595) (lf 1044943972181205062) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007711) (lf 1044932977064640562) (lf 1007711) (lf 1007711))) (node (node (lf 14429642887) (lf 1134992876326060056) (lf 14429642887) (lf 14429642887)) (node (lf 105565532897460) (lf 14362968150) (lf 105565532897460) (lf 105565532897460)) (node (lf 15906709733) (lf 6789167505832317108232) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 127551134302268) (lf 3375389) (lf 3375389))) (node (node (lf 1826977) (lf 900818891990007836) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 122604942688268) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441600868452) (lf 8707691942095406694412) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3342663))) (node (node (node (lf 79174032212100) (lf 109964250185744) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 102266258800686) (lf 16040452267) (lf 16040452267)) (node (lf 22549495824) (lf 12818350140) (lf 22549495824) (lf 22549495824)) (node (lf 66528306077785) (lf 828753598686363686) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140957193) (lf 16644333688) (lf 1140957193) (lf 1140957193)) (node (lf 12349513876) (lf 8043645209526441345082) (lf 12349513876) (lf 12349513876)) (node (lf 121510733389981) (lf 1044957723190165586) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023615) (lf 101160975827000) (lf 2023615) (lf 2023615))) (node (node (lf 6107389979) (lf 12080021528) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998078634) (lf 136354072559706) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15503777959) (lf 8707691939896383438856) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 111058459754570) (lf 3162407) (lf 3162407))) (node (node (lf 4362346521) (lf 8855301932278463594524) (lf 4362346521) (lf 4362346521)) (node (lf 127008023109831) (lf 1004423673115541524) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 1062926485658894348) (lf 1957999) (lf 1957999)) (lf 3277145))))) (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 105563922071696) (lf 1135017067730141212) (lf 105563922071696) (lf 105563922071696)) (node (lf 8486430125394151096454) (lf 1062972117538930708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 747678909788897300) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 13423370264) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 13423198254) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470404365078690807826) (lf 122609640030268) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955258445145505848) (lf 1044926379994873894) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805715085) (lf 112159849906192) (lf 10805715085) (lf 10805715085)) (node (lf 65424633258023) (lf 112163609329722) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135028616763637916) (lf 122610311200856) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067577) (lf 891813885987291192) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627475) (lf 112162400288792) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 12818571332) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642341) (lf 74772696760328) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162411) (lf 129750157590616) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335435) (lf 3260777) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 109963242799144) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519691862294538) (lf 1004411579695415334) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507192107241) (lf 828743703081713684) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624500363) (lf 11678277678) (lf 13624500363) (lf 13624500363)) (node (lf 11289668611578937106450) (lf 9150404814656219037748) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1802388) (lf 111063492804676) (lf 1802388) (lf 1802388)) (node (lf 16980599003) (lf 1062940779310055462) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 7084387473004291375120) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1135017070146060352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 127556167565416) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 101162855104568) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280076) (lf 1638424) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 945830694914506760) (lf 516155) (lf 516155)) (node (lf 1117020816129425608) (lf 74774576037896) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1135009369000722472) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 1044940128319766570) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315699) (lf 990873288056700948) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940485) (lf 1135009371618508858) (lf 9731940485) (lf 9731940485)) (node (lf 8929061900174174208146) (lf 13691682868) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526426882073) (lf 129757338239044) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672658288700) (lf 93464394498090) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 810733704834072708) (lf 119856431841296) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339638497305) (lf 136353133691000) (lf 31339638497305) (lf 31339638497305)) (node (lf 1876069) (lf 8117233999950018412552) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 1044943972181000252) (lf 3440913) (lf 3440913))) (node (node (lf 270363) (lf 864776894657396764) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 76972189843468) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 6789167508031340363788) (lf 16040943787) (lf 16040943787)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 15906201741) (lf 13825065000) (lf 15906201741) (lf 15906201741)) (node (lf 131405532717199) (lf 105015708975160) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130791) (lf 801731999043043366) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 119860459233370) (lf 9731956871) (lf 9731956871)) (node (lf 7852204085) (lf 13423263798) (lf 7852204085) (lf 7852204085)) (node (lf 8191345281055680184474) (lf 1004418179181199434) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 97864320057394) (lf 2105595) (lf 2105595))) (node (node (lf 48929945329673) (lf 13422100504) (lf 48929945329673) (lf 48929945329673)) (node (lf 136352328261812) (lf 16913105020) (lf 136352328261812) (lf 136352328261812)) (node (lf 7986798663) (lf 765686711228645384) (lf 7986798663) (lf 7986798663)) (node (lf 3408159) (lf 1044946171204288580) (lf 3408159) (lf 3408159))) (node (node (lf 1237135) (lf 100066027552796) (lf 1237135) (lf 1237135)) (node (lf 56630151012359) (lf 1004400583371014164) (lf 56630151012359) (lf 56630151012359)) (node (lf 15906726093) (lf 1044912086343712780) (lf 15906726093) (lf 15906726093)) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 3277149) (lf 155659) (lf 155659)) (node (lf 3557105669) (lf 1135019266753396764) (lf 3557105669) (lf 3557105669)) (node (lf 15570903238) (lf 122605479559188) (lf 15570903238) (lf 15570903238)) (node (lf 16175194287) (lf 8560054943508725055508) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033271307) (lf 819744752848519196) (lf 5033271307) (lf 5033271307)) (node (lf 12953444497) (lf 1135019267961356334) (lf 12953444497) (lf 12953444497)) (node (lf 16309215443) (lf 120952655151164) (lf 16309215443) (lf 16309215443)) (node (lf 1153058410315186360) (lf 945847186716393510) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3422724115) (lf 900805697044971536) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 1080976073238118458) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 129749620613208) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 990893079265837112) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 864793387331960856) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 1004393985495842824) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282160193960349040680) (lf 74774575808520) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359023))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 837769590141796392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 122606687289382) (lf 129207314784459) (lf 129207314784459)) (node (lf 17248952557) (lf 81369766526996) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887580933094851559428) (lf 109964250480692) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619602099) (lf 102266661453876) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426915254343) (lf 115455096930372) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846250203) (lf 828755794488393770) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004465171) (lf 9298023783451228373008) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772813353) (lf 1135019269169315904) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876131) (lf 5460866824533992112136) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 8707908139066776682552) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230805) (lf 1671192) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564859) (lf 1044940126038065160) (lf 1564859) (lf 1564859)) (node (lf 7449976939) (lf 1062924286635638792) (lf 7449976939) (lf 7449976939)) (lf 3522875))) (node (node (node (lf 2617319431) (lf 3342709) (lf 2617319431) (lf 2617319431)) (node (lf 1342130966965370923) (lf 1080969471201902632) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 120960038027404) (lf 122607492366386) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727597867061) (lf 1062930883705405460) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537246853) (lf 981890282822516800) (lf 10537246853) (lf 10537246853)) (node (lf 31339638579221) (lf 119858847760436) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961290) (lf 1004413780866187334) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606910172) (lf 828760191998033970) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3691192343) (lf 85764591550488) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023593) (lf 14631370842) (lf 66524816023593) (lf 66524816023593)) (node (lf 860261) (lf 747672308961034248) (lf 860261) (lf 860261)) (node (lf 3277077) (lf 1044950569250865212) (lf 3277077) (lf 3277077))) (node (node (lf 778263) (lf 1116978477548240924) (lf 778263) (lf 778263)) (node (lf 614467) (lf 76972190007308) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 801717703512834060) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293509))) (node (node (node (lf 22541129293829) (lf 3441023) (lf 22541129293829) (lf 22541129293829)) (node (lf 25841409253391) (lf 16643981352) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998050958) (lf 1004411580903374904) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880247) (lf 828753594928267302) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 13826023502) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299797) (lf 117659958689846) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810525) (lf 1044957722653294666) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 990889780731117618) (lf 2105535) (lf 2105535))) (node (node (lf 84628054252200188107210772) (lf 136347495235608) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665754) (lf 119860592590926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577798375) (lf 801715506368626696) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 127550328864836) (lf 3522847) (lf 3522847))) (node (node (lf 1826959) (lf 102265050841116) (lf 1826959) (lf 1826959)) (node (lf 12027736550504384708614) (lf 105013293121556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980517101) (lf 909804095509397516) (lf 16980517101) (lf 16980517101)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 160535408869380) (lf 136349911810076) (lf 160535408869380) (lf 160535408869380)) (node (lf 127556839325832) (lf 801731999512805414) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040911023) (lf 801722102096216084) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 13087506460) (lf 9597722763) (lf 9597722763)) (node (lf 1974465) (lf 131953073193006) (lf 1974465) (lf 1974465)) (node (lf 16309182611) (lf 129749620613180) (lf 16309182611) (lf 16309182611)) (node (lf 140754200363192) (lf 1062940778772856870) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 5570453523) (lf 109960826781712) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 8855419042361449857082) (lf 101717107859607) (lf 101717107859607)) (node (lf 843877) (lf 14966227032) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 891813887195267128) (lf 17249050817) (lf 17249050817))) (node (node (lf 33537319477261) (lf 109964048203800) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810909) (lf 105012487749640) (lf 68723570810909) (lf 68723570810909)) (node (lf 136904835915977) (lf 1062924286098440200) (lf 136904835915977) (lf 136904835915977)) (lf 3162419))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 2751782921) (lf 12214255656) (lf 2751782921) (lf 2751782921)) (node (lf 120410416439435) (lf 91267250511910) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 891794094777991188) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206980094170578948) (lf 12215148598) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133603213615283) (lf 918839889179967540) (lf 133603213615283) (lf 133603213615283)) (node (lf 118211661586583) (lf 14965997636) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 8560118005998136262698) (lf 2072701) (lf 2072701))) (node (node (lf 10182836931262867980292) (lf 1080973871396290576) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558553) (lf 9298140903429819285568) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892515) (lf 630578719186059272) (lf 1892515) (lf 1892515)) (node (lf 3440907) (lf 111055641018428) (lf 3440907) (lf 3440907))) (node (node (lf 121506840682637) (lf 14362001432) (lf 121506840682637) (lf 121506840682637)) (node (lf 70922862567481) (lf 105012488208392) (lf 70922862567481) (lf 70922862567481)) (node (lf 7449960491) (lf 666609718449569804) (lf 7449960491) (lf 7449960491)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3473785) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 113263120072744) (lf 11745452171) (lf 11745452171)) (node (lf 129757137707148) (lf 1004411580500721714) (lf 129757137707148) (lf 129757137707148)) (node (lf 13724936101522781798452) (lf 765703200681836582) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7526974222789667537028) (lf 1080971125838446656) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325524299827) (lf 7084387493895012302902) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139091) (lf 990900776048754758) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105000063196) (lf 909824986230259762) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12282159251) (lf 109961631989784) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297269) (lf 963883583645859918) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852564549) (lf 8560036922513145774088) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 1062970465587003452) (lf 3408153) (lf 3408153))) (node (node (lf 1319063) (lf 6715425576528734748700) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 1044957718492545036) (lf 1728707) (lf 1728707)) (node (lf 1639371844329750628) (lf 7305739392490930634764) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3227975))) (node (node (node (lf 9740061028098481635332) (lf 810737552788455440) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328850567594852366) (lf 98967723868206) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 22549495886) (lf 1044940129259290680) (lf 22549495886) (lf 22549495886)) (node (lf 9150697582724241866934) (lf 8117396146029278461990) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 14631329882) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101167217918100) (lf 9298276005921082507318) (lf 101167217918100) (lf 101167217918100)) (node (lf 16980353243) (lf 122609103437898) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 1044932977870307378) (lf 2056383) (lf 2056383))) (node (node (lf 1269787) (lf 864790088797028376) (lf 1269787) (lf 1269787)) (node (lf 138001260109979) (lf 119861129461846) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911015) (lf 828737102790721544) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 127551134302276) (lf 3260709) (lf 3260709))) (node (node (lf 2214830097) (lf 900825489059872796) (lf 2214830097) (lf 2214830097)) (node (lf 127008023060679) (lf 1004413777510744084) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676941) (lf 1062926485121695756) (lf 15906676941) (lf 15906676941)) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3506535) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 11677319208) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081278475) (lf 105014501015590) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211053) (lf 828743699323617300) (lf 7584211053) (lf 7584211053))) (node (node (lf 11476787339) (lf 13423370280) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 7084369478396991160372) (lf 32439284441139) (lf 32439284441139)) (node (lf 1802450) (lf 14966227004) (lf 1802450) (lf 1802450)) (node (lf 8389615675) (lf 8560280133385698639910) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013707411) (lf 900818891184701456) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 9298276008120105762874) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 1062972122370768988) (lf 942183) (lf 942183)) (node (lf 1157563659344281792) (lf 909828285704781880) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 51131384569869) (lf 1135012667535654936) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658900734477227950108) (lf 122604673859592) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 136905372803273) (lf 909801899304763400) (lf 136905372803273) (lf 136905372803273)) (lf 3424567))) (node (node (node (lf 172037) (lf 3506545) (lf 172037) (lf 172037)) (node (lf 3825541129) (lf 109963645501480) (lf 3825541129) (lf 3825541129)) (node (lf 8634004080183119200394) (lf 93464864260138) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 111830139851395719213236274) (lf 81371645640724) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 112709673787531) (lf 112162669617210) (lf 112709673787531) (lf 112709673787531)) (node (lf 133603213598867) (lf 112163609280564) (lf 133603213598867) (lf 133603213598867)) (node (lf 999917328870719638) (lf 127550328922180) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329235005) (lf 909820588183748650) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 99516339626117) (lf 13691387920) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136281) (lf 9298239982621621616704) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990851) (lf 6567707497755597504520) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 127550328700988) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084564) (lf 16912449560) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705601568) (lf 1004393985764278284) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846266603) (lf 747674508521160716) (lf 16846266603) (lf 16846266603)) (lf 3473729))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 15771984011) (lf 136352864600104) (lf 15771984011) (lf 15771984011)) (node (lf 5302181903) (lf 1044957721042681906) (lf 5302181903) (lf 5302181903)) (node (lf 8121147447) (lf 8707628905994274553894) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239499) (lf 119860190797914) (lf 3154239499) (lf 3154239499)) (node (lf 4094107701) (lf 105565330604086) (lf 4094107701) (lf 4094107701)) (node (lf 138003407855819) (lf 1062958370959122502) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 97864319991858) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 98959536488472) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120780468) (lf 1080981572004216918) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15839592677) (lf 765686707470549000) (lf 15839592677) (lf 15839592677)) (node (lf 3391773) (lf 129750157590588) (lf 3391773) (lf 3391773))) (node (node (lf 1269911) (lf 918833290499489820) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 860278798225293332) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091627) (lf 828739305035202572) (lf 139104396091627) (lf 139104396091627)) (lf 3162443))) (node (node (node (lf 900799099506311300) (lf 10939924496) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745419407) (lf 900825490267832366) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 6375899196) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 91264028999718) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035172900632860393480) (lf 16643981379) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 105565599039546) (lf 1499191) (lf 1499191)) (node (lf 16980353229) (lf 1062964968028889170) (lf 16980353229) (lf 16980353229)) (node (lf 1958111) (lf 990893079265771576) (lf 1958111) (lf 1958111))) (node (node (lf 10537361555) (lf 1116991671687872536) (lf 10537361555) (lf 10537361555)) (node (lf 1126004372998078618) (lf 136355548954736) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076870068535266164902) (lf 828737106011947016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375401) (lf 1062960570519355466) (lf 3375401) (lf 3375401))) (node (node (lf 4362346513) (lf 9150449837458353291292) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 1044916484390510612) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 6789149498030877360148) (lf 7584211023) (lf 7584211023)) (lf 3293529))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 13691486236) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 81371645599764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194347) (lf 6789167512429386874900) (lf 16175194347) (lf 16175194347))) (node (node (lf 1006739467) (lf 1335320) (lf 1006739467) (lf 1006739467)) (node (lf 1581231) (lf 1080973873409556526) (lf 1581231) (lf 1581231)) (node (lf 12470512451469747699730) (lf 12818513980) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775456441) (lf 1062940778772791334) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805715081) (lf 9663873040) (lf 10805715081) (lf 10805715081)) (node (lf 65424633159703) (lf 13423296570) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 127556167467096) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 909828284765208632) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 12214255640) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 122610311200831) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642281) (lf 990866690986704904) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244331) (lf 1062977063193772136) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 127005338427527) (lf 112162266054696) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416455883) (lf 1004413778718703654) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194349) (lf 81368424349716) (lf 16175194349) (lf 16175194349))) (node (node (lf 7453250302387237781643) (lf 13087653934) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920815357227335731) (lf 9297978767246163886132) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1761367) (lf 111057050353732) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 801734196187250730) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 9297996761853464100880) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 13691781184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 127551134302303) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 8560280143281303289912) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663780156267462668) (lf 136352864600088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516151) (lf 122604674023432) (lf 516151) (lf 516151)) (node (lf 1117024664621465800) (lf 8560280116893024223240) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 3228021) (lf 10000375941) (lf 10000375941)) (node (lf 32438747488267) (lf 109964048203816) (lf 32438747488267) (lf 32438747488267)) (node (lf 130305886871693) (lf 1062942977796333610) (lf 130305886871693) (lf 130305886871693)) (node (lf 16309182643) (lf 1044916484390453268) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537279629) (lf 112163072270400) (lf 10537279629) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 1135019268364009524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 189124053770326) (lf 12818743364) (lf 189124053770326) (lf 189124053770326)) (node (lf 114852675792889672121417788) (lf 1044928579018194986) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237015) (lf 136349106503696) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 138552156946556) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315726437) (lf 8559955857719852957704) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 108859436351548) (lf 3490065) (lf 3490065))) (node (node (lf 270359) (lf 109961632088092) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 122604942295052) (lf 1597507) (lf 1597507)) (node (lf 16846250187) (lf 765688906493804556) (lf 16846250187) (lf 16846250187)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1941645) (lf 14362001448) (lf 1941645) (lf 1941645)) (node (lf 131405532684431) (lf 122607895019576) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130775) (lf 8117369124431514189862) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745239183) (lf 1671331) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864341) (lf 13691699254) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675162) (lf 122609103208522) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 891810590539431986) (lf 2105591) (lf 2105591))) (node (node (lf 48932092846101) (lf 13690535960) (lf 48932092846101) (lf 48932092846101)) (node (lf 1531963) (lf 1117024662674407536) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 6789203534629336137736) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 115454627168324) (lf 3440927) (lf 3440927))) (node (node (lf 1564823) (lf 7084387479601361141788) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 105013293056020) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091621) (lf 1062926485121630220) (lf 139104396091621) (lf 139104396091621)) (lf 3211601)))) (node (node (node (node (lf 9518817189505810874372) (lf 3293533) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 6778429481) (lf 113260167282716) (lf 6778429481) (lf 6778429481)) (node (lf 13490503816) (lf 860280998456541222) (lf 13490503816) (lf 13490503816)) (node (lf 16040943823) (lf 765693308298412052) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885804043) (lf 837759151358033948) (lf 2885804043) (lf 2885804043)) (node (lf 16174817455) (lf 113261375242286) (lf 16174817455) (lf 16174817455)) (node (lf 14430134419) (lf 122610311200828) (lf 14430134419) (lf 14430134419)) (node (lf 140754200477880) (lf 91265371242534) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5570207763) (lf 85771570872336) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 1117004870257147962) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 129757338239064) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 1044936275599589432) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 12482723864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 860280996443275272) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282196222757368004648) (lf 945830694041976840) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3440943))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 864791188308672552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221707) (lf 1004423674323501094) (lf 120410282221707) (lf 120410282221707)) (node (lf 17248952553) (lf 1044916484390223892) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887580933094851559428) (lf 12080930868) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 100617462112403) (lf 8855274923874838855732) (lf 100617462112403) (lf 100617462112403)) (node (lf 47834326425623) (lf 122609640030276) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250171) (lf 7305739408983605051434) (lf 16846250171) (lf 16846250171))) (node (node (lf 29139004497941) (lf 112163608985616) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 113262583201856) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925351) (lf 6124949611188743929864) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 1044936276405190712) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230797) (lf 131955086458904) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564855) (lf 1044909887320743944) (lf 1564855) (lf 1564855)) (node (lf 8255283307) (lf 666609714691473420) (lf 8255283307) (lf 8255283307)) (lf 3277117))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 1342130966160039946) (lf 1116998268757737512) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 129756131049612) (lf 105015306387506) (lf 129756131049612) (lf 129756131049612)) (node (lf 13724936103172250681444) (lf 6567806593440074252326) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 112710479093893) (lf 12886237248) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864371) (lf 131953475846196) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 945864779774967878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468946156) (lf 828760192534904882) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 5838675991) (lf 819740897712504856) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023577) (lf 16107765872) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852630117) (lf 747672309497905160) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 127550328864828) (lf 3293461) (lf 3293461))) (node (node (lf 778255) (lf 1134992876326158364) (lf 778255) (lf 778255)) (node (lf 680003) (lf 122604942458892) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 801717704049704972) (lf 1941613) (lf 1941613)) (lf 3342661))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049810471) (lf 16912449576) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998018190) (lf 909832140437930040) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781975) (lf 828753595465138214) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 14362632278) (lf 11745222791) (lf 11745222791)) (node (lf 7852171285) (lf 119858981978166) (lf 7852171285) (lf 7852171285)) (node (lf 68725718605853) (lf 1062960569982378058) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 1044932977064869938) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252196339615170568) (lf 138546786926616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558541550600218) (lf 136353267253326) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257863) (lf 8707664918298619166728) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 129749620555844) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627507527822) (lf 8855274910680699322396) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393167559) (lf 81370236354580) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175177933) (lf 945832893065232396) (lf 16175177933) (lf 16175177933)) (lf 3162451)))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (node (lf 1315106070263562244) (lf 138548935098396) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 15570903176) (lf 1004400584578973734) (lf 15570903176) (lf 15570903176)) (node (lf 16040714415) (lf 8560090972305744085012) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 1080953531236483100) (lf 10403029131) (lf 10403029131)) (node (lf 1974417) (lf 136351119769646) (lf 1974417) (lf 1974417)) (node (lf 133605092909203) (lf 129757338239036) (lf 133605092909203) (lf 133605092909203)) (node (lf 2056315) (lf 91267250290726) (lf 2056315) (lf 2056315))) (node (node (lf 82814444134824463330082835) (lf 9664004112) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669479) (lf 131953878499386) (lf 135802102669479) (lf 135802102669479)) (node (lf 876645) (lf 1044956066809110620) (lf 876645) (lf 876645)) (node (lf 17249018097) (lf 8560181064089500958776) (lf 17249018097) (lf 17249018097))) (node (node (lf 33537050976269) (lf 112163071459352) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658630518499585720348) (lf 122604673794056) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 136905372803301) (lf 74774575874056) (lf 136905372803301) (lf 136905372803301)) (lf 3227955))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1409392645) (lf 1409392645)) (node (lf 7046766631) (lf 1116992771199516712) (lf 7046766631) (lf 7046766631)) (node (lf 129207314768011) (lf 122606687518758) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679219) (lf 909808493555908628) (lf 7852679219) (lf 7852679219))) (node (node (lf 1206980094371930116) (lf 13087719478) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 133602810945683) (lf 105565196386356) (lf 133602810945683) (lf 133602810945683)) (node (lf 135804116164759) (lf 120952655151172) (lf 135804116164759) (lf 135804116164759)) (node (lf 70926889558077) (lf 8707691958588081111082) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 99516339626131) (lf 1117002668415320080) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023607) (lf 131954281152576) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990891) (lf 630578720528236552) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 115454224400444) (lf 3178765) (lf 3178765))) (node (node (lf 121506572181645) (lf 14630469656) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238779568160) (lf 74774576095240) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255266859) (lf 6272640659568023879692) (lf 8255266859) (lf 8255266859)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 3506553) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 119860189937704) (lf 15772016811) (lf 15772016811)) (node (lf 1695823) (lf 122607492595762) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566708) (lf 7453250308979743342630) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1171471) (lf 1135012670153392192) (lf 1171471) (lf 1171471)) (node (lf 3557187605) (lf 102266795671606) (lf 3557187605) (lf 3557187605)) (node (lf 121510733439131) (lf 1004423676470984774) (lf 121510733439131) (lf 121510733439131)) (node (lf 140754468831452) (lf 97862440943666) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 14429642899) (lf 10469212184) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184567) (lf 13826097230) (lf 136902151184567) (lf 136902151184567)) (node (lf 958565) (lf 8707610875103090622472) (lf 958565) (lf 958565)) (node (lf 3424537) (lf 120954064437308) (lf 3424537) (lf 3424537))) (node (node (lf 1319055) (lf 6862999529118679597084) (lf 1319055) (lf 1319055)) (node (lf 178127595151426) (lf 1062926485121916940) (lf 178127595151426) (lf 178127595151426)) (node (lf 1639378441600868458) (lf 828739303156154380) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3260743))) (node (node (node (lf 110510650499207) (lf 864780748316999696) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567594819598) (lf 900819992709611566) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 22549217296) (lf 105015709433912) (lf 22549217296) (lf 22549217296)) (node (lf 2039929) (lf 8560118003799113007142) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 16107462768) (lf 1187857) (lf 1187857)) (node (lf 101167217918100) (lf 900825491073138746) (lf 101167217918100) (lf 101167217918100)) (node (lf 14832853149) (lf 1004423677276291154) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 1062947376379822130) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 109963242799128) (lf 3959660571) (lf 3959660571)) (node (lf 138001260044443) (lf 131955757547606) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781959) (lf 828737104132898824) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 129750157590596) (lf 3309861) (lf 3309861))) (node (node (lf 4362346525) (lf 918839887569354780) (lf 4362346525) (lf 4362346525)) (node (lf 118210990497927) (lf 1004418175557320724) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484301) (lf 76973599129612) (lf 16980484301) (lf 16980484301)) (lf 3211609)))) (node (node (node (node (lf 1335431) (lf 3539303) (lf 1335431) (lf 1335431)) (node (lf 30239724199943) (lf 819754091852234792) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328519692063694914) (lf 122606687060006) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584194665) (lf 828743699860488212) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624270987) (lf 13691543592) (lf 13624270987) (lf 13624270987)) (node (lf 32439150206995) (lf 900819993112264756) (lf 32439150206995) (lf 32439150206995)) (node (lf 14765670548) (lf 108864469516356) (lf 14765670548) (lf 14765670548)) (node (lf 8255135803) (lf 8707854085975643488294) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161191059) (lf 98965710602256) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 112163609378880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843843) (lf 122610311397468) (lf 843843) (lf 843843)) (node (lf 3162371) (lf 945857082723811384) (lf 3162371) (lf 3162371))) (node (node (lf 85835946946058649289785356) (lf 13691846680) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11658900736126696718364) (lf 891817738707189768) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 9150666052579048063176) (lf 945830694444744712) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473719))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (node (lf 7046897705) (lf 112162668757032) (lf 7046897705) (lf 7046897705)) (node (lf 8634058123378647646346) (lf 122606955561002) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577880275) (lf 891794097865015316) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246859) (lf 981886984287633466) (lf 10537246859) (lf 10537246859)) (node (lf 6863008549520194945170) (lf 13423247412) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553951382) (lf 127558314950724) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68726792364093) (lf 1044928579018129450) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537312389) (lf 1117004867438575632) (lf 10537312389) (lf 10537312389)) (node (lf 35737953542185) (lf 9298276011418640646208) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990819) (lf 6789068426640514777096) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 129749620391996) (lf 3326221) (lf 3326221))) (node (node (lf 990879889489084556) (lf 1135043453861691416) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705568800) (lf 860288693293219852) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726091) (lf 7453232280287582666764) (lf 15906726091) (lf 15906726091)) (lf 3506497))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 138551887888424) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644899552838074382) (lf 1062954527366152242) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986798647) (lf 801731997163995174) (lf 7986798647) (lf 7986798647))) (node (node (lf 3154239495) (lf 1638563) (lf 3154239495) (lf 3154239495)) (node (lf 33538930286613) (lf 9150449851752004452406) (lf 33538930286613) (lf 33538930286613)) (node (lf 120410684874907) (lf 1062972120894373958) (lf 120410684874907) (lf 120410684874907)) (node (lf 974943) (lf 97862441009202) (lf 974943) (lf 974943))) (node (node (lf 963870385950048390) (lf 100059182333976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1116998273120780468) (lf 14631403610) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892455) (lf 765686708007419912) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 108857557303364) (lf 3490077) (lf 3490077))) (node (node (lf 1269903) (lf 98966515908636) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 1004393986301149204) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175177963) (lf 76970377838604) (lf 16175177963) (lf 16175177963)) (lf 3195211))) (node (node (node (lf 109960357789828) (lf 98966985670680) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452263) (lf 105564793733166) (lf 16040452263) (lf 16040452263)) (node (lf 50033618214931) (lf 14965833788) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528305946681) (lf 909818389160493094) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956877) (lf 16644595832) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796967) (lf 8855301948771138011194) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832738461) (lf 1062972121699680338) (lf 14832738461) (lf 14832738461)) (node (lf 1958079) (lf 1044936275599523896) (lf 1958079) (lf 1958079))) (node (node (lf 10537361547) (lf 837769590141796376) (lf 10537361547) (lf 10537361547)) (node (lf 1126004372998013082) (lf 138554572243056) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1908841) (lf 74771354583048) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 115456506265682) (lf 3424553) (lf 3424553))) (node (node (lf 10805813393) (lf 9298023790048298139676) (lf 10805813393) (lf 10805813393)) (node (lf 127008023044231) (lf 1044957719029415956) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584210991) (lf 747678906030800916) (lf 7584210991) (lf 7584210991)) (lf 3359067))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 548869) (lf 548869)) (node (lf 1400995) (lf 1080976071224852508) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 105013293514772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 765693304540315668) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812045835) (lf 1597464) (lf 1812045835) (lf 1812045835)) (node (lf 1433745) (lf 13691633710) (lf 1433745) (lf 1433745)) (node (lf 12470512453668770955282) (lf 6376063036) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141303956185273) (lf 91267250225190) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 720655664502898824) (lf 6862891436130552741904) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93694038668630720082395158) (lf 1135017069743407162) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778331) (lf 127550328922200) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 945857082321043512) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627467) (lf 1116992771199516696) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504349) (lf 127558314950719) (lf 33539064504349) (lf 33539064504349)) (node (lf 13282196226605860044900) (lf 1044909887320457224) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260715))) (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 12080021544) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509478091) (lf 945860936248999974) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194345) (lf 891794094777925652) (lf 16175194345) (lf 16175194345))) (node (node (lf 1155085) (lf 819754099167117364) (lf 1155085) (lf 1155085)) (node (lf 11289920813158069854226) (lf 7084387492795500675124) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48934106587207) (lf 122609103093828) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 801734199945347114) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 900825488254566416) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 1080976073640771648) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 127558315049064) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 8707854095871248138296) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736230924) (lf 138551887888408) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 990866691188293640) (lf 516143) (lf 516143)) (node (lf 1117024664621449416) (lf 8707908112678497615880) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3440955))) (node (node (node (lf 81373256810629) (lf 3277173) (lf 81373256810629) (lf 81373256810629)) (node (lf 58827831894059) (lf 112163071459368) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306960629901) (lf 122606955954218) (lf 130306960629901) (lf 130306960629901)) (node (lf 1126035163082014898) (lf 81371645804564) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 112710479126669) (lf 927847087293972544) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 113261777895476) (lf 1482805) (lf 1482805)) (node (lf 189121973370904) (lf 7785406532) (lf 189121973370904) (lf 189121973370904)) (node (lf 139105067180253) (lf 909820591002435626) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1677910035) (lf 138548129792016) (lf 1677910035) (lf 1677910035)) (node (lf 66524279119897) (lf 13826064462) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852597349) (lf 666607519426314248) (lf 7852597349) (lf 7852597349)) (node (lf 3490067) (lf 1044946171204288572) (lf 3490067) (lf 3490067))) (node (node (lf 221199) (lf 112160655343644) (lf 221199) (lf 221199)) (node (lf 565315) (lf 1004411577950584844) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 765688907030675468) (lf 16846250155) (lf 16846250155)) (lf 3227973))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 15839084684) (lf 14630469672) (lf 15839084684) (lf 15839084684)) (node (lf 1071978770998051014) (lf 105015709040696) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130743) (lf 8707664934791293583398) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 1671363) (lf 13892722831) (lf 13892722831)) (node (lf 4094074901) (lf 1135019268498227254) (lf 4094074901) (lf 4094074901)) (node (lf 9224371956933029609626) (lf 1004423676739420234) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 909824989048946738) (lf 2105583) (lf 2105583))) (node (node (lf 48932092846089) (lf 119852807553048) (lf 48932092846089) (lf 48932092846089)) (node (lf 33539064487979) (lf 1135039061183922288) (lf 33539064487979) (lf 33539064487979)) (node (lf 108203214782563847118569510) (lf 801715504489578504) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3473695) (lf 1062964968028782660) (lf 3473695) (lf 3473695))) (node (node (lf 1826967) (lf 900822190524940316) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 81370236289044) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175177957) (lf 76973599064076) (lf 16175177957) (lf 16175177957)) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 160532187643908) (lf 117658213859356) (lf 160532187643908) (lf 160532187643908)) (node (lf 127556839325832) (lf 1004396186532397094) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943791) (lf 6789203541226405904404) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 864780749122306076) (lf 5033517067) (lf 5033517067)) (node (lf 16174669969) (lf 117659421818926) (lf 16174669969) (lf 16174669969)) (node (lf 16309248211) (lf 127556167467068) (lf 16309248211) (lf 16309248211)) (node (lf 136905708339384) (lf 990883183661187110) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 3422773267) (lf 9297861653864642740240) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957911) (lf 1135019268766662714) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827031) (lf 12818743384) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 1062950674377506872) (lf 17249050873) (lf 17249050873))) (node (node (lf 1286173) (lf 1116994970222805016) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 860285394489851912) (lf 68723839311925) (lf 68723839311925)) (node (lf 136905372803303) (lf 74772696825864) (lf 136905372803303) (lf 136905372803303)) (lf 3457327))) (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 109963377033256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243915) (lf 1044957720237375526) (lf 129206375243915) (lf 129206375243915)) (node (lf 1153054011731837160) (lf 1062930883168141332) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1206973497100812292) (lf 864791194952532022) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133602945179827) (lf 9297996781644673400884) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038939215052822) (lf 12818513988) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846119099) (lf 7453313361573549899818) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182728842672787832836) (lf 981894679593959440) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136309) (lf 117660629778496) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990887) (lf 6789032397843495747592) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 1062950674914705464) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 136353133035544) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 1062954524547579912) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 666609715228344332) (lf 7315742795) (lf 7315742795)) (lf 3309885))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 1342130966965346314) (lf 1135012667535654952) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1062970472097464460) (lf 122607492431922) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13724936103172250681396) (lf 6789167522324991524902) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13758472325) (lf 13087801408) (lf 13758472325) (lf 13758472325)) (node (lf 4094074931) (lf 136351522422836) (lf 4094074931) (lf 4094074931)) (node (lf 104576584825608357357895706) (lf 1004418178912763974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754468946140) (lf 828760195756130354) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 3691175955) (lf 837755296490422296) (lf 3691175955) (lf 3691175955)) (node (lf 66524279021593) (lf 16644636792) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693637) (lf 747672310840082440) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 7785349180) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 900815593455075356) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 1004423672578670604) (lf 1630403) (lf 1630403)) (node (lf 68727060930667) (lf 801717707270930444) (lf 68727060930667) (lf 68727060930667)) (lf 3162439))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142112669538808283150) (lf 6862999539014284247086) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8781650092016033906830) (lf 105015709204536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 7305739406784581795878) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 14362894422) (lf 13892706439) (lf 13892706439)) (node (lf 101716973740181) (lf 131953610063926) (lf 101716973740181) (lf 101716973740181)) (node (lf 191323345494106) (lf 1062972121162809418) (lf 191323345494106) (lf 191323345494106)) (node (lf 2056431) (lf 97864320221234) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252200188107210760) (lf 11677319192) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 102816351084699) (lf 138552290541646) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257831) (lf 801715508247674888) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 7785349188) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 9150422815860589019164) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 122605479165972) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104127590605) (lf 76971720081420) (lf 139104127590605) (lf 139104127590605)) (lf 3277139)))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1597573) (lf 1597573)) (node (lf 160535408967684) (lf 9298239962830412316700) (lf 160535408967684) (lf 160535408967684)) (node (lf 1663051) (lf 860288695038050342) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 8707664924895688933396) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476770955) (lf 1134996726765027356) (lf 11476770955) (lf 11476770955)) (node (lf 131954281660560) (lf 138550143057966) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 7785144380) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615731) (lf 8707773021182350671910) (lf 8389615731) (lf 8389615731))) (node (node (lf 10134659219) (lf 900815592649768976) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 138550948364346) (lf 135802102669463) (lf 135802102669463)) (node (lf 942181) (lf 1044957723861254236) (lf 942181) (lf 942181)) (node (lf 17249018049) (lf 8707755016679445807160) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129237020685) (lf 12885426200) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658900736126696767540) (lf 105012487815176) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 132506789388489) (lf 891787498916200456) (lf 132506789388489) (lf 132506789388489)) (lf 3277107))) (node (node (node (lf 106501) (lf 3457393) (lf 106501) (lf 106501)) (node (lf 57728185999399) (lf 1135007169977434152) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478226456770) (lf 860288695306485802) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255332403) (lf 1044916484390289428) (lf 8255332403) (lf 8255332403))) (node (node (lf 86321394720907) (lf 864793393975787578) (lf 86321394720907) (lf 86321394720907)) (node (lf 102816619585683) (lf 9150449850652492824628) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 122610311200836) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366109) (lf 828755797709619242) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537312403) (lf 1135017066924834832) (lf 10537312403) (lf 10537312403)) (node (lf 31339772715033) (lf 136352327729216) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925315) (lf 8117197971152999383048) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 5906137148) (lf 3195149) (lf 3195149))) (node (node (lf 720662262378037388) (lf 16107044888) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705601592) (lf 122604674252808) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7181262891) (lf 6789149493632830849036) (lf 7181262891) (lf 7181262891)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3539321) (lf 11208302727) (lf 11208302727)) (node (lf 12550758539) (lf 1638440) (lf 12550758539) (lf 12550758539)) (node (lf 5302214727) (lf 1004423675128807474) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 8117333095634495160358) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 113263121031246) (lf 3154255887) (lf 3154255887)) (node (lf 7852171315) (lf 900825490804703286) (lf 7852171315) (lf 7852171315)) (node (lf 138003542139083) (lf 1044943978019749958) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056863) (lf 990889780730888242) (lf 1056863) (lf 1056863))) (node (node (lf 12282159239) (lf 1116978477548142616) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184565) (lf 1117005970976735310) (lf 136902151184565) (lf 136902151184565)) (node (lf 827461) (lf 747672312719130632) (lf 827461) (lf 827461)) (node (lf 3490073) (lf 1062977062656868412) (lf 3490073) (lf 3490073))) (node (node (lf 1564833) (lf 7084360458003596869660) (lf 1564833) (lf 1564833)) (node (lf 178125514752004) (lf 76973599350796) (lf 178125514752004) (lf 178125514752004)) (node (lf 1639378441399517284) (lf 8560117989505461846028) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293511))) (node (node (node (lf 110510650499205) (lf 878307490117713936) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745452199) (lf 100067235512366) (lf 11745452199) (lf 11745452199)) (node (lf 184725470298128) (lf 122607895478328) (lf 184725470298128) (lf 184725470298128)) (node (lf 70926621122649) (lf 8707691956389057855526) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1140973581) (lf 16107724912) (lf 1140973581) (lf 1140973581)) (node (lf 12148162708) (lf 918839889582620730) (lf 12148162708) (lf 12148162708)) (node (lf 139103053766861) (lf 1044950569250971730) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023647) (lf 101159633649720) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 112162266054680) (lf 6107144219) (lf 6107144219)) (node (lf 855786745484361882) (lf 138552827412566) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577781927) (lf 8560117987306438590472) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 1062958371496099910) (lf 3326245) (lf 3326245))) (node (node (lf 2214797329) (lf 105563585773596) (lf 2214797329) (lf 2214797329)) (node (lf 127007083520135) (lf 122605479329812) (lf 127007083520135) (lf 127007083520135)) (node (lf 9298240007368016167116) (lf 909804098328018956) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3227993)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 10847144912192706764806) (lf 837768490630152232) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12175256455500754599946) (lf 105014501081126) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8657969261) (lf 8560117993903508357140) (lf 8657969261) (lf 8657969261))) (node (node (lf 11476885643) (lf 119857706909736) (lf 11476885643) (lf 11476885643)) (node (lf 32439284424723) (lf 918834391621746740) (lf 32439284424723) (lf 32439284424723)) (node (lf 1720468) (lf 108858027065412) (lf 1720468) (lf 1720468)) (node (lf 16980599027) (lf 8707908129171172032550) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 900819990696345616) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 13423345728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942187) (lf 1062977062656868447) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 1044936275599753272) (lf 3187075) (lf 3187075))) (node (node (lf 85837127537679366701088780) (lf 117661166649368) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564735) (lf 1004411577682149384) (lf 1564735) (lf 1564735)) (node (lf 1117024664621465828) (lf 1044909887320686600) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506487))) (node (node (node (lf 565253) (lf 3424627) (lf 565253) (lf 565253)) (node (lf 7046766601) (lf 12482723880) (lf 7046766601) (lf 7046766601)) (node (lf 8634058124478159274122) (lf 1004411579963850794) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 8560199058696801173524) (lf 16577880243) (lf 16577880243))) (node (node (lf 112710479093899) (lf 12483584058) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061901273753084066) (lf 1080973873812209716) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553853078) (lf 129755190755396) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658419804) (lf 1062942977796046890) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12147990677) (lf 113259361976336) (lf 12147990677) (lf 12147990677)) (node (lf 35737953542169) (lf 1671368) (lf 35737953542169) (lf 35737953542169)) (node (lf 1597603) (lf 666607515668217864) (lf 1597603) (lf 1597603)) (node (lf 3375377) (lf 7785185340) (lf 3375377) (lf 3375377))) (node (node (lf 990878240020267148) (lf 810733698323644444) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526433) (lf 122604942229516) (lf 12953526433) (lf 12953526433)) (node (lf 15906726059) (lf 8117315066942334484492) (lf 15906726059) (lf 15906726059)) (lf 3522881))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 1400973) (lf 1671208) (lf 1400973) (lf 1400973)) (node (lf 131405532717255) (lf 105015306780722) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 801731997700866086) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301985295) (lf 1638595) (lf 5301985295) (lf 5301985295)) (node (lf 64325524332597) (lf 9298023804341949300790) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407790235) (lf 108859436556358) (lf 138003407790235) (lf 138003407790235)) (node (lf 909407) (lf 1044932977064706098) (lf 909407) (lf 909407))) (node (node (lf 48929945346069) (lf 102258474024984) (lf 48929945346069) (lf 48929945346069)) (node (lf 136351858475188) (lf 16107798640) (lf 136351858475188) (lf 136351858475188)) (node (lf 7047274567) (lf 765686709349597192) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 108859436351556) (lf 3522845) (lf 3522845))) (node (node (lf 1564827) (lf 9297969746852769595420) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 1004396185324437524) (lf 1630279) (lf 1630279)) (node (lf 139104127639757) (lf 945832893065166860) (lf 139104127639757) (lf 139104127639757)) (lf 3293515))) (node (node (node (lf 109960827576454) (lf 100066497314840) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040452239) (lf 112163609231406) (lf 16040452239) (lf 16040452239)) (node (lf 63228026183699) (lf 122608834625596) (lf 63228026183699) (lf 63228026183699)) (node (lf 66527500640313) (lf 91265371176998) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956873) (lf 16912769148) (lf 9731956873) (lf 9731956873)) (node (lf 31339772698647) (lf 9150449853951027707962) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353181) (lf 115456506323026) (lf 16980353181) (lf 16980353181)) (node (lf 9445859000902036996286) (lf 1062950674377441336) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550643867) (lf 864791188308672536) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 138555109113976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129454243881) (lf 891787497708158984) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457321) (lf 1062964968565866578) (lf 3457321) (lf 3457321))) (node (node (lf 12953329821) (lf 112163609083932) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489772093634) (lf 1062954525352886292) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960495) (lf 747678906567671828) (lf 7449960495) (lf 7449960495)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p30821 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143c25e431d875a0c72190c3ad06410b1610482c4857f082415f42c384120b0a12ec20704b9101e1e7840688070f3c20143ff879e0ffa200c3cf080110ee1e8843a887b0f4421e44b98a1e12e225dc50f097513a628684e889cb143427244e38a1a138a273c50d09cd3e661e88f9895bb0f3c837453f8a7e2b727dcc50f1f71070610481c09f830eb47e045d9840a176283fc04320b6050a3aac8510ea941f67cf822d0ade1042115c57904551d8e3b181ce8efb21443be47f390221fca3cdc8510f3541ee0bf81b6a0f3194483bc3dd20eb1f2c42450738f161dea838c05700c61042837c0630af2101a34fc2090d4a1a7c162506d81da03a401550698a62007c7ff4f93830e3e4a829d06920a6258c1998a2ea0a70d24829494d86920cc44a6506993262b5c19b8a449a8b062407081ec9a8715642d1475f8f821d7a69bc6a506f1181e2b785a28c0b181c3028540909f214442743359a6e350c4b0833512b9350e1a6833b145934de1a78339069625fa695cd871a7206546a24199a0d234dc0cc819b1a5534de6a181951a6d41ae2b7859ea0d334fc69881971b09419e02b8a35808601e24c3ca35130d41961e9849ea0c71c442f586cca0c3143c33683f3097d24d64d2806d1269417e1e885c90a810a362b7828d0b3d2b76298801f04590dee1d5837a946b2b741a4833314692b76526833715b9261e4c3896b0662266282ec017003e01e282dc01b00f1416602b822ca0af15dc2b986fea0ab09441bc4b0d8d4a0dea504cb2914120e0c58643c38e260f0a829c9810662264a397c80f0e5d4146191815700f9413e102856f0451413606b827486fb0eac1be504b87561a941be504982fe06f2381c7030c961b0a823c0890b6202ac39a8ab6a08b15242c650438c26183c2a04ab78112093a551c4c3169d0f6e2a483da92f716c40449027049e1cd640f8734865f0cbc4bd8ab715360d345514ab786660cec55b497b865e25ec4b8833512e5410637686e30d211e261e585b70f1240fa1ecc03907b140fe047824e8f97203c3e5503d821a00ec1768fbb0e9604c23a6c80f0e9940ee31686270dfd1d3e3d9874ea07314b429786b0a06f149429386b09f3f15e47cf50358dde1bc41f68466a06715642b786a0a0631bcc3778225050540be2fe83a701ae09ca816c85f10c220ca815c70707711b5606880c5017a1b5402d802aa0530f1c1ecc54f07b1409e044802e9fb315347ec50258aa216c40448fd320470934810c81f0ed9407e350870f0dfd40761e785110a1e101a80cc6850d0e1bfa3efc5b7011e155401b87df1fa2203c3ba47df87961cec3ef9018a037023c1265019884211c40574f898c6a042c3298f8905511e4e42c8792a02f039c0835015847608cc73650138aaa15447ba5011824e125a184c3a50611403e01983d900de403634987c4a01700cc1ec5009879e0174078840684570814031827d0455401e1868f9e8873026421c5005830205f421c50038f6a1e2e433878a83af075c0f481068eb721843ad46a18d421a7c2a050018b82185a7ffc20504553ff604c843a9f3f08147cf4ffb87520f0a7fcc177099d3fde2fe821b04e911ae28880f108d53fd604c843c9fe71a740bc836a9fe30eac35686050dfd3fbe28683ab0d5e1bfa7f6c5930d1107063228127058106fe0df81d103813f562908fd50bad3fae16c810b02652b661a4833715b13fa62a582149fcf159402883ea9fcb027c29985310a5a09740c1802a9fc708cc7f0c2131fbf01c4396c76f0d27216c396468f8d261b943474fdd9f8a1dc27edc23f042500be017882b81f202ba391c7c70c3a1c8c41585d29f971c7c3e147299e123f2c39443d5878e0f527ecc6b90bad3f5e2908fd5904e21644094fd3806e085a7e8c2e9042d0f761e383dc9f9f16c42e94fcd8d7217527e5c03f1e113f261ec85d71f8f1f1c7e2c84d10553f0e1748fbf8d72194a3c1cfbf0f051c9639288470ca51ca679185430e52085c1748ef88e530f1c2a187750e521f2c1ee4fc18ce2056c19047db8fb63efe42c87c29f7b04340994fbb8aaa0bb410b4fb98ce2056c25e4fb782661d2e3b988310e953ed60578fb388e2174a7d8c7db10b21cd2341c14d0cb205bc341875710222152040c6a309c901fe040800f00fd3eb61e88fac8bb315bc189805f045917562ec85150ba93ebe7d481429f5b1724051843a9f5714642c54fa98232045c0f64f898f262164420446b8c2a11aa36ac1a9035e02f40f681171f111b4e36986e30da93e2610280d3005606a40d78f889f4f144423547d7901e1f5a3e7c8590fb51c7e38f87ce903f21643c147958f2a1f723f7c7250fdd1f462af83e88e431c8440f47978e4a1e5a3cac7210fa11e2621087890e521f7a3bcc8590ef11e163ca884d0f093e9632684c70d053e8e0aa815900553e860ab815300553e7e031822c87770e841dd4f9d85de046c160432f9f3a3e7c1a3832f12fd3e7e7ce8add065a26627cec34106520cfc4c34f9b83a6076c0de4f9982fa060421e4f9182fe05f47c84f9783aa07740de4f95861a0d727c6cf8f1f2a3e326e5cdcb05ae379a7cac2e305923b6a7c9c6eb0dc6095c1be4f8f85b63e3a7c6cf8f1f193e4608d802b0a760b0a7c7c2e9059e3b3a7c6cecb05ae3c027c5cefd0c3a3bfa7c4c05f03d90f5e1e383d69f0f00c401d80371a55) (ReplayFast.packedGroup 6 0x196c19d8680a28b0cec0a5865b0615450e4d18aa395462d228a0c15b09810486092812103d944fe24484b896271a6c34c8b12a27b07e41c78707067e0ee289dc3ab02fe07b2871c0ef0c12438a890c17f06f9033627e80cd224200aa89ccb7b128a11c45b651378c2a03c42365075a0ea1932843c0eb210d44560a89114a26b02fc214844aa26705740f65131858e446c7c647a58f4a1eda2d3d00304e516962d285230b4d435e0bf90d6a25f09441be479f82a2197c0e7879f061144b624484bca2571ccc3aa8168843f012c10f5129825a07c40d051278d321b12884d109034144960a9831ca247086414c8324a24305ec09b81b8a23f071c1b5511d85363fca3d0c1510f41446e08d82bca233056c25f47a18a120e8c32f829b06121e84370511787a60f4427151158cbe0c22889c01b028544460a8865f1fc5443e1618320a21b07747d3510b90c6068a884c75d0f51441e3d987a8a20b12247dc510380720f74880c0af21ff1cf43e650fd8e421f1287cc1bf1f2e06f487c8106a1f7034482450f9808601d486a416f82de0ef287bc6ad04b20df287ac0431ff200aa879c04321e33fe403c50ef9b0a08cc74050ed8eaa1ee41de44a98f6605dc34c81cf09521332875c3f108d143a66c482331d09439e3ad81a2a1cb3e7c20950e387e211b2870c3ed0815437e1dd81a321bb1d743de50db89f6114a86cd0ab07b9435e128904a86db05d41b650d582f605f4015436d87160db2869c181037943460bd81370375433e37286ed0da143362eb873d105d432e12e8266a19319a437f50c78c7e1bfa862c60304e5430e0ff9048a183163485fc7210edd42067cc846e88a3420422850bd8b8e097285dc6ad06f942e60ba8383034542561c89094a16f1bd414150b582ea0db634d836ca1671c1c1dd90b18d8a42be40e87b68ecb1cf43b240cd819a04f40dc50ad8e4220a2855c7770f9905be3ab816ea1533e8419150a78d5e13a2852c5e70a81428e06180b90055428624484e8a13f011406948638ebe218a84ec4fd0935426e02b8ffea13315bc7ff5097829a05ba84ac7070775424e0c084e6a12315e4202508f83ba041a846c17709da133e34c84cea1171544844d06f1fba175a843c429014942160c586af09cd420e1f68468a0fb1bd425f50558e1a0eea41ec7450f791efe3df883ca0a31c743e147578eae1ef2826c29100fd40ce3018274a05715bc82c501b8fde1f22807c699099904ce099800b0165402e06381b89ff3014c02a81ec9fdb15b47f5c5590b3d3f8e0e788169fa3154c83c4fc98ab241aa7e1c4eb09453eee304862e9f230fb425f483f8d3220fa6a2c1270c8a0b0a36ac0450da9261e1e38fc890df081483e486d875a4142435c3c7201d21a60188fe28d07130c34148678aaa3f0a432c2091f2121862868d4487b700cc1ed4789811e1e2242fc3a72099216e1d79054866b0cd44c34859840a40ca428c3a1205521361e3900a908f16dc80d483f8a0e3fe23e8c3c90fa120e601d8fba906f15547e84811807a3faa407c6631fd9201638786ce877b0e841de4273874e09ca1f2c3c907c90fae1e483ea86170e941854275874e09d2137c3a704dd10861e58420860f0e941834271874e09c21dcc3a107710ede1d083b6876b0e841da47c1807a0f5a242c3cd09090f9e1e483e687d30f241f44481879a1202241c3cd0905133e28384ce8997141c26547478f821d1a3dfc7c10f7d1eae3e087aa8f431f043d047918f821e423c0c7c10f01073e40881ce822b204408a475d90221d723d9c81110091d1640887448eaf20443ab400d8f6600323d8c7b30f611dde3d987768e7b1ecc39e47318f661cc2393c80f0e4d2036407880c8ff7203c3fd473b901e1cea3f8c80f0fe120c641c88368fc320e43f0478f90721e3a3bfc8390efd18ee428863a8ed721443b5481d90c2217a3ffc8610ffd1e9643087a49027219c409472b90ce1caa3fec8670ff91e8e43387a28f33219c3cc481b9062211a405c83110151fe641887f88f5b20c43d64809909a20223f3c84d0fcd1ce642687388feb216c3fa47e590b61f923b3c8590ecd1c7642c871c8fdb21643f646e190de1b8240cc8690dc1205e43686e0902b21ac370481390ca1b8231dc83f0c75159e40e85668ed720642b347699036159a290c8150a411d9e40985208ecb205c29041cf8ed2073a3b0c767039d1d1e3b581ce8e671d940e7472b8ec2073a08ac747022902463998090801b1cac00647278e4e003238ec71d00194206229843ca0bf15347e8436b87460daa1b6c3a306d9133628384cc895f1424257445d8a16117220fc3cb083d108e1e58422883b0f2c20e4487879a121a69bc3ab1a6d0206286808087870ea41e15059840a416281fc20720bd2c361d58b0ca00f15e480350318b6e40fa076c0ed206140161e8900488730f4421c50118c8a40427fac3d11fe941be2a88fd29fe70e8c7f94ffd87a23ff27f3c3c91fcd0a0e1d7828288df144423744e18a1a138221fc3d1087d10de1e884369f3b08247ce44698a2211a2233c51108cd11b6288846c863f0eb418f4323875a0c8a192c3ad06490dfe1d5837e86f30eac1bc437787560dda116c205045908a61028228845f081411742bd84120af2160c2090581125e1e98496844f08141134405879e1012260c50f098112fe28784be897b)) (q (ReplayFast.packedGroup 6 0x44c31c848698b3002c1544c518886461a046c70b0779013e046804f00192ffe13286cc8a0314042ab855519892ebe29785270b452e76009802101a52e3e1ee8fc70ba514062809173093d2e360258c8e8fb318cc7df450180020eac1d691bf223618c416382ef0a022f04633823104221dcc40d8c79198a09944338cbe8fa30a542d04501875a0eac88d82c7007e45e41d683ab22360bbc16385010fa21f64631867d19091f6601f90d9106d1f4601f80010fa231d2280c3ad007e0eac88d82c7000214043e8c231236d14061d683ab22360bbc16391bf0c62194463a42c98cf61942038c4451fe900060388000845f1324211407198b22e34280823f22e246d45c74001971a152c62880010062084c3b687750ede1c7c397872100e100063e88b8d0a9646742808b9d007608bc00087d90eee0b24108422f98b214041d683af18ba2ebc5ff8057237e14bc1174b9d971a152c28082130eea1f2c1ee8b9c98a331642808d0f18a132e607c8ba080e3157c026858b00e211c41f447d18b9a1bf4375919d0c5e1f442809171197247227eecfdd0ba546ae02691c499730ebc1d48baa993b18742c54c5998b2140465c8b9d171a14046878c9d0abe152c11f804d235532e662c8b8d0a9632e411f9161109932e662c8b8d0a96140465c8217059e470265ccb8d0a96436262cc501007e470a000c501171a00c48d88037007e00043e88d0f193a2f0422291c519452e36280917117192eae0648296971b2eac8ce8b8c975746745d580310a0232e4109821704760b1c8da8c59059e46f265cd19d0eea1f2c4268cb8805f1cec01751cd86ce30328e5c55f0b151e563ca8420a3931bf437583af0752075c3178296a38f0ebc8d1c3a903ae0a5a806c10d02611f4628091930fa133a629a825c99af02240458c39234e328a647c03307ba40340384c438f060f723e8c7d1171b152c2ab8cb88fa3140416487d122e22e32399c79b0e652e366878cd719722eac026803f075a0ebc1138229236a0064296855d18b20eac1d7825d1886085c647876d06ce207c38f903107d233a422a843a8fa3140416487d11719430629685f68fa314043e88675075a0ebc8b882290aba3314860823f1765430601f91c68fa319d41d683af22e208a48da855d0fa22e5c626823f2182468a3e8c03f0fa2471e10a876f0e4241125c6c501059247248e382c923721f4601f83c707560eb41d7823f044e08a48b891b5236200642968b8f04ba18d45c682170eda1c7c3b385b70fa1471e28091c70a02472c8e18214a3971dbc39085011a1e32742af858d075a0ea433d836118cd472628082c9231633128e3c23f1739471622b83e8a38700c45ce51bf87560eb48ddc11b05893ff62de8ffca2fb45f450e51b3809a01ca1aec675065e0d7463342c9858e46cc1648c4d23530b3c63c42c9858e46ec16782c9237e00fc1ee91a9238345c45c951bfa2e246f61d683a9237a0d6463951bd847e2e4a8ddd1b318b2459411f9171171d314662891b587560eb41d791b5044d46e601f91b7a1b208528dac01b058a14bc11451ada35a084a8d9c3ab075a0ebc15f82bd0a5e006c1174ba1811202ba5ced171172d1f4668783ad075e089c1149171009200642968b9d174210ec22a87d0a363343c1d683af0aba157c1178057173946be38f87c3109946b601987750f9640a28d5c2130eda1dd43b7871f0e5e1c841f580730b1a130c65751a9806245828d3c3ab075e46962e480a304b9468e01882d71fd1468685f858aa33f46645ac519da32614028cdc5b7084146665b084c313551fbe3f787d4a32f152c8608fe8a32b130c4a04d238a16037c0e74d0f875a0ebc682c57900c608ba637cc6f1a46343c33d8d049a4719fc33e8d2298df31bc639867918e9464e1d683af209d46462cd86889feb16f47fa4c1f8032034a280c501058e307c8c7c55723153ed63b687750ee21f3c39d8fc51f6a10828c6c0310aae46228c5c03f2313436410b518789a23fd28c2c059080945de04580b2a2eb19e4328517387560eb481ec1270c8a0b12618c5bd0bed309e392877298373f142e84c17841e304639c80ae981b000c002824f0f0a0aa2370c7910dc12abe1c18aae97b7022405949df86ce275e2d88ab68e731ce43b849d593ae27541c289de954b19d41ae4a9f807e0f5a54cc63902261212280c3ab075a0ea460b85011822070488d9173184e2f6c54d8a1d186240f41a4917493a7206c3b94501875a0ea48bb8c1718360eb41d48a9b07562a6437986eb06ce0e141c18c0d154a274c13086d10a022a7a60bc3ad07520d6460b51838c6a19428c0c5550c6a45fe328917990961ddc10b4c17a2f20ea460b917da2fa0cc419b8972a2fb256c1998a20a2f70eb41d48358a2f345cc60883ad075245de164917586b2305a8b9c3ab075a446c5ed82ed186145c61d683af22df015c113516da2da2ac41c28aa8a2db0e241c78af4a2d71e643da5169969a2d1c2388930a2cf2764560838b1551459601f916387aa45868558212a2bf125426050c78c86431a8aec69b0d89456e0ed84e8813b0274049844ca2b3031c0fe81bca2af00c411d855505c61cb6039872d04294556387868ca2a70384071802a907b20f41de515182ea1a6c1b5514f8bea1b428a6c66f06490fde1fb85930815452e32f8151061545263cd87a6a28f) (ReplayFast.packedGroup 6 0x18e416b8bd30eda1d9c2db826118792fde02786f103c247dc08d826106fa152c01b8bf70eda1dd43e583dd194e33246568c55187a0f2c3198c718b6e1d9a5fbc0370a96084c5e98bf7047a08d41638c77238630d25fbc0370a96084c5e9823d046a0b1c17482bd18ca0c3460e4bf1a1fe0f725eec04f17e6022c5ee8bef0a9200e41ee87c30f9e115c8b8842119ca300a5eecbdd17dd11fe38e847f0ecd2f760278bf100721524288850f15ba2f7463883dd0f8a1c8411a8c0b0b1a19e45fb4ce58b6e09845ef422f845e128a638c50f0a2215842af8bdd15ba2fc262dcc5b0cf619e46384c5b9a2619fc63b4c558a1e14442b0855f188f308456e8ca08a43015c1868277044d08be62d804f0dd21bdc344822f194e3324659867918aa308462385610cf2151c1e584c9195a342468786310a421c84668c2350b1931566648cb30cf2151c1e5850f0a1a144456e8ca10abe311c2648cad07a640446848c4f1a1e18c43b3884105ae1942623c50d16f108be62d804f0a9200e41ee87c30f9a1c7c3bb822f188e19e466882351fd20b5c8ff8c5499a3013c287851118562b742058aa3185633947d990df1749311e68b8c469547143c2888c2b15ba3342117c04f045e15842af8cea845f013c68980390a920f743e187cf19e608bc3e687310e3e0f1c623849b1a1214bc69083df0ece349c61a840b15463ecc5db823f23653ece021805700f9349e2868fe707d2130c20c89b49a43143c2888c8519c1345e2a4851b0ac2157c67580390a1e14441ee87c91036193435d8c1d15ba31fa675c50f0a2230d456e8ce0988f00e42a483c719d633cc1ee87c30f9e08bc3b385af0b6e34a41308c469a1f144420c8b6c9a13143c28691e4845f143c286851f0c6208bc8f28d0099d700e42a483dd0f92206c675849a99f3046c1614ceb8a92143c28683d32022047424b86310c9a194435d8c9185ae312a62dc04f0a1e143468e854718b632dc6488cf507a6404462b8d030c6a19e465ec2d720f1324623d849a98b700e465b4bfd83362fa25e9c54b1fa52e1e1e383d90f861f3c2d791710f8e3f143e6873d007215147d99188941f1f3439e80b2902311048ec4637888610e21f4c0510aca0fa2027ccbd007e349c2a983dd0f9a1ddc8f1850f0c6e013c68484c31a1e2b22027c637009e11ec24d8d270c96478c2878d0909862d6427d8b768c6f349c0278633240e154c1ee87c910361f3439e864d0ca218dc4088d210d723242408cd17141e20441c98c90941f1ba437b868916c12046223844117a645dc67546378a1a144426484ed0d6e33ac69091d9088a16f421f8bd3010602ca027d2071a4e154c1ee87c910361f0c3c987cd23c62e1c28785050a1a33e41e9901118b618d40278bfd0932342468b86370c9a1aec64846379a2e349c31a91e30de21ba428784c316b218dc325914f16ed18de2878653159213b409f8a0e809f18d43a78553078e0b64408810b0ca619440f881770c6e0aa415384ed099a0e2c0a58801100e1e6c3d58747228a013c85a5207a3c61ba437b850d1a121a245bc850f0a1a130c5b95205869e1a0a901c0592039480639287c8a3ff47dc24d51fd8a6a125a8fdc50d0a2247e605185c9087d47ce094849ea3c732f469385530dee1ba434491e30d6647cc1ea87cd0eee343e1638d0ea3c747e48f186e90dee34243449198a3f347e427d89baa3f347e48fa89baa3f3345c28691f523e207640f08c91037a1af41328d20a3ef143c28691daa3eb1bc437486cea3e726ec4bc864b137147c64aa89b509da26ea0ddc13f037547be06f90c4a3db131c3fac7f50f8947ae06f86030b4d47a638683b6a3c7143c4d950afa15e1b0a551c6750a1e2a8a8f0c8250f960f525e6c05715ba010c205807c979347845e68bd30a921ba437b8bd90d1219e48f182c71792479e01f90789793143c28686310c662f248f2c11d092d478e56782e9177d47865dc8bd3007a15241ee87cd0eee2efc1738d0ea3bf0c341ac51dd89862b228edc3d320212f1e148836297772f1c56e8bbaa3b3143428891d78b7a10da8eac0590801474e357818b06f947461c8838b13152e3e2a78b8e8c6f18dc34d82a8a123018c84851958e2a1a42847d0fd0b1508de33f82370b1925160e8908e8fe346544a244858e9a1fc409884c30909473e2b790d8a39309dc7ff422f811608ba69dc2d705da34ea7dac08b0b5e3ed28e2c56d0805470e18682bca3831c5434491798dea18ba7ebcfd722f146f633c84c49f7b0bac0ca8fbca36f14bc11651b18b7a10ea8d5c6790b0d46762e4843ca17f42fc1095189811602ba088c3cd0222021c38e51878b5e45e630e85d2a2e3022c2d78420a283157c02683e8a1bf157c8d550d9861a08b27fac6a50d99087e2b0821e9a6719c48a04c8587fe101c02c8414989300dc0188d32981b095c0c3837697cb044c16782a918ea085a3cbc7970a2e08443b6881f0f262f923cbc2a5181a1e5c3b9820e8f0f00ec1b3810b049e1e1c40f87970eda0aa428b821697cb0a94151851f0016093a5f0c501190a2f848c782cf05aa2f925f0c557007e2f8462482e723113efe2ab8d0f807e085a642c501178231340008beb190a0bf463383ad07520bdc1ac4c8582160b5401d8265197e097c2a88c791872085c1b3876d0f260a8a63ac7930ed931760fa90de890f))) (q (q (ReplayFast.packedGroup 6 0x7f4615520989fe1b3a903c2ab161a19660ed83248613052c18444af8cb212ba8f1cfa902b9477637e86fb0dea0c941b781eca3b30fb430b51c9824607b2794c6bd0d723ca28e2c0310a3601347ef51c382b60c8a60dcc1b0ee1461e0fa839110a145d63ff87b69a7700dc5d087390425071609681688387060c61541a79a76351c16a8d6e834b06940e181a682e31bbc37386cc82db05c40e2816ca2c30bb48c7515f80be08b28a8cd450649453e246802aa233018c7ff50fd89e2122424d50f98022006403e50df8cb6052c7f150b980ae015419250b582360b0205ac121092d02c605a80030161425620480592389423e0fe81b6a0f301642015077a11e0f72822c5270a460c3486c801b05891b5610286d497cb18e45f2478785a21e1a3cfc5090f3d261e2a789869a4f19a469342c98a8e0b22639c1fb18e540462a491b8993b151464e47d985d61f627c4c2d91f11333e2b48cce99e7152c6795003806e084a7dec0351f793fde01c83dc9a470e9c6914fe9874e3fda10fc239043d312601f8c489fb719a48af4fd787164542617c1f521290f661e383d89187025c61748979fae3f6c4618383112d3f6e1c2839111193f5e45b88d50716223a7eac54910993f4e04485b104993ede2a983dc9a53134421e4d278a7a14ec7d1802b07ea12fa690c1fd21f1345e21480eb08d13436338911899fb15a42b586fe99d715bc8e443098cb60c22671c25123a533760c084e4880301842004ccf8b7215642a04ccb8ae2100a65ec05d03d931ce1da900310bd31c60fe80e303d931ae1a98228988f000411a823118e530fe86382c29857144407381ec82d707e40b54c298cea450a612cd6b059e360a611c60d0a81306637386ef0d9530563878688981f07f40639016977707fc7fd4bb983ea42e25cfc03b1f6e0852551c04115452e2e16a82e718952a8e02b87d7820201e204bc0970dd21bdc2be86890fae2d3a425c3df0815025e04b83df18d51f5e61a867918550f6e13b837c84c71f5c3ba4097812e2e2c11f854b0a1e14341318b9f07a6404460a8ceb0e960b5c8dc4263879a1d2c04b8b8b00620f6c13187cc8e97143c2888c468a3700c468b41318e9604c2131c7771a2d025e60c85330a6214b4289850f0a2215f467585470a36098c56e80591546308433c884b0252025c60a803f1979212e675851b0a1e14345dc849f007a404483c82d91829025e1e3800717722eec021811b17e600fc0158c2507ba025c3e18c71181d146e287850d0c6618d45cf90111829098e6758547183214bc29685130afa146c425800717722eec6848bf3173e332c1e687670b6e16bc61f826319b9212e67582ed0a8e2a8c8ba884b0eee308a28dc5471082146c1768cfc984720e428d4c19984630546148c192406144c2a5823d194200fc551867f19c5308e9018c2300ae079c37b8299199e0c841164ccfa406308c82c851b19d60b646758547184618d46678793108233f68ba8aa298d715f4205451b984615f40038bb917be2eea289c57d0aba15842af85131716480c611851b1772102c7d94c29a40631aa28dc5610abe144c5c5851b0aba308c16a82e1182a30a460c4513847e144a62ac497093d147618682c100364362289c0310a3a144c1ed8c548a27144c8b04c158a1e144460a451b8abe158428d8aa299e708fc10a4ccf85f60c34629810b054d146e2af856119d6146c62a4c6b984630a602b90d88a3719e4289851b23cd04c601d8130982b314c56e8c14973f143c2888c2915ba333a5c5c50f0a222e7c56e8b8a9833143c2888c6b15ba30625ddc50f0a222eea677c653007e41da396c04b0e5933962878c03a3ba25e25e4c00704ca2f225efc10120cd2ee60038bb917be09946014bdf97be33925f9c50d0a22026421f4bdf8b5e16c45f991fb17bd33960278bef0a9600fc3914c819a52320468e4bc997922f12671c3cb2089320635e8c9a984f18cc3284bfd8042050a434c04b10d12f363e6873d17411c8e39183dc800f001c8fd8bcd17ef029c1334bcd806e013c2a58bf70f9a0f745e64bf78a1a001c28885bd087e00840418011102200dc027873d0eee02cc5e982c7031e050c5fe8bf8979b143400385110b7a10fc0418811006e013c2a5850f17de32dc5fb873b0eea084c68b823517362f346104bf7806e02cc0cd8c7c97bb4684109464d85d22f4a2c0c11b028515fe22b83e8879743f41ee422f8f260a92003c22f17ba2fdc61386f70dd21a2432685af000e013c2a284990afe0f2c3b687750f960f746568cc918aa18cc3b3457f809e19342a28007042608d42d783cb014e1bec374862f1902113482f8ce30c6633942c0857f16c933962a28fd699c712646414c818a8a33ac8c38457104e1f3c8b84c27800e19340278cf31902126467186330a8a1ae482f82e9184d001e01c8ca7007219342d78007009e151424c8c55195a33243198fd5192b1ae463e464d8c9a00e4661464d99de022c24c8cfd009e33946618d291a1a1f343e485490c6619e439e881b0166194432683931929345e2a58fda9a1f152c1094ce5809e330c2a483dc97ef08bc5ee8499006e013c2a58bf719e6332404583dd0f9a1cf43bb80af042603d411a823f186a419c5db4bf7806e013c2a58bf719ca0f743e6877717a632461748c9099cb013c2a58bf7194e32b462a8c4f0796) (ReplayFast.packedGroup 6 0x1d5e3ab83b4a637015c9845319814213740c653179be2065471b53158aae46e2989c18706f94a4e7ac82351d0d466e73d82351e7545ae7b982351d2938de6ff82351c6d37c66dd82351be1039614a80e493730d2c4dc4199833208fc97f8d2b261e0654700c2331c013a6e1c18b089aa3354411f82331d35039637786e70d9a03948a5c5f5167d0396072817097ff15cc1144b75850e185a072c6f5252630542b4857d25de0d4c19386ef0bea16e42e6919b05222ffc2fc92d3128a0a1c072826106fa185c9398f91164a1efc5778a93162a2dd4508821b0706452c8b583b48f7f1efc9714adb95b60cdc4cb53119cfe08cc6c152e19cd608cc6b84aeb8296053457552d9a5c22cda8cdc6ef0dce466c3664a5b948a296c1a68962a337466c2fa8a50a337466c97792938be248f420a523b855634da8cdca5705222ffc37786e70bf2466c2be86cd0b9a09844a280e506fa49cc5248a6925ee41528cdc6ef0dce1b3437a8c15050e4a0c2f885b905222ffc8cd923b0c2e15c4209523ba5a61bd43088361064a0abc1048540a33708ac2094eaf8b5e16c47574fdf8a9601347ef4a3192ca291c1998a309aab466c11d82311aa9466e6bc82331ced369e6cf82351a9d1cd681387351fa514de29b8e9f0466369a29bc23f046a3552072c1fd25a625140839017211e06f40728537252648ea3dfc7bf25b13696047919a9aa3354411a8da4a61f08cc6e04e7984020f0a69cc23b046639e2696cd2d046a34e2985d30b06c129864b28a61069a291a5ffc6ef0dce2ffa986c2f926170c3417b4d778a963e126a4d30b1a9208f41188d529a9335246bb530b847608fc1198e74a61315cc7ff53078ae609f47ff4d49846a3522982c0331fa14c0e2f88170a5e708cc97953018c6a194a97fd2ff1b0e08d46a552ff846608fc74144218fb6108297ec56925f715642d052f99aea08cc73852f7949227241c18a3ea5eb2c741a4899c9cb308fc1198e58a5e7012c7ef52f18a8a153c7b552ef8dce1bd43464fdf80623f7c10a52ed88be400294ec2092539305e0448c16a59b00ec6a04d3b8aae34ea866c5b10112433405750ab8a9e404a679cd891eae3cf40198fd5215633ca939d2cd24e548ee09a923aa5d707e44d14bb994022ee458252e983f2221246bc45711ad4b9e2a58d3aa5cb1bbc37a8646a5c71c341de52e1965e130c4cb52df8aae4592904c6ef0dce482296ec13f05f14b6e0ed80a4a5b31c3431052d78dce1bd434552d5884a11a282ac70d0c421efc82a52d383a6078c08352d18dde1b9c36752cf879e1032966c1f903ea2552965d2cb070a0e444f552cb962e0e0c50a52c981921132963c127093d4b161289120a58709441598d36a50b1a640bb84ed0999218e43186c4856b1bbc37a802b256e0ad417b811d0c8d2c6e89685029433061494249ef94320e141c889ee943328641c18b1aa3b315c48ec492b920e24aa960c6fd0df6170c12e9295013607b295fc4f30d95248e09f81be921304fc9214907920e24241c5892293fb0e1c1c489fca57b036406b8a8ca577487c8a152b98082034a483c3850722241a95bc5b9256b17c42a0529da53a00aa959c5eb02e1499e155926706f54ac61fd8064a55f13c462a52378dea48dc61152ad89862a3a955c11d0935307e0078c1ea5530e244f352a78b62261a952c135036d488e01b9222a5470e1c57a52a18556303294fc2af05e14a7637e86fb023e472294dc25701494a6638683b8a52f351424f5295813e49ba949c5330a72185a941c3cf250523064fb8afb07162ce244ac8d1112a0e0c46052918dde1b9c367849905ed4a3e37786e709e61b3a946c14b060d4a2e1c289e6a5132dec4db84c316e94a1e2b88406a50b1244274528387a214dc940c0e708d149fe3858b349c2f0b5c70b40e381c6019293ec04d1fc300c47f0527b891a12f293cd1db093949de37e86fb1f5d49be2e1825c9d9734348a14b3b81c6055c0324afd8a4649ba168c2d11d9d27e659d89f907162bf216ccf011c360b647654ae1829a052c570521fa452487a4f8c381071a0e3c4f8527583e204b48845273932e07c44fb527180320972937c5250c2d49b62768b5c991f153c64744938dde1bd429d8647092600aa29bc5310a6d49ae2e0843aa4d3025404981eca4cf076c190526587a6126a8a7c3d3229d498e0ad92270649498691382f68fe71fcc3de525f80aa057292ec48f0319337627a8cdca4b713cc0c64c85990a102a92cc21b2295495e37386f5232149562b485a0a4a714bc29a8616a4a30cfc5674d2382ea348a927c321063e055c7ff524b8dde1bd415c924b0649493624584bc8103076c04045378a6e185a925c1db06fd4926247842509c1491e0228142a48b0aac1bd524389fa06fa920c20504120c7a91fc7ff103148f62b4859ea4771bf437d81ab0276454c0f651099fae0e2c0ba9108a47300c47ef851aa46f0fb490e4c238c22308a91ac2b306f533762478cdca467191419252318dde1bd4917c48b0c8d48b6245922b897a12e40ac8402a4530f4c1e784b8a44f08241e986450a8148961578320a447154410952218c8a127a90fcfa3097d487624584b8a437122c7dc521981e607b290bc69902ee1b0c431c8630341485627e8452a427056c19252118dce1bd4344520f89d60692906c05908d1482e15582f69857)) (q (ReplayFast.packedGroup 6 0x147c3248986883f14942858507090603e45ea8bd7083e023c12f8c44975b150c4268bb1007e40a25d3c7c910162eb45d88781174d2eb601987c910161f343bb8bad0f02417c6454bad8a0e346427786bb192505962a18bad02ca34544268bb50f9203e44058bd10f02099468f41658a8600cc6198cf70a1212645fd83dd0f921fe40b28d0697cf2f9c0844c0180b2102a5f3cc010a86142c2848c99009201641ea87c30f921c7c3f6880b07ce12043c08ccd19a612645f34c99993228d45f3cc01007e2a7c3e6877720be2a7c3e6877710722f9a600cc99153e1f0c3e687770e3e331c2ac8cd9146a20e46004cd98a161424024805907ce336a663ca9f0f861c7c3e687770a16142441c8bfb146a012402c83e719b1326607a8543176930ce1ee901b09012f5e68c8bd519da314467d4bb58a1611d43f383d48fb306d45f687d918f5215e016804517da0bb480644818c66141c284848090a7015c67547818a0e1e023e0c6530a3e4222340c5070a1218cc34090288f031adc2774681a0361202263c09301323e9a20ec50b0a0e16bc20e416582c6131a084ccc70212302428585091866059468887c10f861f343e487c50e3e1ddc3fc87e5098e1314239847502c61a04692858520220b9c64c4681976a4d9c07a86df0dba1b5c284857d08121a0403c8cdf10ae214c0208fe70f0220c45eb86210482488a0b2c1091812344428487c102ca47b2619cd110212302428585090f821f243e287f90fca131c23a816301ea01fc5da4109998e142c284855726d22ed40848cdf009a46bc1f344838a164d92084d369176a4d846198063079e08142858507153e1f0c3e287cf0fda1f9423a80f917ae0114084802b0106026420f8cf08213141c2848109023a120c67f53698086142c54f87c30f8a1c7c3f2847501ea01e49b3c50b0a12012402c83e719bd4d9654f87e708e94d8e163918ea6c308cc96f4b8d84662e329afc2330062084c3ba872f009601ca153c639054d1e5e35c854d0ba108be11882fd041e1e5c3b6851f045d4d762388ac6a6b746947d35359875a199c37f50a58bba4292902c1f700da48128cec0a323394d560319354a6af16542c785409c270bb416b8e12923725d4036891aa6ab15e420153538cda12fa9a8c52d0a4a168a883d10706d945fe2aa917ea69f27140368952a69b190431e86fe898319a437f864109814d2e2b7822ca69307c40f98902a68f2674496806d14a14d1623c87e78fce1f1a924c6a724914d0e2cd862ea68304dc09e906ca067037c81946038c064cfe10d885ea67b06843ad87b707694cee33186610a814ad62f092b4a6731994344533787da3e4499ac1e308d94cce2cd9194895f053426184aea663164c2cc86a08d971c3c365532f87da44da996c02308794cae33284bea6530e4462e47a186521e82993c5bd087d4c962ba86fea63b45b498e5323840a0a0a85bd0b706494c860fd83baa63b2c8c1c08b068dc3142c1d386030dc209d202ec40500ba3e9a03dc05900f54c4e0ea81dd018a423c952813b22a54c1e2e28436a5fb1b8c376868ca59716442cb86a0a2a3056c6868fb9090a4542961c5950b1e1a8295bc4ff0da54a762b684090b414a0e2ac852d0b7640642cf49c1870a2702530c3cf14c149fe1a48331130949364e18a4f071628e250bc385142d230696588c0a44b2d4458f8391140148762a48ff68fb315343ec51c384ae4c4a855c5cd21554466334924c9fb71c2493f4f258cd64892184c33b061139e6334921c9ce300cc7db4cdd8d4e3372254c671238512162bc911888ff05547ed43cd879a11fa15ac50709510436086848481cb05c407282b51cf23c9495b92d70bd6040494790f9058e03d437a80ff020a0a1c130931b25060be41788043253a21b402c8335257639c295bc6ef0dce1b3494fc62325f93c9637786e71e4a1b32931c23d04623a62594c2311d1929862b88540935f298493189af1651498e1a5834f132948267e383d49e4b17ac07282b525de17c491e85f50b7201d473c82c701ea04041438261260e0bc49418209081615c48ec92b7253e0cd48cf8e70979b2f341ee4e719ce2375478f8eb1006e08d460b4e739ce608d479249af869226ba15ac29505692c2e009801b00f92c0e26a818c856b0ad40b849c784821df43dc46fb8df6271a51ecb2716160e0c50346fb947a0e0c52342b5856a2c0c30a829101ca4c6c30885f10bea1bd497e8c150b7243e41b08ccb0df64c72665d2631f712c0e9048b030dea0ad497e8c1501ca332c1488ecb06c12c0e37a80e5056a4bf460a829106c217d4528828704c24c6c91d931f163a27fc1c18b02a5234b0c821528f802a007403e51339e6e4c7c98a4ccb80b2332a15ac29105693e065358a65098625a244ac5690c2d0ad607285f1112a48f41a984090ad216e414392830c2e4a042fa85b9056a008c37dd28f08790ad607385f101ca01dc03a86fd0df60ad401080a1246e041489948958dea30541b08f811129462e1f68d0c9f031bd460a85f50b723e0420585f507da467a7c0c6f5182a4c84686919e912b1bd460a83610816482437a80e50b7217c499086152636481c1e786ef112a308c15792910c8d225637a8c15058e23e445088951cff3dac7c085532315225673f858511294c862b88b74a63f3d3473fc2351cfd4c7630891852501) (ReplayFast.packedGroup 6 0x147c2d985b50b620aa4152800b029e042c0878303049209ac51c882912be07e4895482987520eac51c8cbf04ca2f045c18001073e20a4520829501f22442414c70d102e073c0fc935e86bb0d748d4835d00020eb48bd8c6704620bf450e435d87560eb41d48c4d198a140488d82bf006e2fac31882ed06ba45fa059c035032a02ca406c5511fba488a405c5610b15107e8df8cc50c62107a404c3ab075a0bbc15e47f78c6a33123fac1f903f624123f1d2b50d99175e2d885d68fbb43fc1eb44cb82c601ba21cc0890e3901c665b80711752155c42687cd0eee3efc68e82e9191901c62ab803f00e21f748b140718fea0404288909519aa155c01f87f5170a143c282850d0fc6339c8fd8bf3087201c462085a91a36261c1ee87cd0f8e1ddc7e28fbf1f9e187c30d8d030fee25044a184a709561a6491f84ca8fef1fd4288847101a232341c98a0c8fc7144484a87e319a91fd62888bcf006e1fd45d487f70fba425466a880919ce112c22b8b5490132f3c01b87f5175232dc2ab83dd0f9a1cf440480f50f8e3f14288850d23f63104405932702cb00640b2480b8a22346c2298fcf08e22d52404c0af1742022c62091fb19cd1fe6684849a8fef32dc5e780370aae458a3facbcf0fee339c8fd8c4101121fd23fbcbcf01161fd665b87eb806e155c3f4c84d0f9a1cf441547e388ae2a7c3e1871f0f9e0fa4616856f00ae3ffc6d28277188110862108a9e8fbb013c11f82351752025c68e87dd0fc60bb48bf86791a051f8e5fc800717be2f3a3eec6350c66315c8fb8cf48fb3199425c4613875e184c37f47c183fa03140de45e98bd218ba3d3c56d07fd1b760c486dc8d87442c361478194022af409689a28ed70d545dd4769884a11223a4c18b0d5e0dea398c56d23091b663328f9089c318441fc846c8907110434041e98722415208ac6e70dca4cda006c6d909c20454284800d09060fb40f44483801a045436c85090c9a07a6241849a801b1b642708115001a141428483d30e62103424488ed0922123c611846708da10cc26e84d103aa07a487a84a28e630f4c36c84e1022a003428483ed07de23b4240848f184615042188fa703ba120c27346df8dce119a36ec18500551b66285850916d20454244849b09e22d5221ac4891cf244fc25d86ed0cda076c7d18541086a13a2270c50b168e045427084890a122d22270c1150a121b64270842516b1138608a84e10a12120c36cc1150c9a1b6437a86ef08be456c25e46d98db204540f18fa7084a2cfa36cc64d07f20f3c08a800d097a1bb433486d91f4e10c446e85408db3077423084e88c9b12ec25c81e30dea11b208ac50711e2142c5b5850916e623cc326800d0db2045491b933509751b662838b4a8daf07f480b46a7a1620ee2340d32d0a8119362838b4b0a0e23c42858b6b0a122dcc1e9800d022a48dc23681e316ba4d4c7c886f50cd2119c213854089c3138427186ef2219173e7da906e89df062c853448389e22d62240c6a70d56150220ec6091f4d0f9e073846c87cb15ac334854086d709dc24241cd850e12120e5c2e9231d045628585070a122dcc1f68b6a82131f943ee40738e2a4ce2006c00d021201cc08a8c7b0ab232ec32687750ff60daa039c073001a04242858cc1039607343f1882708ea0f9422183e687cb073442088270eda1d241f283e7994a16bc7ec8c7a87cb03d429285430132314465587d901a600b40208857042601b45cc41cd8a4a1f3c3f6841d194a31441f241cb801a330403981090a162f0c0e5844d039a32ec30e84730fca20a47e68c7a839b150c0e68bed18f620e43b9881b05da1ae43e041cd839a03e41f38b98883f19f48bf43e7808614ac294850b0a0e1424278849916d62d2c5b9842908123e8c25d41cd806e142c23a87eb0eee07320e5c00d1982042428581cb08ea1fac3bb803703990dae1b58cb087cb1204655436b8a1246f20e5c00d198201cc084855b01f22e6407a807f006e072c0e6d05f18f5072e07c8b990812327c01b80f50a4a150c28585090eda3ed438f87ed194a0f9c2408049195634a40b2c01100f101ce0068109196a059465d8559198207345e181cb0ab2330435b85430a16175c28c836b00e611d21b5c50b0a1203d407c8b9900fe102464f83e50f0220243e941cd801a042465a81651976156466086b70a86097c61d85b10bae072e416880d0f0107261f6840c82cb00340848cb50a0e14246588679098a1fdc40484ef0d7631ea08ac265178501ce3f4880b0f0100360848543001a059408a807282cb150c08a816504ca2f2a0b2c543022a00e41ee87cd0eee193464341158a1219e41ea80918fea1312039c50b07aa1f143f284730c3a342a006c10917ce05942ac8bad0f9a2e9c3bb800d176200fc3408ba3093220e45c4400d89d61f143f287c30f9e150c28580331866107c23a847301f2150c006806922c900363e6877710721f0c2a180330f921fe440d87cd0e62173c36b915700e608cc3bb800d05ae3efa006c78d039a1b7c13a87a70a121c7c28583e70eee417c3e7841d0a8630cc40f83c70db207240e5836b0906045400680910b62092a241c6df0dba21543b484828b9f150c2e786d780da45922e7c84f0a121c7c28583e700661ddc39886df0dba455c03982330ed6120e2a183c71f7e120c3b385cf0dba1b5c2848fa48907)))) (q (q (q (ReplayFast.packedGroup 6 0xf1400f8f37153e1f343bb88e707a63d3c84e8029002e20e40a18e2a803f0f1400f8029002e050c832401f87a20f3400f8f61153e1f343bb8fbf05d23de21e6c3d31eca2a7c3e687771f7e0ba47be401f878a007c0b5c4fd11cd007e1e88c57003e13244f288e2803f05ac00f80171ed22a7c3e687771f7e0b3c1738eeb1c8621943e0905c878b4d8c163816b078a1db42778217006e37bc080905c878b13bc1e88f6108360f4c7b283cf1eba0f141e690691d1a15943b386331edd0f363e7881f083609a44238ec304ee097c7468def00a2159401b808b079a108a277c5551edd106e2d785b71eda0984761416f85560c7c18e86ed105105ae967816b0a7e05bc20d8529259e14c40b7853b1135106e20d889b095b08cc74c441b847e226a0b7d2cf1136106c6d3416ba59e226c0b5816f083608f46cf447d8072310c7e9441b87a236641e78d97259e14a4298847c82df0f3c6cb92cf07a634cc46c8d9d095a106c6ba835106a6233c44188e103f21c2c0b7416ba59e0f3c1e98d3311b2106c27787d106a20d4c467888311c207e40a6870b077a1ee43aa91f302d51f4696784ef11360f3c1e88f1b1e264be48348c6711ad13be11d889a88fb168446d88d688374b3c20d8d8f113608fc3e88f6a88374b3c20d88ab08fa13bc167889b047e1f447a6447da59e106c23e92df047e08ec11987d11e3e0c3474c47d18a5214c429dc7d110f201b444144ef8a5214c496f823f04663bb473185a1051241a223ec53b00520b0423e889b046614fc731447d91560b3c16b8f4e88374b3c455853b0052106c1608c24883732a46ba8557007e4b3c4558c25259e0f3c1e98d3311b20f446cc8d9d1b2e14ec01483c5061a0b0c6a7836500a213bc23e83dd0f861c7c38e841b07d132a696788ab05c6368a652c2d71fa1328e3ed83d6993f1bb43664c9989f6112250ec59b08152796068844a91b70f3c1e88c5890ef0a1c43b48b9943a2792277c3d107a622e427788da992708fc9874c8d83a23fea645c8fd0e1223da643c5371aa21af497f4c7b83fe0f0a43bc28510ed31e63848585240921de144887691a70aac17848c98cca48a243bcc671192234c238887698cf18541e783d101e211ba62cc60908cd315e0c09116989b0aac0a740738b3601ca557c39112bd27c64af89f1155d31163d29186988338bc1768f5a98770ba44f24c398d921b1c37f47e78fce11da619c2ab06c530b60c3929a97f70e148ae4bf989ee10fa5f8c0a1087d2fb62ba866523092fae26d84a0945b0cfc1968a2c97cf16e42dd86fe97bf49a490c4347868e28825ebc3f317ab19c46654bd185c60b6c7a74bcf8be6178c2a04bcb8d8e128a58cc66722a91a463878690942f124422084a293f3110424d49ed93f2285c4f683911631285e1c18a1697872dac0938fb89783199493d45b58e2e16d2074c3af01d202840f64b0187262c025dac15509792ec63898ff4975b101c296843e9753140c268849e943328642814ba7888a3ff25d1c3cf07e6486c2a04495879e0fcc0aa84bd092a15025ccc36718b2093a5cbc44118612e261288282970b16442054b838e52167c78f46bf8d7e2dce816862096d719c49094a4187120a6c88e9149222928e60b391b2843b087456e4a2b8b8a135c21e4a1d85ae0ba41768e1093cb2794506c2d505ce3b6a4f2ce31059e38620c8c0d90a161ee43de87550e8a073c0b4819101f51cce0a587330611275611f91c492bf27544f889fd13c9250e16b918e9283143c8644911a18e0b1242bc5270bed138e98192908923128c694849e830b061424884e290ab09ec7ff482b874a052c3a3482983b60dea3fbc70702ee13b462e479d8cd60c8c19282af06c51e5e220846a8eff1aa491a476b8e2e1daa35ac06d0b0a086c8a282410b9f1dfc3ce45b586aa199c34842fd8aa20bf22d9d18507cd1456177836282db05b40fc90ec854f044c15345018dea4c6c191441f8b7a10f21d9d1e303d902b687f80ac873f081c133439b88964c9c229435d9c263b8c16a8e3a8607155c2a58f0c815700dc10b873901550c062ac82a30bed0bfe5f880b085fb00dc2e742a38a5a14942cf426b8a6614ac2cf42498a7214ac2fb422f840e4c8a10ecfb91f3d083e68684850951064e1d681532392053e333832082230ab418e410fa1aa06da002cc7906ba0b1c1d583af000a30e48d2826104be328c65f8bc10b5e154484486b919890016662800506ce31342808037075a0eac81e8ca906ba0b1c41b87750e9a3ef45f582ef18ce107c657400586ba0eac1d68005189a40f42808ca9006e043c177814f17d633143ba874d1f79043e1d683ab000a313481e8ca90a0200dc66b835d058e00045c1839f18ce08c4107876d0eea1dcc40f873b0f5a0924127826d04d616d4087821d06020bfc0888cc5045e064c0e7881707661ad41cb422f873602ac1ca86b503f63f8a087c00118ce08c41d583ad1455001608783af07520014413814f006e00c45e08b9704ca040465f8297198a16c430c8796829f20dc662400586ba0b1c3c9814f0a2a147c10b80050551043e1ae82c700021db440f8793045e319c0a7810f0a3e0aa4152800b04360922117c2fd045e0014151410f8eda053c28a810e829f1e4c40f835d058e093c00587f70551043e193876d0f26207c1ae82c7170600041d5839f0752) (ReplayFast.packedGroup 6 0x63c44b88ff119a22fc61787b7103a3f5c1b6822f048a091c34d81f50e0e1d143ae8207114221c4472826d0d8217341338507014e032430c819d10f6042c06b80fb00d201ac393882d0aa2174a136c48311ca1adc13682d7115909b60fa822f0412081c17b82f10252067405382670bda17fc47a821b04da4154459858506a623e22ffc20505ae463c73d453b8e0a2dca283c22f04d2081c5d58266899b17b44624483985e1edc40e870702ea081c5fd8bf718b9036e47f8209040e0ddc0bf80db112104c601c8bda81b708bc3418209040e0ddc0bf87f70ffa1964440821b06f21a5441d836507220e4c46584ed01b604c413384cd09060e4c10285070a76207c3b68fbf1b75141e1c88393045e00dc46285ed0a0e234439d85fd0e0a1dd45e988370d7d14ee10282071b6a40c46de4507845e09a410282070bda0a5c07a8ba1015e022c72a4483802e14f429585390a66120a266c207072220ec46584ed072608bc104837702fe1ff432c888104360d941028e571b7e022401b84cd0eda1dd440f873b0a762adc41f85ff10061e3c42f80ae899b08147df8e8e8263099441d8365040a081c72d8e9d02623a5c818881f0eda3efc74940db90761a0c1c888cb09da0e4c32c8209040e0ddc0bf88810b9a099c26680db1026032446244cd840a081c8c78e528263005c29e852b0a7214cc09840db802e16c410385cd04ce029c41d83650a7a08242958539040a14cc2a880db1cca397c7df876d103e40c4730813188861a0206dc83b0d06232c2838209040e0ddc0b983790d2a0d941178889099a201c3af819f0f0e00ec08580db042e20ac09848898c7247345f24881915e0e4444547fd91320e4444447f78d0608bc3fb87fd043622023fbc209040e0ddc0bf83790d2a196441d88af11621fdc44547fd840a196434188810ffa0b1c19583591cd52206104820706ee05fc1bc86951076226444f88890fef07d427687f717ee42ca3fec209040e0ddc0bf8891040a081c728820906f21a541b286830ffa3a144408e81118e23142208e7d1cf640c48108fbe918f07d48594881907622023fec83b0ffa220627688f08ffb1a0c41d8209040e0ddc2e68267014e05cc3fe88cb0e0e4ca23fec6830412081c1bc83770b9a099c05381dd0dde08bc3fb88810eb21e2c3fe9033107e231c20b8fa69103029c0b981a303e22202341c2910d05322e1048205191519661048205040e0de41bb86ed0cb132a60e98ffa96e72dcc8934c9381a232360ff90d297ef17345fb4c8b86aa0aa2633c205040e315e1198e509887086c7f4907304811a0e43d88a1110a01b414988ff1886315c45688a311f2228443d801d002a23d43828079110a07dc135868298af08241038389072622fc20d88908d0708146a48327045e08242c286831aa623b410d8b6b1165310e43d801d040a00541498c43157201e46a54c43914201b44424ab9914208bc00e8015043608c411988b300f214ac2998aaf1ae20d542cf4aaf840a4bfa4f8c4fb0da5228e104835705e108be4518289045d279638a93428bd31c442f448e991220e0c45f422f93ca228c11788f511d211c443d49e5850e228a480ce77046a3caa47ecc931a5923de6db82331a5d23ce0f18282845f03c430a822e91df13f409f84a291d706041cd48e7846a378a46fc62911bd0e7e06885ed073d238e7aa82d71dad23862fa80d1073d237e03c92fe91b707dc036816891b33a1c1198d8a9077062c41d48d78412081c69b460f8c1e0a0a467c7850d1e199c1ac48c98dda1b94646837a89c7005c27148b5928a019c12048ab8c2a49aa452c0170dda4cc460a489b836a224e04c909e910f2d4450084ed1695220e2b0854b19a121e6331857a876f1c1c85783b690ef0e3c50548758a06128a432c0170d521ab49ab484787162ae241dc209040e1abc1bf481383ea07cc43a4115822a3eea3e8c5590bed1e9670f861d1c411e1638a91908caf1c5c5dd44e98cce0c8a237c6a520c50f4e12f912087a31bb436743cf83f24b8a19dc4fb09410ad61a1834f159d007e0e8837c802f005c00f41e9a31e3c2a0b5c32b24b1005e00b9264804b0e443fb4017802e237c1e7816b081a031482e4017879e05ac00b88df081a032482e4017879e05ac012801701a6237c080840c822718e4089416b91be05ac43288e682d70f3c47b816b0816237a0b5c1e9114a0e9c2be88e706760f3c1e8844d08de4a0447580df02d620ec1e9416b89d6221c0b584fb09e207c448082b511e50f4e2e683d30c421c1427d890088df1f4446f41e991ce0f4443b844d0b9a0f4c2be888709f605ac0fc81e912010f4e2fd85fd11d6319c452433b91de05ac1e792290dea0f441e984bb03c6076c37684e90f0a195c464818f108e140c44388df10ca322c47e81f1079e0f4423783a5067623cc47588f71202141c0bb85fb0d32437c40980df0f6a1e944524865879e0f4420586290899211e27d88e68fb70e4489490dd227905ae0b588928dbf1b7c7fd47d1879e417420647a5811a21da3c2c3cf07a634cc45a47838cce1a3229fc1f502ee068229dc08b0b6e093a298c08b0b6e093c3c18a9e8a53463c77144ef8f4a3f5a264c1e10dfd0aa6333831e8227044c1b382a90f0a40c2211c4571fee1f6c8b8441b82fe0dda1e6c5571fed0f1617482e71c8d00a655789f0803f)) (q (ReplayFast.packedGroup 6 0x330c10887730ee2206c7e281978ca6147c7ec410b809e152c27582350a0a33245e28007032e04a417684a1173e47dc0854505809e152c8b243d3918e280a1d1c6bb190106ee2a991e682f313ac37881d903c205e458481bb11c20f4c0de41bb8de21ba40f0904b04c21b420bcc1bb15860e8c0bc893a874714345ae869d0a222d542878b5903ce1bdc14a828705222d7c5438b2514be17ec06f83810e1a0cf43d091e915ca1ed43c587a304ea448c7f941798a222d5406c850d16ba05e41d181bb1586143c5ac850511d20a4c5928a5f070207ec19e83b50f7a073c0a689aa91d31444472cb5508e22d7a0ddc4eb03b207848fa81bb11c3143446fcb6316ba13b450248d585da3402468cb8b18160b5c5f147f98ff2128a085c10b189d1de63bc8ad0919f29b43258a6a919b18cc31a8cad23ee313a465c0d92189232626b8bea918f4a2c4f948c5a3a2253c1c28950917f0d44464926706421b8c65448bd8e2e32a40a748bb85da385a2f7c5df0bde21ca45bc04121e122d65ea88b3890a3432458c6350a9a1ae42d886531082207c3c98b98915f155c67748ada3a60b12447c88f02aa12ea3bcc9dd09da2b2a370c6650d19087e28d876d0ede1de4390821f05f61b82035c17700d522a624484ba8dc32a942c645639fce0fac2b186e0914713e40c088a280c3018465e46af8b32164c2a0418b83161abc92248a7891e126a451c1fd201522861618f8c913f166c467489d8f364a3244cc0ef0055225e06580bd0f210206244912d09e60202448c4711229223e25c8d0d0cd20b02299c28923490196299856f0ada0194015488d85b60842445c5712649005e00b8bce9113005c95a47e3802e1f8a240c017090110d600b843487cb005c1f246dd802e1b72087c017021d221600b93409103005c86a487f802e4c4a43ec017266121ee00b92c290e7005c99d4871802e42a2435c0172595216600b9356907f005c852483b802e308a41bc0171a4120be00b8cce9057005c8a940cd802e0332409c0172085202600b90f48ffb005c8514605802e181236ac0170da91fde00b88588f6f005c80f46a1802e1a823cfc0171f411e4600b8fa28057005c0154541802e15023c3c4fd21f51d1633391508e4f300c567471d8882475a362c64109a6125a360d0ad0b0d1afe104820506a60aa2341c60913c91a061e38ff70072414232ec2351c3d19662a7886a8c03166c33291948bff36dc11a8dd68993077c26444238a9e108a014c3b10051159e35192be8537198414d452b86a63132088c1530221141e3308c14899b13c4924449382362022117c01704d208bc83643bba55e128a1cfc53d09250da62769216854300dc60b429f847e48e214dc52f2459091e1d2879e848b08fc7ef417b870227f2034c17b25490056472801511c201a2073c0e71f4d037603680fa81b70a4c1b040158412081c0348d37045e0e9c102839f002a091406d8291117e2244450887b06d20d9c0f983870436035c4568c13114623e4399888481b7091c06e80da848f0054104820700d234dc474820700d217ac1498619048a00541cf82091a6e1acc1178205111e22dc44c8367070e086c73385d5105e1ddc7df8e5e848b037400a8209040e01a469b88bf112222cc4668387115a0d441dd40dd802a082410380691a6e23a200ac4cd11660e7c1178209040e01a469b88bf048a141c295824710e21acc00e8205002a0994450821b1cba3a14150829f053603743eb8d4a81bb1544117821b047e00c410b876d0ee21c743b38fc501ba0134300865d0ba23fa43c885668a5708bc1028db904362282283c069040e029c13385f511c9133626688cd11222394104820516d623b428481f5040e01a469b88bf02ea08bc2fa8267014e032443d80d70a0e1ef499083b50e160c9c15488f88a0f01a411783a7041208143ae81cf0346051419284eb219d133600e801519160a44149807904d62abc45043bb84120bc21cfc39f052622841cf8209040e01a469b801d002a0a4445f889111ea13341c388ad114601e41dd88f904d616146b044cd840a081c55c8e50877708bc104852b040a14cc1038c671cb2167c4518c8b0776086c726829b10e601b443e43bb91160e1c453439f873e233206dc0db11890e7e1cf83bb070622421ddc20704123a941028e51045e09a4295853307760a5c06d889d18ce08d46ad8ebd0202167c6e286751d8200dc241c2d72301036e06d80688777081c03486b30c3217ac75f85d5105a1f2c1038a9f1d710e7e104820700d234dc45f40db8bea141a035c4ed225101a606d806900d623fc1c288be80d71a0c44b852b0a72081c46a88b7071222a40358267073e0a5448485f6873f08bc13484cd052d01a63418069119901ae06888c480d323fc034839f00d2224434180690e0e0eec3db881d00d6228427587b90efa08241028f9b037e120c3e085ff063a0c94333813f06c517fe07a822f040a17fc459821b1b7200dc45a8e7b0a960bfa2ffc349066221fa241c20704ce1a0c1178269003a081400a88df052d0eee97483ba80d71c1c03480db040e01ac36285cd04ce0e7e44880d111c909b61198e7c80d71a0c11782690d321a6c45e888d030222ec1cf84f922b20a5a034c0db00d205d445f40698d0623fc03487bd00d501a634188ff00d21e8c3da806b985e2332034c68301b6) (ReplayFast.packedGroup 6 0x222a074c00701d120260038bde8ff7001c5f347d7800e30e21d9c00707651ede00389108c27001c3094193800e064a260c00709811d2e0038c3e8e5b001c93446ff800e4d3237bc00725051ba600393588dab001c638469d800e33f233bc0072075194e00390c68ca3001c89d4121800e048231ec007101118de00390f28ac7001c7fc4511800e415a287c0070da914360039018898b001c3db44a7800e3fc222dc0071f5d10660038fa887c7001c37f41ed800e07b205ac007269a02d21f0c8730d190f6e02087d68593001c0d48fae851f001c030840283d714bc31e909b0649079e28f865283c318747e740078592001a0bcc71f0f860f620b3c0572131001e0038cb2812f30445e94071a0de00dc60840078dd21bdc287800722861a240b3868d07b60d4c8158c21161601fc28891d5194214345a48ae314ae129c10d8cad1506125c147804f8a5e149c2d04007999223340b380070dd2143c37b8511009e2b1c5b489b109862db4346868906a6425481581791941013e66488cd02ce001c04b80710dd214340f08ca124060164474855d101e013c2a3867911f619445bc884110861d9c390841911da329c30e88111985078666488cd000e025c038845708b6329c8fd881103d630f46618bc50a9a16c40f08677000e3324466854d03ce325432941e78b620f244208845103e1c7c3b38fc513ae3f4c1f183e10bae1a6c2b141e18792194442088490ece1fec1f084c482f330841f487d510361554328416783ce05e411d80070c6e059c98a8cc902f208ec00393150aaa455c0f0804d0e9518de0bc823b000e4c5465945138c6622ba0f5c09700e21434288863682f305e40f543a38ede1c848e541eb83d61dd465980071f7d07ae5d280310f960f5c659417982f2079e1648b9a82f307ac1d1800702f2339456741d9850a08a20ddc40d0ada167a0bcc1bb03b2001c0188179009e144c33c823f232d05e634e850f07460bbc0038f81046605e41a881e7231e30820f3c285209d05e628781e70dee14441b0817906491bc613b82668d3b127c04b8071093247dc17b45058a4e167a1d1c675000e00c40f582c9119a45fa0f5c007231e33220ecc6e90dee076434488d083b30e8c05381eb03b203e40838930874714141d182c908ae2f1404b80710a1a144431b8ca68a0b14445a343db800e2af21d1c8c719420b26003918e83c300c4119872c8377001c8c78c6882f32b74206410ba1320a2483540078a0a326c0038d13059231841d181bb0a22332401f817902162edc84a8ce107ae1f0c38f84a10ff230d2085c5051936001c1738c0b059231840dd82c70de2078411983db1869001e17382c918c2302c163809700e2001c0858bd88a0b0ba464482e90a0a0b2462582ed17d20e8c0dd82c7012e01c4288869d008642542c08c7f036a2efc63e803707ae1f0c38f84a1183a1fe602b91ce8d3b0ba463e82e90592312c0dd87f9061a1a723fcc2e905da2fa41648c4b023606ec16382c106b214bc14282290d3b1a7496f45058592312c1768be902360b1c04b8071000e2efc0da924687b70c3482783db22350e8e1d18d0105d2320a1d1c09700e211ec24c8504837706ec63b82e918c90b2614c88f0846f003c88941bb864e06ec1a1833d068a1bdc374868d0dd207647fd899883770b8c0bcd2df1991042e02281b50b01025e275849b012e042c8fb8f8c812f042c0bc804f18b613ac04b8c7718d21fe431881ba812f23d40858179009e316c567854b0a2613ac0f3850f0ff20e8c29786311e4a450c1648237012e41c411642c982f2013c2a5882510461f2c40d83d505923322474c50f0a2227920bcc4eb094627f44748d090a5e1bdc08586e90d1a05e427588d5089127f64748d090a6a2fcc0bc84eb08a623a4684852f0dee042c374868d11a927962b684068fdf129c25087ef1531253e14a807e91ff18a42d248f991f20d0c19e899291f3258c19f8a4491eb1bdc08586e90d19084602181428217042c287851115ba084420684eb0216128c3fc852f20ce0a1c84d421189d6126c8fb821111e3324463082cf193508461088abc851b15bc2d04211842204a44784211858e08448c78bee842323d427591f502161bc40f0813f05de0dec3fc852f0a4e0844460850f0a222b741ab835120b208a4146841091eb0b1c8c78c7c91e313ac287850d24f20bda476c513235523a6275849a91c347f421f48d58c523faa468c50f2285231e28785110f4d230e14182968f4308d496f469d983a08cc5ca44a1894e3f9a1d1c4eb0ff218c468981bb19650846286888682170e8c08582110ab205e427581e70dee18a4064829109420c943fc852f0c62167c33a8359058e463c6648bc50bf700dc8bf44a189d647fa1d1c211021615642fd8fc3074612841ef84eb0ff2103429785a0874705e4275850d0a22010c1d180788bf70844314810a8a0b143428788d123b623545fa44a18942338465084eb093647dc4a18c5289430844085817909d61434288856d203a0e8e00c8265073508562aa82d72601084610884eb02f2114c3fc853517e508460bc84eb0891042e02788c30a9608d410881290076042c27584a123ee23448dc82151992330c62787730d6e18d4392410b918609940854211809e152c46182350422459463e4211979213ac1d1821122ca3322108c2e92372))) (q (q (ReplayFast.packedGroup 6 0x231451b498385660de22d3c9950662260a1dcc5a70771290e00a882a939b271452e8391148927064e689c08b0f161c4cd4a378692353c4c8496d946e25b24e6d24d07220e0c52149c1939a27044e14d83963e48946c14dbd99e20de26c1cb51110e1a9e38386a6988b43740d2436d96a2280458f8c4506d909167a68d83048a3d021b6ca0106da2c126dcca2714da0e4c4e44db58a0612646d3c4810c8d2c065f089a68577096415d837a908f211c553417b82f62c026d1c791097936761c18b06994f3dac7b78def0a8e02aa302c605194d365e2b3818c9957291453d821b15ad21ee43d8caa9b1f027c12e46c58d8a128a6b0c9d915620e445604d5389a6127a6a7c38312b134ce14c8fd69a5f4b7c7844d2d82ce12a4398494192820f8a694c8731829182e3058bfe9a4f22bc7ff4d258b2e1502690d18f1e6d347e242840e9a3b12146a44d1b8d460f8a68cc135027600aa256cda7047e12b2063c1fd018e041a68ad159018e2512689d18f1af9344611d82311a95342e685823d0476361a685cefd047e35c217fc03905fd33be677823d04623a0a684cd3f046637f25d5c1db17560ecc17b4d07846a39da5c8c00104622e42681c54f2412174a680d18f1e1d20b641687cb153d2e460008233172133fe80a8d7299fb125473c802b085e150267dcf1f047e35d267bd18f1e1133d611d82311a9d32de10c82290a2300042884b218e2a189c342886491930f8c37f88c9196d22ce4598b6a934b1b8c377862e93272c844c9834b134933c615982b906b133be73582351df933b600a81bd037e010c4404ce7987a30ca672cd85047e3d42670c1db014a1e7a056c039015a0f3266ac1db19aa190c1924cdf91020eca66dc37302460b1266cc5e50bb618ac314868a99af0df40c18b8b06f131862b08c6099ab06240c386b099a30eb43cf802b03da048c1924adf9bba379c2898dde91eb474c8eb46dd8dba23d2527c2f720f60b122c3ca4f066e2b7a066c0c703fa075c9698945020e1b5406643cb8a920f2c2c3433392d229241998a3297eb158c5fa4cc388263b2a260c4c126a61502630c5491985266615a8c61067a0d144cc4c6199a22b3a24ac155092919b63368c6099a739b411a8f0c99a30d3c1a58972999f0eac0f64967929625b44b0802512cd33363729178999700ac664c4190242127a619c32318660c92663d3451fed2f8e01f8561046a2f8a662c79f06c1239e4738db8998747842c344d9887e136422947e78fce40a25c6c557171933061a7834913f532fe1fa802a997b0bbc1924b21869e0d2459047958b6e023c22b87950afd32ee0258233191d32de2e286b0996b450c63285a29967005401548b5875a150461e8653249d11de1d68671116a171c1f1410988ae45c40848476937326e44cb4cb1813e00aa657d1431d964d545b5496b92b625841a0896a8d8b1b1424f4cad8ad619ca4acc8c512b132ae38886cc934f194c17b49a18c860bc24a9c9a71326254c01289a0921b07dc4864ca983c63e9a653c5cb0a81125624684ba88ff349c24a847e891f123c2814ca18d5a1aa43574c5392de4ab454a437f86fe1aa46294c9b8dfe127a05ac0b507c5033607080cc98cb15b49a944a787560f8c2538c64992b1be40f284be992304e40154c8b8dda322a599c8730d112be6599915d15f1322e2e58c3c9913047c5c54c35803230d2641c4291f4d3206003840498ff22bc1134c7d987a0f8a627c3af07c619c46274c778e1e1ba251bc333146d31c6288822c98d307cc48a488f8382223a633c5bb18cb1aa42a04941928219b42a04c6187e615ea62dc6b107c5314e3568540989f0ebc4089008989b113427c91f8989713448fc44f7a3f213dc2294c3f9baa19e46eb4c3d8cde19ac2a047f18fe2241261cc5c507c530d6010815c984740dc1f14c218ca63e7260ec6430d61305e00a86a1181519ee60b867b1eb219f47a6467b8cf619fc7a7468b90e61a2a60bcf011dfa19e477c4c1398161bb4348486b802a1c4443586cc98230864000865306361fec2a04c0b8e1e1b32601c1b3035a07b25fdd30b06c52fde158802a97eb05740f64bf39e020bb470d4bef82362e2a5f5c55f17c50aee15d854097d321cc2624be78f3a0d825f1c54920ed20be929882e97bf046c0154bd9820603f40f646c382ee1a643614bd380a648325e7c48116d92f260998774978b02840f64bbf90e62ede07284c495330294015474d84b2172a39dca99207904ce01a874d0e7604ca5d5c11f02b9167627483230ad616725d2c5510aaa392a5cfc79109752e6e01b918897330dbc1334b9585da3d3a5c5c65305812e1604480708dd71bac37c868c89bf137c5b64b738c4e49525b6c5c5087d2b1e149835a9573086c3838331138f271c1de4ab78902139a1bac37504b92abe351818c816b120405a4865875621941f14aa59a8a2a6684291da817720ac0158497017627f636e89d7885a0292488c18711f7060c01548f5814210f2478c559172d23b6415810691d30f9490f48bf855622fa468d03f0b7e1132466c3f31709231e40988b7845e0a0a457c05f00b607b2445c1dd200a3e64306846c8fd300cc3f448498086116a422c6a50d9d210e04f81ec83eb07d419f81c4908307fc83d47f78fee1f42030c1ed1102116a003c00700c1209600390f09047001c45b4811800e) (ReplayFast.packedGroup 6 0x30f43ce832514c22c6a034c27f020a00541308265081212c44c18363058e0d8402c80690bc217c491d8c3d17ae3f0c676919f22661bec73f406984fe0a1c03b810501fe00541308265081212c44c1836306c2016438d8fe3062e1bd42dc8cd10c2e117c6708069064a21841778874862f3f8c03b8015163622cc64280e70b7a30c436e82f703da0ddc20c863d062e10cc6114b1b861e047c18881ed00561fec66a83e284ff0984258898306c2016414b827f0be6178c5eb8cb1002a0d8461e8059146a28240f18fa5064909fe02c8a3509620a5c00a826113060d8458d85e10be230f45eb827f19630a0c627c615250d09fe14b827f0fae128a58dc29704c2099458d82830c2a239258dcfe30e360a5c0ee81d503c609fc6279009036e1bb458d84a293070d8c1b08059090a0a1c51a930c919b0c3c08f8cb103d920a61558829186512c62588059052a01e402085ed089a0a2451a836306c20bdc13382ab2349232e0ed8982831721d40c585dba33e176a258c28900b20a5403c8041146a28240b28363058e0d8420484a3093e232c17b830f24420c4415584b10d8a418c8cf88c11a4112c625892b31635232e251849f052a005419384f505ee488418882ab23b623341f6883f04ce2694121926f07c62c9438087f5077a1ed43c5893b150e232c5aa45db918244ca258c8cd09622c6c38885db0c5d417614a8fc31fb12d962518b65093d416e2448bf4a0af08c496f50558d5e096416250518bea27c2821cf8120774a243f8847122722da44d88709240940c63338cd089cb1204272502d85ce3efa815c3ad023e449280fc6f51915407622a83e8a03740e41f14d4f8056047e08f8d4e95e712cc2054961866e2bca4aec041035206bc412432992ba0ca44b0500f95962b444ee8aab02ee441c8074f7d99360eea516c6c507763df42864995868628b24bbc99512ee0d245594491893e128c24884d123f9333e091811f199e0afa55fcacf1446161455f4b6589aa125a5adcd45093510f661c843c935b26b45ad84c316c910c6248849f0a6a10c424b497f86860cf4195897e83d707ac24b45c18b82171428682a2a033156494f929d07cd404611e92de9f331a3c9778f98932b0d0c19e89949a371c4c68d4c398b8230e2726d31b07cd390e41d83e6975b102c5d68c8509ae2042526cacd26ba24724ccc1fd20f5220e441854b217d05b659289ab02da1c345af48f99c8623e47268ab08c2347548c2861101cd25ae173918e869b26644b58347868e0d349284347868e2932806cc7706b131c63748c70a017290453c50058bfa1efa262c01509893ff608e82109ff3046c963446988d2119c89b81d503c64b027fac48f093d3fc650484fd04213fa61d686670ff53f8e29190c0898341f42604fdf8be21a2a6d7c03f1b5d3f667d487d098fb32544a04a99875a31f2034c06911022a627e8c349066226227e6d18f1e1a19e4788426384c63f9a283c50711113f2e2f88d289f8f178461e8fc381ca1f5a4b6c96d0b0d3ef61b78ce905893ed629685250a6a23427d7c165243d3ea629685250b413e9691083ba9f474bd45284fa193562c941a48a5e8cdf19bc3388c3d084e101a7ccc40907cd300660080789efb149c92a4daf806e00ec6d74f799dbe120c7b948e591ca24ea7b7c17f1b1d3da634f8c0a9ebf1bb437186889c2b38548d24f5da33a1d248d24f558dea1bbc323883a826706540994f4d9f960fa270ac74923f1312e2268c4b08a51416297850495eb127c25183bb092e13cc3e84a3187222bd22d3c5a71461229e27888a7002d298e54b838b14f12246534889114c52f260ca8bc89a5b20ec2364a5b94a22d0c2c28b4089b7136c269844a9327264c52d4a0785560dec49ec6ed186524e65038b6707222c9a42bc53510ad240e481893d098624e2504c01320b51bee5048a3d0b0a1bea66dc2f7055a0eea644cc8905ce0b3c70a4c899db20b547164bc1893e0bdc09388ad092d14560b2804300f221c428a90b89307074c0db48658e2a21920f0c54503c122c616988b0821f005408748d7881234b2417c1e51911188e311882e8fef16ec3fb41eb8c8a07aa2ebc5510bad138e46b84e28d531aa44c148458e26211245ec3551179226e221889a8e63190c66d45e588121cc20aac1551781176e2f285db002a1502288c2190a2106460fb81909e4b0d2499e4eeb8a12444246ec8dd2575285e2de8a168e670e943994bd797ae343217fc54905fd3b5e33891508def16e437b4837802a20da75fc1b3035a208a74ecfc10446489a74cc2e705d2388a15dcfc71f9d060e0c182ba9d2f3aa477f8e8f8b62340a740ce9507d23d7a733cec31ec23a343ca8f5c9ccb474c8ed4e639cae14d41dd4e6184b2489a302c0150c09396e81e849e9cb3127c25184f5092d136626c844c9caf113421f8ad989e2114a2d3cad90b4d387e85c8cd09c2f385c70f838f0722277272ace55132e2ad41a18a489cab395419f833d12d139564bc8349144d39361a48974937326e472649c3869a270a709ce13144d26e64dc8349069e2cda726ca4914d60d344b44e4391f2288a70fcab5072627da70bca1516720e345684e13939229b44b49275147d377e28184d5093d21c692088708ba33f1c2e84dc58dd62fa215dc01505760df26dfcf81243e12f41fa914e9a9f048c0f64a378692)) (q (ReplayFast.packedGroup 6 0xbf47b643f78bd64acc31740b5816a03b62cd8715002a495c407862f0f0a198441f40b5943a025c5048165002a0a5c05a870f05ee28d407682030c7a2294367885b24b503b600a89db0da61b3c13085f101da1a8205ac097052e28741fb8a0902ca0054034840b0b32164c3438685158a0bdc021822f15be04fc24d909f0406099c13c80b495bf164c2cc8165002a276c84f8db504ce09543574a1d812e01a450e4ac58ff61f4250eca09002a0bbc1a99221081641545e049fb86a63da21fbc3f705de025c5048fa4919b415413c865287ef01a450e809705ee233403483f712ba24224fccb7d128e11c45b743f7852e28d40298a0902ca0054101863d09360fdc20585990d0e1a1405a86ef1026216c92e48cd80d2025c17b89db143a23324edc043036206ac41248cd852e010c5048165002a080c41284f1031a102c650885a90ef440454f44c59b9a0b5c6fa44b19eea0b5c770416d99920eea087d18f1ccd025e03b8075020a03fc00a887702da0d8c1ac8667119a27e40f6879f014605b41ac8077002a041407f807510ee0d8c33388cd13f207b43cf8083028a131408080f5064e019c4ed818f021e04a490a8ac30962025a4fcc1db064a09dc7f2909a93b701d443b80ff020a01dc00a816d06b2233442488b9098a04044d4c44d1585260e34486ff0d5d176e876816882db041407f887700ee01d400a85db0056027c0f68069098a0c9c4c18361119a056c17b80a3052a0404226812900ce05b24c1c0150bb600ac04f81ed06a62eac00a802b04b639e4357840a90ef131443ac10104cd1f7e29690590c1d1316130807700ea005408280ff020213140878419005620dc4408069014a102c22085bd052a13fc3e844c584c201a426283611a1a1f7a431d18f1e623ccc73d87951d711f7e03b8075002a03fc08284c506c6176c1b08101052a0c9c03386dd11aa0a8c282856b0ade2bd409482ef064a33843ef816c8157066c05547df817627e236ec069081516e65ab8b53098626a227bce491c1636c43ef8e3e898b0a1c034801508160a5437b86af0d0a164c2cc8077020a03fc27b85f7098a2edc93b92210df513de14a80690816059c00a86f70d5e39e431886850d0e01dc03a810501fe332401592730cea173408085f51a2e188c1f185b90dfe1a5465081291092126c163835309d611045fa817311821b7427b8f451d823d243ca8e868dbb49cc59a8b390e0a218c4fb44f7a16617ec56f4317862e2acc4ed83911589025e59289ab03f21d5c0b44069812e102403491c109ee0a5c7af8875258a016403c8041146a1b741ac866710ee0dac133487780b201e402088cb252e0c9243ac40900d21b7427b805900f2010404b91c1052e28d49088f5f06b231dc1338251252e0a5c02c80790082099c12882431172016403c80411586114c275849f15b211ec8074861846a3a4a27bc287090a041436e835900b201dc07f8101081201a404b801504ce40c446680830146113452f84f70df722e456144f781ea21240c78ac3096213dc6e546dd80d2025c02c83530dba28d420491c100b201e402082971412099c17b825124420b1236ec069020a03fc080809708123d7c03b83530ab6016400a82670bb600ac12d809f10e62fd40f683f309661504323861785de48822edc419023e0bda153c2e9059e3b8a04bc069012e0d6433384090d120a9c03b8059020a005407f8287090a40c47c982610202176c251849f1a8a22e41928ac3088233822edc2a700ee025c1ac806900b2041400a80ff050e12148188083020203d4204884900c2063c41b830f09fa2b0c2588dcb14be13de056919a89630ba41678dcf015a3b8a04bc069002a102404b84318bc23f2a04bc2a7081201a403b8353020a03fc02c843105de102403b805901fe041421882c7027e01dc02c8015020a03fc20c802b010610247af826106f23e7c08080f50cea09fc4e0918f1be200dc04b8f7884ff463c13f44319ebe005417b811f0056470c72d42a7881205945048059146a0a9c258829708620d6427b852f07e60eea27bc5e30be600545d18c85142e11aa218c8e507da10c423544b180d20a9c44f4317862e2cac1c989f4862f0e3443b42a784c2016451a806908120d4c7cf82a7052e484417b8f5f093e0a0c81e81dd06f90a9e00a87150bba179c59941139dba3d947b081131d850a8676882a71e6909fe8cd8eb9054237720e1c9ef13f5062e6d7821680d312c41b18361081201641938067130601a40c5855b002a070c08080ff020a01dc1438267119a22cc13f844d234a19bc903427f85ee04a40b6d19f02d9070e1b180150812156c1b08059052e01e451a804104ce09540e18541062e0fbc27b844c83870abc17b418b80d210244c1836100b209fc07a810101fe041403b8287002a099c466818b089a38548d280a30f3e070c015418b86c2005413388cd11660d8c163818b083200ac04192a1233e176c0c7918f194d062e08782c7031516e66648f7c84ff12c438d840900d2260c1b1836100b2005414b816500f228d4020826704aa09e44d3827f062e11342298bad07de10ce2ad8540862f00542ad854107de239213fc55b17ad01a6258898306c60d8402c826504c2005413f80ff020a01dc03485f30bea178c61e8bd70e363344950831703b63384843842d080e40e4408431786c2) (q (ReplayFast.packedGroup 6 0x244e4898a5308e229625b7c5c70d610ffe9aa83fe907f2f4441f4b6d8dda19843024b658ada32025add13722d12d5e1188d4c96a7463c7864b3d8dd2413a58dd18f19fd2c0e6aa8d0319fd2bce67a92f8880330f419143ff89520ffc200857506452b0630a8ac095bf03e4489497f99f608f44bf4ac181e20a0a54ec22318212a6e2e3867694ab0f0c0e8904a945f006400d8b03000d22be00c818d115d16fe927904e803f16fc38b8ffb1fd2007c3db4a2d8a92153c7954a1da4421aba4fdcc0b0dda45524d6c11f058919560c680068c9f121420644c396fe130c5bb45178caa145c3274999828232424cacc3f1bb525fe11d8d9e92e713ec2514329932a0ca24b8c97f133225cc198897093330d2419b8a9a91d735ec16b82ed1aca2fbc69e4879915e42622bbcf9f22be4caa195c87911d60cac1a1898089773ee47cf84b9097615dc8af4975841e089c242822902b24d4a4aec56d0b4123ae4b1832d145d2336091837c90f32a744ba8337144520fe77c82e91e451ebe08f82c28403080438b8ffa8f3b4c5c8cd46119076119a099c1330f5e0e5204bc9c113da025c2c281c289a3127c26884a28b9f4b8c1de8fdb16f516e665083788387070c57f838b167901a603483ad06b20b1c8c780048b673d7c60544e19d1a08d47b544918776124226bc8490c7a13f4475430788a6113426b8b6c84c72d1458e839113fd01a6131836306c201a403f810501fe43e4947830700860bbc7d98cc51c3e2dac3ce914d0dca1bb43f1813f00fe0a542d29143244a20fa183c26306c60bdc034826306c20d8c187807f01fe041418381ec89ab46949648b3e860f482c03f8101161643e424f84a309aa06344848b3e84c716e4034807f050e041407f8101161643e4947826306b2199c183804310923ecc3cf86511c3e0b0c6748266860f098c1ac85b900d201fc143810501fe040458590f9093e138424487451166266418344e180d201fc2dc8101161643e459f82950776398c51692110a5e16ca183c30f03da2e640c642638b7201a403f8105161643e4947835304c618f40b98b3f21f22c2c03f81010252041414388cd20a201fc080845309d649cc5008b1f134648947928a5684c716e40348b0b0c2201a487c8b0b00fe040408282870b720d4c46680ff04c6127c25185031bbe416a131c0690b720d4c193807f2592105c0808ad9093e43e45858105050e233493982c701fe4a3c033826705ee21e462585c9053248848ed856303da1384252807d028a12cc2a0802d0a86156c2be8307244a0ed43dc87bd0efa1ecc1318a5d138a423452a42638482463c10b82631e610c1e5228ad7195609042e78306919b04fc466826690f321e413348cd836e21e67de82f68c2327ec17b45b980d201fc08280ff052a43e42dc805917da01f40218879142e127c30884b303da05cc4668fe31fb241e490880e6919b016403e804300fe128c14a8bed10f20a1c2428261020203d419385f309fa4a7446684fd24e613ac4ae8abd13462c7c50083b521ba44a24aec4fd1207358458f838d14012336163922504fd21e62f8929d1829216e51f8ad5043629e241fd31f14ad1e168b6931d158116e6034807f020a03fc58590f9251e16e433383530f0a010c424863d1f6606ac0bf8b5b1c3d1e1603485b906a6098441f91d3093e35143c2483f80d216e46868353093e476c3c2c8b9157916e613085cd00d201fc0828101052a2c2c87c928f064e0d642dc804f253e1a1428686950f0a487c02182f7149e22b434f87388f0b1a5403f82952032013c7d4810501fe2c2c87c8bf50e62137c17b813f0f0a41743e8849b0d46125a3c2c07f0b9a04042fa844b09e21ce69398d828b7301a403f828722de0d6413090f9251e3d7c90888790b7219943ec921f2656010c0ed82f706fa40f22dcc35900d201fc130810501fe2c2c87c928f17ea16e4177813f06f2063436ec8a7167d16e617b922116c910ee354818c812f27044f6858513dd01ce8c7818b0e7237c471b80b301163d8c11a8e8880d301cc1b1889f00d2025c14b843b00e60d8c1ac86671412102c2cc85930b72099c504804107b62a8c11790b90c1e489c24d849f1d7e08da2dcc6870cce0054128825504f21d2c3578c9b217228d221dc07306c6227c03983630dba025c00a859300d20a5c89b8165087646c44539326887701cc1b186dd0b321bdc04b80150b2615043438069052e44dc13280b50876145651a89db046d10ee91088b9149902d622587d110fa1b3a039c069016a01cc686836080e702d404b8a0902ca005403483530cca1f64039921f26560a5c021804115e616642c986870876099c46682f688771bdc93040b5812e28240b28015016a0d8421d86dd0c5216442cb86270b7201041ed8aa30f3e438c3ce854104be20fc55180411412059400a851512ba322c069889b0856238424d45b9812e10ec36e86290b72059c2cb8591016a0d84504883f06c20b1c00a851504ce19ac61e85c911a2467c3c2483f8d8a19dc18882f68b730a2421dc0b506c20b1c04b8a0902ca01a414b86dd0546141442d843b0082097c41f8cdb1cb2034a21dc297226e059450e843b0f0a240c2dc8471135928760b28e5690b702d436e85050546025c14b83611412098457a883f9412059400a804320ce0bbc3cf822f216d1e168c78f611bde) (ReplayFast.packedGroup 6 0x15f42ac88d50dee141434e88e91a5a137c3ca413380d20efc504807f016a04cc00a826104ca0bdc24f84a3244240f45e08a4f115a140c444904b03b64182099c069050a45bc1d88165141201fc05a826104ca17cc2f181328f2b410c0874133858e0bdc24f8a171f4a489c81e83f306ca218c8c78a150f2a065409947959bfe382471a87951c6528566f58dbb1bd21e546e349eb86ae01a242dc6f70fa101ce132918f00e615548b5483581163aea3eeca15071227aa0b5c393070e2c5a05ac07f06be01a41e083bf0752282400a826502d61f741088a350c6e276c02c888b08161bdc05a47dd82d62b0c14ec49f038222e20b5c069050a45bc03f835f077e0ea40b28a0900ce098413285cd064e17d45da8129042228d47f88637031e4124024805900aa014c64681732236102c995839b0afa11b42fc816b123a00345508979106a29ca0b5c16b1b960a7401b82d71d4a3b443ee8bda853b3a1c79f8ec11db6216c2ab8089053a1a020b5c00d02d526ce17482cf1de105ae4d9816b15e22a5c4a38835874a052c06b81f7225505ae58a8389106a29e45888a3f15aa1e6c0b54bd197a20ba41678eee97a33d3c16b8ed4962b0e2458a87050c412ed61af8069050a45bc03f83c102ca00542f985e310e617d413084a30d12127c50b84fd0812070445c85b910c62eb656889dd07162aaa5d5c6ed0dea1be44a04b99999e0b025bdd1371f3e2b02520cac122d126d61a88068936726144d989bb131a29044da49578696255a557cb251d362812404c1b3035a20224dfc2290a221a9410c80010452089c63f85110032006c5574843943e26fc1c18a2085cb07741bb42cd8b6216bc75d42cb85960b941668e10859738c41658eda851f001c0f6828f01d600aa04dc09b10852b4e08d874a93c30cdc4f04405880a320400c818c830709940c1497d9e523cbc35d8f2686630cc41a4833715a50cc64c5833112f92dbe1b88b6e90cb1c5400a88650e9505660ac8b7a934326842e84b918b62174a5bdc0ef25612de601c8b8e96ef16c45c742bb8a9e0aec7fb4ab9957210521fbc71107ed2db60f18ce0967b0fcc633894096073134229482f905e1132175c2d305d6383a579c1370352001c0154ab98c52060a538c0d1242929660f9890494a713b45bc49718b92028c5e78940905f2b648fc47a7830618a420a872c8da3470c5fb837883071b440c187a7051225c4149882e8da3060c3688d751e423c2401992f112fe46b24f7cf0d047e35ca368c1830f4e0a244b889750da2450a4b8c71525ae41043748cb692b30a2424248f7973a491a475c2c5207a2ed246ec71525ae18ba45acd4914a120be3688992905b032c05e88708f4f060c368872d9a92295a368c183082919be39680d28cab005435090628c0f0aa419445d38aa23f7410b41c383860d3c46245d185e246ec17c45c58132096c2e545a380c621c2230c54f0ba20f72123c0d7048d060e0c18b3f08c2060c52b80150b2a18b41f082931722168c33790530cce30e22d1c0150b2a163c31683e10b52189c14486190caa2c0c2e28b3c88c3174c0c186270c5a0a4c14482950c32168c52b8b9108c2264c39491431d9625d458d882d058e23ac49a864b1a711186144848505260a5400a861917222bcc6aa8b1f22861fd410790fd066a2c0c67f85b10b562964416825f0e0e114c22688f7077a13f405191f900721ed4101845507f611843c584190fce00ac07c80f7028223ac1398a708b47264c52b85a30ada181c5798b1b196a3b2c163882f1f190ca64b8832922f919be2c785950c5a195202ec05d0f4d174e00a85d30b2a163c31683e10caa1724133844309451956226825f16da1a322e9c1830526264c0c18a570306189c3168289052a19542e987291722450c4ba820f11ee0be44988abd01f223aa2e9c44d03060a5430c89310c0e011c47b8d551606174c07c85b10146356232ac0a7019e03045f085d30e52127c17c8abd2286123445c820f1715174e2d186070ad615b446e8af288570e341dc41838b360a4c0c189af0855129e60d82128857060c52f818305121034242859b052615f4215840d090a0a5430c8d5515e633fc47b882d233e153c1078a87164a2b9466387f501f22ae2215c61904be174a0c1c289081a12142c8859b0b2e189c3168293052a005425384530892033c06880c10406060c19a834d075a22d4438811102de10ac32a866e8307129c22980c101a2097c06784490512103424285910b36165c3168293002a18642e98d2f1f0207241fa8bcf005627bc36881831381174e6aa8a591d1e33fa253c289081a12142c8859b0b2e189c3168293002a129c19a88b50a6a174c46882668ba7033c12f80c10886322c43844a789f6174c2c8859b0b2e189c3168959089a099c1448015234a40fc8d384a70ca619a47c68f8119ed2566149825f01a2110c4ac899b9382264696f8ef692b300541d584a70dda18143298378905b355467f882d0ba9174e30c862d0c4e165c2cd8289081a1214529844d0b22174a462c8c512b2266c1c1899093df3a5c77b45d3881a0a2400a86191aaa2e4457988f719fe42ac7fb87c71f8a3f3c2e985a90a82194c52c91a50e9227ba52cce4f046635624f7d1f905e23e341f68726838727bc0e14a5384be110c6aa8cff1d5e340a4b6c01b115d161e2c38fd112d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdb236ec073082a03a4123801504c20a1c90889130e620d4c11182210f2e126c25186dd023a04f40158b3f226a45a23cbcb3f0f2e45a236ec415002a1b744404731852e244c7cf827b0af711b48b4453191b20b5c7528da51da50f366e58af50072372c57a83cd0f9a1cf40578ba1106913de014884712bd0fe65b5839911710916505838913d106667cf8ba315b9044e520829681d3099403980e9113215ec40885a50be6091c0898291050a14c48b48a57121200542f984ad228643f44438d510882066400b83f90c21066630b9119246232a2089c36101d3005444c85e30be630f42bd835104ca242416388110b4a091c039826101d203d414392d3128a044c1928c3305de06644e6827e833323f497f809713da0f4c0cc8195088213da089c351058e0c3424283771d96091404b8e7e81d315ec1a8881104c20a5c520857b11320994484835104060a5c123871b075a0b1c408801504c20c341898223261a09f411080170272050437f802b01d211ac65781128af720442d2857b06bd14c600a8f9f0452089c297805b0a6115ee5e388990bc617cc408807306c60a148b487310af612b452b4731890a1cc47658abf1cfd22664088b3e9103240c4438a4e85cb00542128d2d05ca40e2407c47116591f0648289b108e226da3d8c5fd102d184e1c98387161d03ae07588988863274c28b440586ae0a5a123c247002a17842f8840510e601cc13291c70c264b4c218804f16e61684632850d0fae2f2c35191e5093510c600a84308c27099403991c7048e00542f085f1080a21cc60a895d009e2dcc28687d717961a8c24d811d092e4cac0f185319a5a45a2283c0150f8204f44404247802a17842f8840510e61c3c33a85f50d6601cc13082650b9a0c9c452880f100a141c44484ff0afa18c420691c7162e2fa42fc824705224b4c5db8dbd24e60d641928ff92442050c01685310982297a298ca3d0f7e2acc4fa838715ed130646c8c111089091e2fa8a5f048e099413080730be21784202870f101e0054452880509fe222420691c717d221cc1ab83530982185c3098203052e29845178c4e848f099413080730d6617c42fa85e1080a1c3c4078015114a201427984ff1112103458b91c717d221cc12388e4873308dc20342478c6219d400a832707e20fb4560845f08ca0a5c1d883bf06aa3324561815d053a01840f68499002200b40b9818d0c8e0d9414c853105d21fec1eb87cd12761ec41cc9349150e2d641238ae48a6314c4422ce7b046635f2298cc111bce3d242988ec087030e044f3481180e621fa309c617245d13062f085f1002a0eac3548d372096222417781db102213045e0457ba2863b2c1fc8bd4883f17d49688b111a360fbc233846d01d6107a202c07310fe296c148916914b621141a8828507820efc039887f0b4a09948e385e10bea17c400a857b09fe1b1c4df840514a212b48a1864d1282122c41d44058d8e13fc279826500e6471c2f085f1002a098430988890d52185c17b8139093210145d586468af70f4449192d10936128c58889bf1a3615ec08e86ff07f2125a422ca5b052201cc43f916914b60a14039887f0b4a17d44228a5106be330c55d8731095921161328073238e296c42286c709fe13cc14283c1077e21fc2f085f1002a0984242861311120d7c54c8bd5249611946648404908b0a141e083d125a2126c25188451a36047437f84971dae0d7a52dc07310fe16942fa8015187e31345e38361058e2f8425182ef195e296c73f4c4d84ca4b4c14385e10be200545e3836101ca30f45f083e70946121465e4c3f80e621fc00a8261052e45a456091371f3e088c189909122322222611d2df15ea4b7c15343d18dca0f42089cd21231e044a309c5751022184c8d14c1b9892120a3f9c7f325fd04c654f82cf0f9a3a9c6e7873d02610b4e57a87fb05a62fba608cfb70aa641d24aec55912b9244e5608912836306c40d581ec8fef15b4804855904fa2b7458b8fa708821fda5fbc2e705d238ea5f7cd690466397a5f6cd4d046a3642530c5f10fae4b94530487f882a3fb420641d7a5a6075c4a281fd10fe07b213fc27f1a252f861d685f11f8d2ed60528790964708cc6ae4b179f3e08ac54c4b158d3a3faa588c0150be21a843674af59da20b5c79f47af8c8644821b9c1ed06e61eba56ac79f064909fe8c788c704fd29e696f8f3e8fe70b3c1748d6f047e3bca150c21718ea0a82257c7f3095d293e67292df1e71247e4c0806d123d244e97f8912942b367459147958dca1e524d9cd85231a3ce2471c2ef23bd231e07c8ddc824b46d409248ad8562231a3fdcd9504663a523cac6ed0dea2502398c485061a10447658bd083d726cc4714125845231fc3988510816b049498c4073887601a414283bf02ca282405a89b5075a005413280730086084431b879f13b641240c0849b1dae07aa039c0b500d20d541428a0900fe01cc0b385590a0a0a8c5eb8af480e7128c24f8165142e02d40348355050a282403f89b50816121403986fb07820eb41308265062248846a287fb1082474c24b85030be22f5a039c40b0946127c00a85f30bc613c45d191db1172289c3938073263d137e8268068816b02d421dc29100d104ce21d8496816b02d44f582c7002a0984034807f02ca0ea41df83c1050a45bc0998043146a18dc02c80530816) (ReplayFast.packedGroup 6 0x41ac8338d1e924b044c38983a9162a248e17c814118021052115d04b0589044e14b826100e6044c17c82231f1a20fc4728ac1233e462c0e084ba84470be45614113852e08ac1118073124a215c38d83011246338c281849b0af63ff424b820308223f0408984a8924733e4491492584462492495c25119f108ae111822b124b17c43efd07f037706ec20a422b80e6215c85a8f8d1585088e14b822b137201cc17882ab058e088c34fc8c109c7463c77b4223845601cc17882af023600540a085f11112204c1118261116d08ae14b833500e60bc408d82c7028208bc115830104c2138c492872889c717dc3ef84148457050403982f10236005434f826104561aa427186d11112089445b422b8d660bc416385d1207a141411589259f9a2d82289cc6706f90c6e17082db05c638c2115cf231e12144c78e4113875a08ac18c831b04f6044a165c2cb05b1248e7c680290cf62b3a489c22f052d211e2808a98878b0f14423441f87a21c4c1d4841e921f476425c4467a4da2d8a20fd2d11a362c443678467083e4c1a233c46711c9241e1f984b8920b160c43448f19256241c4928383121d231e8048add0505226614b888188d62392233c3ef08cd05f60be80a4908f2e54715483581d620ec7d348339f2600aa140c281044d20767fc8fa48c83190425c48119ffa126a3fbc0eb08d91f7671282ed1e7d1efe1d582bc8f2f00ac0758c828f130aac49e83788e7325b47ff4731893615ec24b46f786e22b4a36ecb8108e22dc2353ce2502c635f234acd9505ae35a2172c1af15e50ae615c82e488d34694234466d99420dea309cd69090636522bdd2ab094514ee24d8d4517a105ae0b587dc89ef294c5bf44db896609fa122c6130489130609d8cde87af06f48248d8e87a702f4065802a879b08fc96f4119808a491c2c0811906ed0e665548ab1070627621b6c96f00da286a172cc0d15a90b4e27f81be84ff4184245801684db070424f42479ff20c920ebc30f0622044e1b984c903d903a607481128267459c09992a9140504ce1c98387160d04c61e98a1514620d941c583d282270ba46d482331d4103a6174823f046a355a048c66d092d01ce00a807301d209948e3813303ae1bdc123885b0d0a1564089835506ae0a141e08291077e0984048895d009e2dcc2d0850d22d2005468b861105ca42d450b40918cea00542c9840d0d5e229c318827f012204c451382d31f0e09b2169ca270cea00545d685b90b0200b4136d17f02f7463c3fd4131812200542068559053a08dc098862313ca27e459e83930fb904c614e840d002a11540bd88f11b7204c488d858106ca00b4174820d0ff60f543e6873d04da3b1c6e48d6301f22e6a136c7891bee32e46cd4131802a16e4169816b05d204c2048c0150d5e18c433a83f9012209b213fc01509fa112c0de817b17e109b66899305118e2472048c40d002a0a7411b8091112211540bd88f11846446c1b292df1d721e247994091802a1abc2068675262209b431189e50ca6129457a8dcb007202441eb426d853a103400a845502f623c413f911b06ca0db43c4826d1b010db662b8d5a84ff2bd46e585310072328a0bdc49b0896117c4c1413380e6044c14880e9082a09941308247238e0efc1e0828506ae0d5409983cd002a05ec2f985e3166505ee55d8f5f2422335c5828389168904ce7cf8c7f17fe103c0ee857a8227099403991c701d2091c00a82610226156442d86f703ae09fc09992d3128a03340bd895d009e2dcc2d0890301c64cac286835317823e7409c814106ee20ac01589d7207105ee34280150d5e05ec35488c082f70d641928cf1005313dc4af802902f504ce00a807301d209948e3811303ae098414b8ac122d20a5c13f801500e603a413291c70226075c37b824710b609842c9840d0d5e229c09988ef09fa0d647cb849b1f36191485b4133802a1abc56086851c2e185c10182f70272050445b86ef24624a1c32380190266001a13fc01500e603a413291c70226091c42d85590b9a0c9c13f80cd06da2dcc28686950e7213c426d849a86db01cc13291c7048e044c42d801504fe033407492d303ae0fe437b86850d0e15642be86750b9a164c35788a70c620db41cc427f80e600540748265238e044c0eb86f7048e216c342855904c20a5c56091690b2609fc35743f991b229e21ccd2730c620c9c1ac83250532194c7fc922719e248842fc8143093600b42758e1309820e6459a87050c4214ec419881d15f10e6635387bf162509fe3188675052e2b0444888d904fe0db616386171a264c1460d8ed084ff09fc27e835909363e6c919427f95822934206835907f22f5c1cc922083af1bdc3438559051a10343578485045606641f686ff0fee126a089c0e9048e01cc130826504fe0db40898945002a10540eb87851ebe0df2089c41502250db613f826504c201cc12380e9002a10541b689450dba0d640ebc1d724491b761a9830d06ee1e121b6c073082a09fc130824701d20a5c7af86dd1f3e0db236ec353061a0de43c2436d850e2d6a13fc26504c201cc12380e9002a1b7414b836d06b20b1c0eb827f24e6484420a8327043212141f38b1f076a1ed43c58a8320662d1a1b6c41506da0f3697f8a5686db0d4c193830d128a0ddc07a8415157a372c57a8b3f0aae3fdc01c83cd0f9a110439e8ba11a2a)) (q (ReplayFast.packedGroup 6 0x151c7ba48f1a54627ca457c2cf05d235ba453c2311d21227e281873091331b9464f48098aa64802353c195208d19ae2938b7289bb028426e88e089db2bc44f184ed15d919562aa8fe08c9f1ff408341398fea04e40fb892889a713b4533447783e2296220ec1670c9d001e0038293113e0d8a15ccfef06221d22123c575080d04e63fa8996816b01b40c84007803e005412382ef027e04e40a082b905260a2412f8069127a10342cd85910b2e18b4313895906c20eb4459841d1132026422184db179e00ac24d820306f202d4003441da03e0c940f18157083a279215cc247028204e409f82ef003e00541338293051224f4034859b0b22165c3168627081a0d8432a895908ee40fc8d2866b057111de00f829306c20eb4144826708ee0b1c22686a70936467c37f84d3092d1a9e00f844d05260a241b0826708ee467c28184d39a421d24460424785120a4c24f84a3058e186400f801500d21054206859b0b22165c316862712b20d8432a83ad2416326c2a085a9114e029c17b8311061e232433b824709a640d41fa8809115e27044b38d21231e1a9a457d18f11e2139c68488af1e7923c66c98d41115f00ec2e948a785260d841d682f704ce0c4454d4899814e0eb400a809911322c0417b8541062230e2447c88f1e75226609f909e911f3dcc76f8ec511623dc2246c021091a368a440cd0d111d091e1d683e30d8a054c12342a7854e2bd2407c929101e2cd23dfc7bf171520f604980f29023003c00d89be8c830f0c3208c7c8a1314242858b6883f722b499540fb83f620f407d477986ee303447d46e994c62742354c1370a1d123e281848f1b4d1a2e4ae85a68cf72794206462b8bda01ca2f3cd3f047e38b2273c8c500da23c200fc01f09ce0a4c03944e7803e01cc314834580d21052087c3451fed024637784e6803f007c31489230121007e087809104c2005434785990b260be4178862925de1bac09f81410272007c2f1801707c2229c35482af0e2e080c14b88b7115e4d2a00fc01501221a3c2cc859325de1bac31282f902724bf431482f10bee007c2f346258bc22fa22f3c68f0c520a5c00a85990b264bbc44085bd1b8a30c20ccd27f15b5024604881990bda043a0ccc199012217cc2f185dd802a13d638b83e0833302442f68199021d091667789908333005404885f30bc617b414b85f504c21a3c97792fd0b261abc45381990946126c3228f8d06f2091440880290ef226ca122cf8d0af6005409e84db1499066600a844109fa11ac0cc840d20fe27620ccc8c7033223cc88c409184ca0984122862b0bce0a242f585dd05261894314809087df1f7c4c18f8d0756194a048c93d012106fe1f78d2c812300543458301159e024433d81bf062d024600a868b06022b3c33d80910a06474c0144091802a1a2c1808acf18de13d400a84150816127c64d8a09090a0242122c015048a226438b86e90bc217c41f046e9848a226438b885725de4bf437489d69133091400a88990bc217c44f3c70f07c1275e4c18ac291330914347859918622262419ca1f14520e1451042b7856e20ca4aecb6d09d1241e2388ae891a30c0467c8f8c8fc717843648fde888f14d422342c983be0b223efd13106011b7e0689242868f027c7de42b5856a0d1a077c0ef21d50a0602d82808d870ea468d423984122f7a10fc239043d11fe293847e888f14b446843af89da1b0a164c1d1059109fe1d28eea844b00543f141139d3a12a2087c26104ca044c2f985e3021e0054251849b00e615ec112814105e2489c322893d20d648f42b5856d09b610340b2839b10e22572112c11300e6043c24d84a304c2099400a827f13ae20fc1d78a26821f044c27e8225088e110400a85e30be6098403986df058e0be40a0893d093204e42be859f20d648f42b584db120e15b4409840d021e059492f903b1b7d1b7e3ef8301144e0ebc39386df13b10ebe67b82b512f108960898441052e11ac03985f30bc617d4223801509fa13c438d89e705f20bc411283af127a14142e849e78fbe27661808a4c812302442a048119022128a26dc9bf0f2d09fe13f84db03a6078c0f28f9b109210324ebc7271f1a19147328cf889ef13dc50949d3860216047c64983860242d47c6481396da10021d7c3af055e260c61e816f1026316a4dfc3f10fed22b60ed81e31769089600a829704c2046c0a0822f0be60acc4568c2d002e08944cc48ad856622b24dbc01117f926c609e81370055233616088cd057d1b7e84183ed03aa1b7a4c1c27d15391ebe08d90b50f5e0af24afc0cf008d24960758fa6822701cc08948478a5e19ac9274113908e091409f8112908f0be4122c0730489143e10c80010a1d09165618113048a215c20f8f8d19f205fc13090bb0fa224f220fcac306030c6c74c8bf2848b01cc56182450602044c86b8f8d2262351441f8fb9233d0f0e3728baa868b00e45074301822609941694245822631ec14b411382260a141308265124a2d8456183c3060201cc7f18a5f068a250484d85ff19de09148e985031ce6066c50243c3924a2b0c52f826102260a141d487130bc217c403983c3083e3e340e881d30d8e412c58a8941002a282442382bc924b01cc4928301124525768e985d092833474208493d8816105402c8a34924b044c1e181d304c229542f882f9050a249437689a10646) (ReplayFast.packedGroup 6 0xa440348101050e0a542d2807500ee09ac06f80bb004603fc2be80670a861ca40c987290a860a5413582a30afa03d450b871b233e2d7c52f9199164a325490f913f25c61c3404187b90f761df44188241037211b494085f9014618840bc85b101ca37447818f11055200dc86680af0792027a0bccead1b863aac0bc8fe68373225421b83e3185a40da0c9c2950dea0f9c50b919f16be297c8cc8b25092a4b8c01587b90f6a020c3be878b048227b407a80e51ba23c447878b61006e01c432590cc81cb00fc1ea87c30f9a1c7c39e8fe71742374a040c29100d2040414382950b4a01d403b826b0546037c05d802301fe15f40c98729233e12540158899164a285c14a8b5f25c61eec418870d233e1acc04084b908da4a042fc8c1901ca028c3108499158622046d78a0f254e0d720c9c6b3052a09ac151850501ea167c696856b01023c846ea8f091e26108c2a780391e3643347d68eb08103285c14a919f16be2c9404084bf25c610dc3da88ad0f16090c4f640df8176008c07f8101052a156413080df0b4a1414151826b11aa01dc696856b0326467c21a88e9097e475c96d4193852a03d40398dd51e123ac401c81898aae2f3206fc0df002a156414a80730bc2279a06fc1050046156414a826101fe040412488571fb230c403b807500e60a1c0fd816712ba1bac664802b17ea05f40c4889e8177008c0808295064e02ec2ac826101be064c1248fd9186201dc148828702ce1a2a0c9c2910046037c0c986670b4d064e19391548177008c06f80230326199c05d4193850e059c19380230d1a1c5c2d38035020a005437580ff032613a40ed8055063e0abc43a82f9008618f403e825b0d5d037e14889ae81770a442d340b3841e40ac2688c54813f15943248764806b25dc5238965067e2892011c09f020a03fc080829503be06e41cd8023089a156400a80350b4a14141518fc911aa48f403b80750ad61f5c039829104c2037c17c83011732218c3bc8028806b00540808023089a027c14a803500e602ae17c8301157900d60828101004611340dc81df013e1bf407f829500ee01d42c98035199200ac039828704c230b40b3820105f20c040148862806b15642ef8be90bde188c1458068804710bc0ef809f0dfa47e40558023006a02ec059431590fa302a05dc07500ee041407f849f103a332426e80bb17ea22f40348287108d02ce37e842f015600d404f82950a0a0a8c21f80210775008e29c8023087d02ae14a8314806b005401a932b00aa01dc2cc859319f900d668686fd085e47e41cd844103be027c08280ff052a0a8c5f8843f03da020c22384b512e60a4414a82a3020203d4034871b066a02ac01a8365119215a45ba40358166387477b8dd11d5600d435340ab9c423bfc6ec8195015502ce2a783d50f861f3440f873d049e3aa46e180b31c09093e2d8824e888f027c24f442f89e20e6e04f84a28373027c37e81050202228c27e844b037202841cd442d8c0e0d321f2d2ef2479077e04f810502020ea40ef8069036e0f9204fc10109ae027c1d4806912120f961d583ad0752414437583351182318a04fc291013d0c5687c8fa9087d0aa66e88b851d5505466fa86b91bb902b60878dda81573c3c0568dd8813f135c37e809f002a0414080828702ce01a407f841900860a540b780ab0b4a0a8c03a802b01be469421682670ab217d431188d5187a1c6c80d40dfa592156413088128157010c27482a90cce1e7c157886d0d5e4bbc97e8599085e111c2f185ca813f02ac00a8069020a03fc20c84d7008604a40808bf5013e414c03a802b098202840c3927308964144275858705e20ccc14c8331221225344fb409f81561bf41f2850902e60054080828700d2135c16380430252019c04f802b00ea2c7c0a8831513464bac06f912a813f19d400a90f9013e164c1338017231e18c46e885fb1e210f9600a806909ae010c14a85a50a0a01d401581870ba102ae00a8101050e059c03484d7058e010c37e80ff01ea12a44c682670ab2178c47483e50106006487c89fd097e12e4456871d09161abc19a84e3231e37447858a13015526361308c4b089a028c5cf44d780861bf408280ff020200544c684d703be45ec0028a0b231d135e20c84d6931b040487c89b709fa20da37ecd17143e10ec07f846d00ee041403a86fd052a3e641358cca92ab25544dd84ef131928865368a3f139213be2778c2e943f137c07f846d052a4bbc2d24a17964a07e44d545ef8e1e17bc3464a15800a2ef469d8c36942715542ab8f10941f3adc70291611d55282e16383011f1a160427e915888a313ac22888de940717ac03940f380a603ca18ac3a507422b5a0d8c3150451037e5a380df150504ee4bc81f9156904d60fe81bd026a04ec0d849e9961a1d2428143f587ea27a24face7b25e635f24f9c1fd128a06da2b8c57125d9142e06f850b0e6527b65aa91ef150d27a63c880e2933f194c5b783e2930306546f9415195c2267c0a8898091e30b8c98a41b1948606c21ccc1dd252a4d6a1c0c903161a0e64478838d070127660258d7093673b3478882d71585259e11e823b1b2113263528c0a86eb027c26485c706e922ee45d8ef505aa392a491c5572025018e10280630055144e00a851291f72bf492a46a1802a1a8440248f39762365a2a3c5471ee615347b845478a8a))) (q (q (ReplayFast.packedGroup 6 0x4041d1807700ea129c2178209023e00ac05085bd07360a5414884b50bee0b4c8258aaf048912d6011810507460e6c12680ff01ea040403b8075094e10bc08f8209005602840f685270e521a3c8cf84a907da12dc47a88ea894f08248d380a31a9d111e01c8876887f3c349738eaa886f00dc11a8882886b1874683442f988e2852211c205023e0c645e2802a87a3025c5a943c99222412a1d1c29107450ed60f88d2286970d2c1a4834f15fd0d2e4c7834b13150e8e4dc832700461a3a157c2af108d0e6e1438485049b008c20540498012012412682691ffd06c637686e50a2206c21c4c6e506221efa1c2c71706aa1e0a18fc287003d0a7e12d8c12843f096c2d941098f2a12e203dc29500e501be2b0854b043d012e0378e6900f63bcc0848d6f00960c7c6e780f9053d0c7e03d8ef300de39a411a8561021235bc132851b1dea1dbc3908c9c8213042401f8ee2821301ec779806f1cd208d42b0854b17ba01ec779861d1dea0c547c683151d9e01bc734807b1de6158411a83b5232d01ee0378e6900f635bc119839a80f73b8c0848043004601bc7348c5f153e1f0c38f92df046201ec7678eef1dca28d42bf83e91fce12840348a0900a601547738455094a3ba41df84dd03d901ee011840900f506e6204807e80df01bc13b8ea703723bcc2b78289050e0ad477a85b104d23b8c01f8a9f231e261c3e1881f04960e2476d42b5803e4bea0dcc1b9056a35bc11f806f050e0c7c77a801f05e23e34511431f856a35bc03782771d4e09a428d876d103e0a140dc823f0b62092c1b28edb05e23e3441982d3108506e615a8d6f047e00c403782771d4e09a414482850a3601cc3b68ef5103e16c41258edb0c3a292c1c281b8856b15f40378289050e0ad477a8315003e0bc47c6868f157d0ad6037828700ae09dc7538269063e3b3c03c80410086373c70c82e1204901be0378ef307460f246b7909b0aba0f442a583151d9e3b6c1788f8d047a22344ad876f0e42288c00f858d052219d415a43c9874601bc77983c90a361db438f89d508e245021e8c61d1de90e8e0378ef3074635bc05683c9890a3b921d1c06f1de60e8c767823d0a96426c551855d1b9e400c3b787210b120ed633f8eee874701bc77984851dca02b46b7831f80ae01a41488a35021322e429440ad8a9608fc1d1851a80df01bc163852880df01bc6e7909900363b8c1c0850f046d01be0b38d6f00de426402f856f045202b477a88d506a6053a056c2c720de1dd43e5831e80df00c41da8ef5015a12140378ee51d9e08ec91187750e5e28e477740ad876a3bd413482770e6a3a9a037c3b5014e099c2428ee52132006c007806f076a3bd410283c9052e18640568e1501f2042477343c9a132016c2b781b10bb2317c1df83c110f20dd49608ee30ca208dc1c0c8b9231d02b631387f680df029c1028067050e0a445e390991dde01bc04580891dce3a9c8d28f5d1db6385460789450cda0e02037c01b0092003c07a80a7006202bc39b8693015a01bc0fe8163046e38621dac0a70ade019c31485590b42007c4a28c5f0ade18a42ac85a1073608ec767801f076a3bbc2ec803104c20a1c75390991742003c024801b0daa1cdc0a18693099638621dac0f5003d0e6e96f8ee2863f0c7c2a78ee2863f3fdc771431589be10ec00f42eb8b621c8a168c2eb05a2388a169c4ff05a50bf600a889711950b4e36982a9a296007c06284ff106d0a2e90f848d197d09ae3fa83bc80cb019413292b6837f097c461406580ca156495b406583f613fc1698f971f3604f409b81bf0046141c00c80650d42167a0dfc4ff037e4adc1e88a0322a906fe27f8f9703f600542d2859f0a0a007c86d81bf11c9096e00a831484932fdc3ee41fb8bd64ada0efc5eb0da5075e03f87a6837b1c4431741b98aa2129a0c9c1c701ee068a0c3cd6d1ace1ae46b741459d0e0b5c72e40e583ae2e6206fc5270a461472003c295000d02ee19b8c42815b008c47640818cf61052030c307089a40041f140238046102426f80610046102484a85e507f601f4021802d052a169433a804f020a03fc370871705f20ca45cc80810602463a040cf1109063b32030c023050e235a011c0610102008c04fc35500d1008e04080610cce008c05d857d00ce027c3468ac314be26ac3808717142e2c941de87b90eaa1df41208219064605140b4812905f1027e04f828702cd027e04080610046199c3468717142e1c0405d80670646051418081291356176c592406180460054082808101fe027c03080ad167e01dc03a86eb19922fd401581870fbd02b6040932b028a027c16388810cca02ec0308023002a037c080806712461b847c7871713562cfc4d98a17164a01dc1da921f0f72020c3aa816903ea0bb40564061813e0b1c040810501fe04048bd80610fb24cac44081db1172212424c81bc80c3027c163917b0046005408280ff167e01dc03a8cc9053a497c030409f8046020406f80bb01fe040404f89eb01ca099c7d68179a31e374478782fd1e090396977846c813f008c5614081852a09ac28280df0176008c07f810101ea0a44034809f1a5a02047908dd51e123c4c2a7842300723fdc78d87cd1f5a1cf45d08eb081030a5428280ff04d6027c696923d01020a442d280770546008c080871b233e31f447484350d624c1c616409f8102) (ReplayFast.packedGroup 6 0x19c4d181f91692116484b87550f72129e1e78b4c88b31a3c8a141f583f20e343ab81f488831664347443f89d6113c46f43f3969e1c2c58f43e587ca1c343838b6687cb2c9c3828b2a849b065409dce3b25be093472483f30276351a126ce3b25be463c11f823d046a351c7118e03049a0bae8b7830d1171093671d843f049a392c2a782eb1b660f743e1881f07c90bae17583f31a8e04ec22c42eb9c9238ec21f824d1c96153c12f82eb1c1910fe01f8e3a827708cc11d8e030276388a126ce3b0882093421f44419a8e1104711823b08b34b7c71d4441888201ca057cda51f6202ba223c23f0a3610be3b78721085d11062208d471c7600cc2238e4b20521f343bb854f042611046a384590476388a22cc4591c9211046a3813b0466380a22cc441047e351a223c4411a8e111c314823f1c91111e22382651b65111e2208d47052a007c56f4441888e110471e44479c764b7c1f98e49046a25647014441852a01fc1f9884a827704ec1448446827715bc114830d009612d4725862904c204ec2208e0c888f301c13e82771c1a04ec1b28447009611061b38e308277301c2208e4b0ab204ec13e84a708b104ee7e4856f25f608142be8327045231ac186835504c222e42dc8aad154e04ec8028a6e888315bc2e684ab04520c342208e3a896f15bc25b44b58ade08a418684b4896f10742d044b59c761734220cba507e6351c01884410f9a1ddc7188c3b1f7d12ae2e683f31a8e301c134827704fa116470685b100622e94125881f0eda085c16384a701be22e2253c56f040a167c2d08ca10a19116613b8e0d04fa09a4603844708b236cc13b8e0d0ade0fcc6a3828705120ad44bd8e4a88b30fcc6a38031117209947258ba50b62085c810824a888f0c348e7904500361edc343862d20d511061ee8e3a887f0fcc72492df047a137c711442f8a9618747d5880c87e7008c0dc83f308aa38ec2ab803f1c7a44dc0b383dd1e9a380a1f9ce3b0aae00fc84a8e3d07e6390422b83dd0f861c7c3e7857f1b4a380c4298e0c880f312c7d643f39c76425471e918f080e391c01f855707ba1f0c38f83f31c9610bc7018fe709560fa422c84a10aca1f1c7e283c7087e383426891f8887f302460285b10bae3f3c3b387050d2e205431d8299117110be71d87f90701101e1f98e4b1c7600fc2ab83dd0f86207c2178e0302ce015c67582691c1a3f4c5518db287e738ec01183f31c06101c217d0571c45101e314807287e718a42ac801f05190f9613b82691fa638321e8c2190002307c02d805f18050e6e4e189ca86730ce44b089bc86730d3c19c898886471c5434642d98d72085216ac25f21860a1412e424d8006007a123c97d1e023bec35b8efe848b08f466941e584f222520bec30325be35cc4348e6c82df2764735412184ca0a5403981210e1e00542f085f50ab2000c14a82611f9214140b78401128a412c3ef85d1158505be00192d2824303fc00a85e10bea15640018b110d9e15bc352816f134204820b7d2d3080105765918e5282431f7c56140ff8d9217c400a85e100f60f8407f86c704ca000c14a91c7162a104a07fc07b002a039414a85590ada0f947f586eb0c49039620a80038876000a059c9811c71022e32980e48007000c1d18101004603d40458dd71e1a2a7c3e6873d015e098475940af806e2e82045c39b07460404011808b0bfe029696f8dd08117022c07a823525ce000c1d180a504c23aaa052c7a10117000c1cd83a30202008c07a8db704c201de72780891cea152c0ae40759e2a39bc30e85450ac208d48d092228007008c08083a30736000c6e88dd71bb218745f18db680070e8c052839b020a03fc03a8077004603d40598207015e000c041808b0056048451683dd0f9a1cf4058817d083205bc7c581950f4905be08280ff004602cc10380af010600ac045817d0832000c07a8a2d07ba1f3439e80b10f8e3f143bb8213231e24040b785d482fb469c636416f87260b62090c39b014a01dc011807501fe04141d180b3040e02bc041802b00063c3c7668f0d1cda001420c81211c3a3c1c31c8cd305aa488c21b8cf7021a1dd2057c0f502f23c3c7868e6d02fa15142b08037015e1cdc3908cd30b1502ce07a80b302f23c3c7668eab1e1a0784413881f13be3bda059c0f501123acc7558eb50a92187466340a587360e8c080810501fe01d403b802301ea082405280b3094e05bc041802b023e2ef40448c3682df05bc0be81791bae18746ec417d9e1e1874786416f82de05e47878eab1e1a39b478485471e2207842b086790d8105e6516910282df375c6db8dd1132a31820aed10319a610fa059c0a507360e8c080810501fe01d403b80b302ba1be40f29173097905762548209023e00ac61682bd058e05e2059c02302020e8c05280b3089a1a3c8cf40b39baa3c7c7908f1b170e3c22052c24d04120e6c1d18101020a03fc03a8077004603d4059828705220984217811f005630b40be80a503b6057407386f50dce1bbc96b8501057a0b1c0b78fc30d9d05be14a83d109c505760ae84a9048e0c8a0aec9ad207a14bc31f84bd080d02ce08280ff01ea008c08083a3049a01dc03a84a7085e082408f802b014207b4122844101060e6c14382910be617d467684470a2614bc1f9815d02de050c0594447933617fc2238cd2848b041407f80f50046)) (q (ReplayFast.packedGroup 6 0x456245658002276a2b1c00116c91586000896c887b000421e455d8002332208fc001023d155e00085c08a9b000461c451b800231c2286c001134d12960008c9a8927000463f448380022f62231c0011091117e000882288b7000422d43b380020eca21ac0010f6d1066000874a87f3000437f43eb80021b521f2c0010d390f8e00086768773000432943ab800218f21c0c0010c6d0dbe000856286b70004286434780021062198c00107c507b600081ec85d7007c13342b9842241fc0018b0a840f121498483e683df161c1c583311381079614a801f0bda2cfa04fc1652571026e000826101360ae40b8811b05de0e2423281e50b8617e43438435013e04a41218207064e0bac0f781d103a60efc4718297185616044db926f19e21abc48183f907d60d1c1d584f109d62c7c5a88a0110a21c1c3de875d034214fc0e383b915010d1e4818a7f168a267455d8b1d07ca27fc35b83b9038e1f6a175c11b05de0e2404d8465057207943438435013e0bac22f8463081a0d1c0278f9c8573000434382ef0a1a2b4c35282b8868f0c3c18691dd25810ae600082ef02360e242498ad30572267a175c00101360bbc3438435013e097c08d838908ca170c0f29017052e0d540e08f9d068e013c0778381121e0eca04dc00105de046c1c4820708fa0bac187809b06b610d424185a50a0a0a8c67c837106de0f8c31e81ed07022252241c0010c4e1bdc33b435b85de2f1c31683c10a0a24ac14b42eb85de0bac1e0835a88fb0efc1b144658002189c43244358002094413c8ad2813f00040118069146a027c1df83470ac50fae87492df1e790e06232840c85d73e7424986270a09078694c8b5e83733894039c0731c5e0e0471683eb1b5a48743e38fc503c2381c3e68777086a34fc0dc92df20de08f413b82eb1c350fae1c08e2d00e638bc30e854f153e1f1c7e28fcf04be381a1c0c0731c5e10d469f81b902ce09a402b8ceb1c0e0e045518dac8703153c23e41b99bfa06e4713856500e638bc2a783c7153e1f0c3e3871f1f8a0fa422a857f1c520e047d68e070b62175c3b3918f0c9204ea1c0c1b91c4e37f454f87c30e3e159402883eb094a20741c041b99bfa01cc71781b91c5a10ae30e8be2837310d469f842b037110d621a80670bce4b7a21ac06725be08ec6848e1b0ade0e048c7830d239e0b1c114801b01be0a2413e87bf0d0e41aa215c0731c5e03d4712854f007e0a44143842b1a7e10d471389d524fa38b411d8d091c36413c186813b17f6384433a8482886b10ac69f82871c4a03d42428b8d1bf910ae7128023087638b48088e1a80e701cc716842b1a7e146c3ba87cb1faa3892215ce2500e638b42a582651b5a09847038089220603d400f807e80e701cc1328dac875b09f484c40739c4a18a42ac807304c2386c70380890aae1fa469f8023003e0a3482b8dfc80bb182402e8c588757011422943a9a5be3cda0d5c3a70f61062612882591129001600a825f019e1de2000c001000a0eb41d587df231d0006000800503120ea403441899726072c5d94001800a4d8400041798aae00fc10987750f960f62082d19310f102c62b785be80ef040401180f519a617fc058810504c208d403b41058072008c07a8901086a1f9c22a80748163008c66981010bfe311c0018b0b21f24a3c08280f502f209840588453031218f40d59363042106262a68cd282f3334c01c81891d6502c60118cd3020217fc001829501ea240454f899d168205e48c787cd0c36187c042808905220a1c39e8b1d14fe02c40fc842a8a9b463c2a682e719dd153632e8dfa8a8f1214726454580ae3ecc0018a3488c301a41df882486cf3f140cb424f86ce023c12741e783ce118229ec06d1345065e35c854d032d01e600180788a7318d44048fb68a534d3c485451d862631fa288c4852132103a07fc0150a06229407f8c0a816f02dc0d4879f17b109d62fe827484830cdc10d82408a130d4c274416f9ae239ac0b78f010466195201dc551007512d60ed81d303c6047c187904b057900ee01d8838821b1ae428b403b8ee6206c3ba803b05da18cc0868c2688ff14d423f4493892630821e4c015079107962e181e4891b004c246401d803a12d21b9c6f306e5141e001840c8593077416442a98bea0aa21c4c6f5071113e602d8854868f048c1a344dd804601fa26bc52b140d0a76163829c89a3081c4b842e5808a0b92265c0150da113061d88a3688ff14f423f44b5801e26fa253c0150cd90dce321837280bb15b402e4459802a16e2201c4f91925039e21280e687ff00dc2e943a3803e2cfa17fcd1125c10aa659f801f02420bfc59f801f05520a4400185f10bc2098414380151a520d8c1b0923b155e104c24292ff14bd0bfe59f82ff003e0a1c001868f14be35244bf8975233d0bfe59f8121003d073e2c98bbe80eb000c1d184df00ea0ffc686407588060a1c8b78003052a0a444d1845909be2cfc06483a3094a008c07a8b1f0692129c3da878b0f7a07e41d0800d0bfe334c17f8039120205e403a9029010a021c04487c3039e1c7c0a58fe704de29d2201c28722de000c1488b1f134611641a490f909be2cfc064802301ea0164201852d0bfe395c17fccd3167e17d45a88cef071e0e4417f8b5288b3000c52b43a387460a44034845889574a645a6445980060a541488b1f0046) (q (ReplayFast.packedGroup 6 0x22fc50d8a33074e17f406b827f14ca0fb4326847b250a200c40387b30f1e00320c9ca6d0e0a00ac34c8a711392119426981770346105c8468803100e1ecc3c7875f0f5606840c9812905ee0a647f98a3f050a22fc50d8a33074e00360068275060a181a0d1ca71139211942698177089a03bc05380c1019e0ac44cc81a3147e1d643d18d3305ed00ae53889c908ca29b42698177144e36e4321844d08d603bc05380c1019e286c0d183af00560e9c06b8759119e186c1c2815515d625a2321c177082e4234403875f225225a2158c0ef0056266415882f68a77007c5388643082e112452489c909e214ec5334643803e29c430c8891149227242328a670c0641445364603985e45d4846453b889a112405384fb004a29b2232c4f10ed10e2627d88a50d950dfe2cd80ea85cb0dfc1a640bf923a01b44bc4001802a06d40d481af008a04fc86880bf000203141b1835901d6244c38e81ec81d709948e04001817e04fc1b1868506b201140d781b521a200540d48001017a1aa43cf8ad503da11944428296817f06bc0da90d1027e00540d4804508be02fc049888501d620ac17286430a76104c52b8abd22d212b43f987190d3a0e24344453b802a02fc02281af036a434441580eb027e14ec1498a4c8a77005405f809305ca06bc0da81a908be180c206853b21f62cfa301c57d002a02fc04982e5008a06bc0da90d1105603ac442813f0352117c34e876b081a295c4d18a8312622d1c3018ae28d3b0d7c2068eca87f31dac1fc44b3881a2af205fc1af035204fc00a804503da02fc39043f981361eba05fc76b035e06a40f6845f036a126c1fc80bf186a12cc324c40d167d180e036860287f31c5c0d781a903da117c0da90d1002a01141728791081a0a4434e829109361c5c1fc8627009e125c32492d5167d1926313828511f50fe624d80150c920d6c23683f90d5621648b4469d835e06a422f840d036a48447af86890d3a19248498ba7199a45a2390c35f0e3b02f43cf46ff9e7639ec0378d7c8dfb1cec24e46f98d720e722a6c535195a1532356c429089919a6356874c80d70e4c035451d8aa23f3a16ec1db0a390b4616e82d088ff19a423f42598d5a096237bc59b09b919ee386867a8b47003c2d14637807e18da246c10102c9009e013848c803b006c00e42c9808a0b22247c52f091d14ee163853a8de71c4c47946ed917e1e2226bc8bf09ad073e2cc81ce8a93152439143f5801e0fd22edc6f5121d173e1d885ce867f176c48041f5867e07d2216c3270859064e0f98192826b04d4847444188820f82375c0150ef117061638982899b0d3419a831d85560c720e1c1c31381112e2e082f6830b00548b48425030a17cc2244185884a06142668835019e112a36dc0c921b51b5648d8a2286df0dbc03c409f8202027a039c2e105b601ca2e3c26705d6350a2e1c5c30b8e0d6a368ca5714be11047da83e08d9f164469240298052094413346cd8d9a2ea212cc25906f1028600a881100f1027604e80a103d91b2633388708d8f450c17946c1890a2ffc2364315862a33ba358c62b167d1a9e82989908ce727ac4da86728d3b48442364611884e184203ec0df20d501e603c807c8d2f08ec171cd8b05c6344a33fc28504ba0baa2f5cf5512490dfe274832885bf1b9437686f52242106216ec2df05ba04ea179c83f19ed07be0f785eb13810446284815702221ff4969422d82c6179208bc5d90ade017c1168697022e0c641799099050a33ac33f81db040a0dfc1798abc86ff16642518b1906fe1a2c27e8ac28d2f176402f867f21320a242b7822d02b60c6408b82f30afa1c9c5c1468b8052138a08bc05f21320a2410281d303c6176408b856f045a0c643458287056a09a4675867f0d27463c7558f0f204a3742345c04507a60bc422d467f8ade017c11683190bb23e322b3c70f0acd19ee38587071701117e080845e81170b1c0458300823f0be417b811f061e0b1233bc4851aa119be17382e9027510be21792228cdb40341b14665858e2282234d13708d115862b0822c8c07180c83982408cbb113450246558caa3872044c0890fd5195670d81cb02750c2e10d885f0db60c2a31ac635007e3292017c045068e018a004c0f90aa2400c7f08775001200ba0ccc1990665194e00a86290d22336444c4629802a18a443d4623a1ce188a2d1c0190b45192624d83f90e61190e02d883c8aeb0d4476b43fd8aea0ff4246802a8c8325d46a4463d8a6a190231dc7730a3e1c9231cc6b70d7a3cfa31bc03125990ade3c587a3223e09d20becd4902f9082600d84348357082415b400d801a06aa312c00d0e65188e00687628c4300343b0461b801a1caa303c00d0e8d17fe00688188bf7003440b45f1a082201220dc7850836240a045c08b117117be41d87f68bdb26bc2d38667266517ae46284c113c1179e7ca827d06b5179696f8d728647013c33083228bbf04b40dc40b7816e17fa122ccd3048a229a2edc231047a3a7a05bc231047a3702000c001016d12d600084b48a3b000428e41cf8002073a230c00108c1170600089ac88470004211416d800205b2030c00100c104260008108826b000409a408b8002022a28ac0010a2916fe0008d268b73000433745a180021ce2172c00105c91636000885a8b17000456945898002300a147c001051d134600084d08b0f) (ReplayFast.packedGroup 6 0x96c0f5804505920004923825f08b6118425382370af620f41ea889b08aa1f0c3e781430a624b7a0f5c3ef1f1a007c12d8599077e0a1414982910d0a005413385c30d5e0f5c4db867f19421d242288647093207aa1ebc015242a04f409b83d719ba23948ce84990bd50fbe45e8f8d050a413c148801f0cea137452b8b3f134629c47c6801f054e27c41f7814511b22d44216891f00da086c48b442d9f1a007c31a818687df22bc294806d072624da1e8c8ab0ae10e260958a708677094c45b43218032004403c42c381821ab2112c4ed257a18920d1c2951412059400a8627089211341ed805500a6162412f82930cd218141018481031a117a0d0d19f05e505ae3068fa6828705ac5d640819f4e0202059c0b31e79048e7da8aae822f074c0f181530c9d0376557931081630a4c034406583ee037202fcd7910d239da02bc057034215644f8405780ae050c02f40578a4e015c03280b10586351467c81228163015c29388d10ab205c444c81a301620a2414381171f3e44dc526414384ee0a1c06f855904ce01944f888f70df5048e19d812280bf149c02b855902e222640d1856f00ca4264827801b00be0b0c19081430b421a8c33641438ab2226429380572132006c161852500320974133800f02e2068c032810302860a5c45c85971579068e2b78065050a1b0c84c904f0b42006c02f83bf221d06860d082f103460a14102c351209d068e0d082f10bb20bdc03285590da6015c29281a3040a09dc133804500f616e2102c38900320f4486541a38ade0a1c6358224822f149c29282050642045c47c86af0699068602b90450ab222648aa81a105260a140d141a180ae411429380650246041c161930d0342089614a8287034710742d241a180ae156429281a30342099c144927119d5068e2ac86d302e2019484f8c1f098e426414483ef0176103424c821c82471564009802100364264675828701a6099a02bc46f0ab22ec42b78527044a1a94605842d04be412c1bc81230b4a3e4c032841d050e068c06783c900c6015c20641a3a572307c84f886f21b24c3418081a2885b16940d0828708390896352822487df08ac2d243c786a2112a1d7c363069a1b1a0ebc29503ad0e2e2fe933e81bb035c06e4389852e426498481bc8667354c6ef8ba921410c7e673836080f70efc101401f80f6007c3584185830a221a18dc979066e2a82184c3ef0b8219ac96b43058726177a173c477121908ae4fd870f05ce08ac97d42e7802a1f8c2f842e583ba07441a3812305ed087e095821e815302a434042d183ba420202dc22700b61b02165c7191f75044e2428f9f2122044c7dc42b1820201047d7424192a2255c4a540bb9356008c4728b3f081244dc033857d14be0ac4572814b066e24ec05d8a8904821dec3c58799061502ee54380d701750ac60118b3f11ca102489b829714be26ac686838516c2467c1a782f3136a0efc56183c5146a08dc1c0888b17a508ae331868c83fb008c00f41f982560e220f7c1f9095e02320e7c00f00320884438412b81c2007a028c051025613747c2412b8256014411e84df1e5d04ae96f8f7480a304ac0288f2e825704ac18d918f1ee904ae7ba854520ae3a8a028c1cf15463a8c0288f85046a3dd4095813b262a0b9c620412b9eea01447c2823500064c54163907f0002073a028c0511eea0f6c095800126c608da0e7c0511f0a07bc7518235039e37e401b8d0f0eea1f2c7fb8f7483df1514095c13b1eb625ac7ba40518812248c7ba8f771f06014475185450ff222ec8c740519eea2a7c3e687770e7a1f0c38f83c7000637e401b805107d215fc25084551ef63dfc2038ec908722f6c10b818f02560b1c83f813a839f15446bb41219402414c52b8b1f16a20e4497041078ba20afa07fc2c711a10386072812101c20a54315858c81c30a54070856b1fd603840e780150ab221cc33086670bc6275a070c28701c203240e78003128a4b4c148855904c20a5443f841d0b260b9427485130fbe2c6c51340e1852a0aa42ac81ef172e073c0018291002a09842fb88570b0e16ec38d80ff03fa03144f992d3128a041c1f580e1136103fe07f8a1923a6199456141ef850e07bc2f185bd0562073c154829104550ac606288368457000c1158975213202c45528237093908ae7d08a5f1c2e4b820f7c00305520a543e880c9128a34541438291039e156413084a3046e0ac484c83771f1a10b434541cf8ab2000c130829503de178400a81cf05f20bc408d85051f9209949698945080208aa158c507093615b491341ef802a0a542ac8291058e000c1308287081a21fc20e856d022209949698945026a144c34f800303de34441994275855222620d1c7130dce1b8c33682d30e1e0d3455a89dd09c61c3c38986e70dc619b41a682f30dca1c9c0138abd159e289c16992730e221acc38081a30caa491c0a18211005a173c3dc879b109e25e4566858504ea25d41348277063e1a4a13ac4a919fe2a841848539228d068e1c182f30e1e1c9c56787110d661c044bc8163159a4b8c2c287b9138e1e6c427821909522a8418491470aaa3e220d0c56f052e09dc2e3419385a20b2a0bac1750c4502861e080688057010c050400d8c32007c448846514ce007c4f8801f14e214ec4e4817718d2245430c8891002a29b438286990056064c1c58a3f050a))))) (q (q (q (ReplayFast.packedGroup 6 0xf645c78d1307961f1c2d682c70cea3f145e385d50e06103c42e8933150a1e2c07b826e811313ac01c8219005e0f645c78d130f8e14642d885ad0b563f141e58d5b0baa192c381836b04ee0edc42e840f05261e2c1388a7a809b0004449402f805e3cec96f918f0066013477e4033805e00cc0d0808f1e7501ce0178f3b003e3bf400f918f25be01361e78072805f00bc7ab8f3b0093007c68592de805f15446c38f3b109a4b7c3e187cd0f8e342c97f881f0f9e1fb43bb8fc51f7e4d8c0808ebd011216c428e85d71bc6187c3598049005e11c40bc8658805f3cec6c380891bc636947a38099005e103c026808f811e3d62026c0991a1602bc0198001213e226c0c28f50805f4bfc6858033200e15e464484f9000201ec0174049809a01242bc8f4282f305e40d4830d06b20a1407741a9806632240008415121505e60c7812d03e20c144db8237248e011411c811d1db23d2c16b8369090d040679d92df1b0e4bfc2a8884d0f9a1ddc7df8d0b015e00cc13b829701de3b6416b8f58815f361c30c81e51eae154479d884d0f8a1f1c3f28fc51f9e3af412f8de301f211e2047d161037100ce04780331b0e000c21d8efd135629447d1834f04022d0a019c08f0066038459f40339e7600cc033808f01ea3d5c81487cd0e7a32ec74192df1a164d8c8c780af1d7a409c6f1810105220d62080c0fd02060c341898c89090601140d4845a815f0dac2078b3e811f3cec07a808f1d0602bc5c68d86815f023c79d80f50202378c0578261062a34ec75e40af8202378c21d808f1e763d5c6778178811f03d41ea8f4707ae0fac0478d870202378c2268261015e3af2047c3d51e8e0f5c1f58f3b07ca3d5c1308ebd0b6e023c21043eb88aa115c9aa8f4287ab0f541ebc00307ae361a1eacf3b07d6378c1ea8f5704c23af41f780891b0d0fbe00f8efd0a8a0fba1eacf3b07aa361c2a2843b1dfa0fbe039918e87d704042228d8707aa3d5a1ebcf3b0066019c070840f1eae40a43e6873d07ad0f9679d854f109a1f3439e806707aa103c1ebc0c91bc6409c1b58ebc87ab019c1eb8f3b1b0e00cc81487c50fca03d47a1804d191e4bfc1ea80f51b0e3cec0268c8f006640a43e6873d0b9a03246f1844d204e3af413b8d0b1c2a0a449b191de87af4d5479d8d87006640a43e287e501ea0f5622a8474879f151467741a1927a137a0b2c1e514e20a4c4a792dd07720d344a783b925ba0a2414a81650342107c107804308fe275a1dcc1e50b3623721d6c1e519990e9e0f28fba873f2abc27143338666140a1cdd1d32242140a0d7c1af0352117a1bac1e504cd09061208cc107350b7616e837503d90df60988cef06f90e164ac84a886fb271451d8a5d09de291219dc6150a010c264e88a910c062a5a02dc90b124e24dc301892e804344dc02d40118042004419d429d8462355a136c3eb046d08262758ac313562814096853f09e62d720f5c617091d07468c78ddc830f0a544d18b1f15062d345a391eb079d05ae26189ba82ab26ac0968a0482870d6496983248277154410b4125861a082486c40ef861a0efc1e08124817f17d455740ab817e03bc0aa80aa81df02fc142812b01de1c5c7fd81d1094e05540c982f70b32195c00a92fd25de128c27a813b0b961b3422182668277469412f89a881df03bc09d8385207904ee0aa849e81df02fc2cc85930e2e3fec0e88155002a32841be8e61093d02fe148801f0276099c1ab81eb02aa166c1aa829d149a07ac2cd8015017e1abc2ab815506aa0d5c14e801f077e096c0b5860d144e0774334845f15861b7c4bc891d00da050c68940bf82aa0d541ab81eb0b360a7400f813b050a128c12d87170cea09b40778a2701a202ec29a849f244202fc0c340ef9fea033c060844301de1294910839e84db14d438b8895094904ee0aa8355053a097c0f580150b861abc0aa826d1b5e04ea136c01f124504ee3188675231e45fc0c5813b1e7e2f246fa41eb86ae0d540aa826d05220d5c0aa829303d622e4251849f1f52137400f86750daa061e491826718a2061c127c637042d061e3b68773103e206c0c38dab1b16012c6b1824f1b35061e8c181870a2d07ae14884dd06ae055433a825f11723e1c36a918f0c2505ee6aa8b510d7205ea0bac001248d05560aa835705e2046c0ba825f070a0d5c14982f103d6013c38b8ffb03a20b1497e837c83d71c5c7fd81d1002a110429a90f7070a0b120bac15506ae080438b8ffb03a20bc408d92ef070a10d487b801507721abc97e83e505260ad4605837d050a413c163801502ea1b448c7901483ab0bfc52b417580fe295c6aa8b5102ea1ae46888d7082eb463c6ca415582aa1c5c32b86e11ff6075411b829103d641fc1848175248e0474259849b25de279444d8fa6861304ac55e417582aa1c5c0f5801504ce2b0c7da8441157905560f5801f02aa29c45614155803e0a440f583d506aa0efc142815504ce170c3428717158626dc12e84531cae126455e80150b32129c7aa837482ab007c0538045000223dc923825f08b627c40aa857b023203542758a7313ba0e9c4bc8aab02862bac23b817483d707ac38b801507aa195c7fd823703a2074c1d6828521ee426422084e906110eb688d858b075a13a21eac11b07f2491c00f82c98136099a0f5cf8d054e22f400f892305220a141df904f07de) (ReplayFast.packedGroup 6 0x53c14c84e901ee14ac481821902021e2c3c08a830caa40cc1368207168d040693982950f6a12ac58f40f7a4e604c458f8219052a2d3438683bd0f6a2d4414a8b4d160a1e8c34d8fd7056e273a073c03311f1029600185e50012029202fc00301ea017a072cd5501c61ae417f40e39a720a746bd40cd868e05d203fc00300fd022600a81270c8a17ba024c7ff0bfd00e601c8d7d007e01246c482e31ae2362c0448d851f6e1adc3e492a71036356c10a8d670136128a044cd7d1b16022406689431acd033601c8d7d00920b8c6b88d8b22c20b240dc40899afa362c8b081b9008a06d48c782c705ae16046b340499afa007c6b8869711e2362a01ccd7d007201246c440399afa00fc01790290f9a1ddc2158d4b0c3a1734071854b25be0334685825f1a6200e4044845281c700bc6ad8d7d007e01246c4861d16ed01861df806081bb09dc0d8829706a20efc1e0828117fe0b72066c23d042502fe14983f703ca21ac314899307e611bc0fd81df09d6029c14a80bf163a09ac3de875d177102fe27d81de81230cf41a08a6a811f000c0664077884a02440734073803e3524038c12b14ad01861a884928067000c9698945026a0b1c143807100e6007c1338033039a0184291852509f208a47ff830d003209741bd86ef08da0c1c32440618006073400f80151c861034133829505220a340308b3f089a3ed4229922501462fe2030c003005e344c679844703a100ce039801f00e2000c14880770066018497f826700064b4c4a28135002a156c2a090f702450186047801f04ce0a1c00a85c30d5e135400a801f04ce023c2e186af0d0e1a14019835304860c9c001828705224b4c4a2813504ae132459f8295089a114c030841709d61094939829516962c7c18480bf16fa180c50840bfa5c617f43de87b50f661e2c1398271038e086c2678af08067023c00f826700060a1c14892d3128a04d414a801500661a1434385c30d5e29442268417234a028c52489c90992018453684250c06299a019c29514d2023c33a801f017e00cc30e8e85086e379205fc01f0522000c9698945026a005405f90f7086502fe00f85b31381023e00f826700060a1c14892d3128a04d414a82c706c2135c8d280bf011e29a453592f7003e000c07a80330c3a160c6c488691d0902fe001828704ce4694148829501ea167c2a192c9155e02be8c789f4811f000c4a292d306c2135c00f813525fe1134557407780e601dc2968523003e0a4400192d3128a04d414a8015011e14dc47e92ff015e2abc502831f033606542d98d51127227a430e82ef1c0234aa057c00325fe03948289224811f039452b407780e6007c1338003050e0a449698945026a15b403b91a5011e2cfc52f859326a6467c06e408f803e113203bc5690ada000c96980e30a5a148c1488015063e095c1ad837113320bda039c0710522000c9698945026a005403985230a5a01dc2b784010ba2023c07082612096000c090408f80e201dc03985230a5a005400192d30ade10042e8856d01c60be41338257133101de0398077011e0a540018d4914d2148c296801525a610041488945026a03948298a511f1641444e6408f80060734047841114ad023e00192d3128a01cc03b82670ae607341f381351a16104c148922504860a1c1488c131326061a03bc00305224b4c4a2813501c20aa4001808e80e701c40018295002a01dc03980e1002e4bec45a407380e61a3c0398003002a01dc0888071052225142e884c921ee1abc163800320a6138c0bd8a5680ef01cc0388003050e4b4c14a801504523ffc295801900ee099c12e8525096e1a3a047ca57244a342a03bc0e1002e2cfa039c07100060a1c14892d3128a04d407a801500e603841308889002e350c03b8a510262342a03bcd4306ee0aac114833502f901ce0388003050e251400a807321ee150403b88d3045101de148800325a60b1c2668b1b0a86000c07a80a50bca002402f407380060a1c13391a505224b4c4a28135058e4b244d7839e80e3000c143829125a6251409a82950a5e149c3bf807700e20abc114808f066a167c6a48a6914d601cc1338f8b234a113c5574073852a000c6a48a6900e602fc4e04073800603d40398d71120a39aa047c52f00060a1c03882af045201dc4a2877f0a4e14d414892d3026a0a54163801505e21a8414c922709ca023c07092fb06f9023e143829104ce4694227843f0b4e07a2038c077000625143bf85270a6a14bc143829125a604d407a82c7002a007c13391a504ba2adc227808300323ffc5f38c17087e2abc6f080711ea501de00189450efe14d4297828705224b4c03b801f04ce097400c8fff17ce14bc0018287128a1dfc03b801f04ce4b4c8d28527026a005460b8661003e149c96481ea80ef000c4a2877f0a5e0a1c14892d3026a0a54157822900ee099c07082a925f635244e086a680ef000c14382af128a1dfc14892d3026a0b1c13091a525922abc2d384e280eb006472b40238cce168c9208003039a045c27440038876008c347808f050e01d42a38003087601dc52b408f8522000c4c94039811e00e410c802f015e0a5415d8d5b04ee25641498d7f081e2c745f58b8f125a29fc34b85ab18e502be053826716820dac207408f879a00ba044c02f079a13ac01c80a7043200bc044826704860dac13b8d7f0abe)) (q (ReplayFast.packedGroup 6 0x1e9c31684090b2e189c1408291005600b430081650b2207942518333034613442218294805b0a2410785970c0200ac0f2802d028605f4190840902ca010c1498055046e061c0a7927301920cd416388a909320dbc0b9818d04b2091c14c829d03d247c411284f6805b0a244ba87a6805707940158289021618243178701022a0b2c0de8683003a1864158840b02ca01e41ed8959005a070c96c816f02d63e046298245016e0cfc06b8b7716f216ac139878b0f6a084c6178240838707944d28ccd0c1206f4179926303860ea2085c02b03ca0b2c1a2402b800e042c01584a28217165c01581e50d06182400e810b02fa0c84204816507b618b462c84a509220abc1998a2b20c5042e08587a683870cd41a6926703850ac6304801d0f4e0a24288402b800e18240158ab8855f0a44213844c813b113404e84d881bb0d4414282268007000c06e404d8006013202dc00300b50aa600183a2853b000c4a34015802a0ac214bc00305cd01ee001807a83f300540fc400d8006003214ac0030b8d0a4600a86ce851f0054308428b802a0f82143c01507f90a0600a863c84eb00541e9427180060baa137c0151a3109b6001846084d7000c294425b800610120dfc003037d042600a8108842b000c15a4213800609aa079c00301e5082600185148273000c09c42078006139a101c01513610806001880e83f7005422041ef802a136a0f5c0031279078600185b883bf00543fb41d5802a1e5a0e8c0030f81073600a83c2838f00544cc41b5800623da0d8c015051d06a600185648343000c9a3419b800624d20cac00313f1062600188e4830f00545cf4185800629320bec003141105ee00a8cc482f30054590416f80061fc20b1c0151941053e00a88e88287000c51a4135802a225a093c003213d048e00a8ba2802f005400b4121802a120208bc003183d04460018b9c8207000c8b44101800644e207ec015075503de001838081eb00543cf40e7802a1e42069c00301a5038600182968193000c10140c580062472061c003123102e6001893e815f000c49840a5800624ea03bc003124100ce0018948804724a4001c033018a00cc06480a500ee0a542d28287083a00cc00a8023052201dc1b180a5018602e4662848305ca1ff414a85a506c20c9c0018b3b07ea0f7c59289ab16c207bc5ac40a580660054011829100ee0d841b180f70006032406180b904be331405292ff0dda2aba052c2870006121407040778066032405c80a501ce008c1a981011f3e007c49182c701860a440018295002a040c3778077167e03f405780f5155e0fd40c484ca81fb00cc064829500ee26ac5028291164a008c07380a50202040c07e83531f3e49cc07b80a7064e000c2758111155e00e49888163188a0782088c6ef03120e6a07ac03301920a5459f80b9004604041e880fd003e248c16380af155e062422c82b3210a227a057c00301ea02ba03bc033019202e40738101052a040c1e886ef002a03f403b83f10ffa28642bd4103806603240738023014a04042b680fd002a040c1ad83531f3e0a4407b8003167e1664650848111be2abc877410380460d6c28184810b322cfa07ec023003e096c59f40e78046007c2d980f7004602941a9803301ce044412f828701920a440018aaf140a474c23385030ced02960528023006603f4061810308b60a441ac80b9002a1e7c24186670192007c19283731816377c251411180064bfc7cf80e68203000c206807681ef00cc0648a5e80670a4401180f70006005403b80a502224b4c00f803302010446011800301ee4b4c00f803306c60d6434282c9064904061b183590d0a0c9413385c314390296052807681ef000c20a807681cf000c070c40f00ef0a545a6807700460a441938b3f01920a1c0c38243018f007c133407781ce000c36b80e100460c9c1489273163e4b8c3da87a30f7a1d7450089a3003e0a1c06382c7025a2f1c1ac866700ee159c5a584c90a7e2c143a284eb1fe6306414c83e72122050a03bc00301ce008c14880c70dae28044d1832724e62c7c97187bd0eba25145a8806b169601dc59f40c781ce031a070ca0105222c7c1c680c780662af203bc4f100ed023e4599142806b08fc79640238522008c06280c9018e03dc14380348047008c04780e104cd02960e6850680bf0bb47884023818e023c011850701c2000c49180f506d6017c052816f01c6072c67f4023869a0ca40118506806b00d400183171322342c97084e32132003c4e940c7822e031c163808f0006103400181cd1636297a063c0f7011e040434780030b263e8406492d3050e0664088802309d214ac0a78d0d09f20a64063812302422882091c997165a2ce457d89f7165e29f47eb814d076a1ea2090c34912a9044635f81110b32008c7214111850e0aba080c117135d03de04780f70202044408bc0c900650446070829f135d04061a6870f0f060ca207bc08f01c21b6c1699273011e0a5407b8ac316be2c9497187bd0eba0b4c502838d01c2082436940f78066005404780e1053e030c05c82f3233e09d4145408f811e039e0648b3e811f0054073808f167d039e073828701ee1b1c14a85a50006190452b40f781ee2cfc2fa90da81ef03dc1438101209e1a3a080c0331206000c0ea40f781ce000c143894525a60a5433384e901ee1a4402b828c81ef) (ReplayFast.packedGroup 6 0x9c02e80da804300fc00081e50452089c010852d00e9009e01380a306a200fc00081e508a6113486d8ad909fa105c52b805b00da03e44a94027814626d401382fb058e00040f28619011a34d46d08047006e2e4415585331abd011e00081e50c32023469a8da11ad641bc01b85d317221db428f8d5f0f260a941b28532804f028c4da805d007e00040f28ecb228619c4013844d014a32bc304842907f607540e38046814b028c4da8351007e00040f282ab13e200e448481308147028c4ac805d052601fc1b187a68147017405182931a1a0eba051c07f157a028c02e8ac7007e02943058a57034617a4685871916a20e3c58f40a581460174563872c814701745638baf0b822af202ec1bd0c4e017437b80a50f4d017602e835b007e00040f28307089a028c05840a58e2a0a240b3405d8e2a00fc1d381e50002113402e81790a6602c202ec715007e0e9c2ca86e10516109c02e408d8002079430c8da11a6a36642d783fe807f2cfc0038293027200ac09a800103ca2c941d0818300ce059432e9273007e26ac0bd81cb145a02d43008b610e1602345aa80a501b2064407d8149028e02a205ac0a502f626ac01f818302ca49cc0f28001026a197409c802b14be2c941d08b5516b2053405a808d038a2d8201fc1390306019c01580eb00be297c2be8b2502ca49cc2cd8b61153e1f2440d87c30e3e00fc38589c705e642540f28001026a197430c89ab233e46640168d0d014a3f9c359812d1e32053c78b4183957204e20bdc5ed02730a4c03f8fa3034205a209ac13500562cfa09ac0011f5a0dd2084c8af007103ae37b89ae819703241b740bf83ca186402f8655171e458479740b186ea0006000807f06fe00040208067016205941498113137202f68c7805e816302c4000408f8a1a0f1a000c001000e060a012c43506a21062000c293011e060c1938001043200942be8a57163e04e438389c70a7a02ba012c0bf16a100061498001167e060c04786850b1e16541f18121017e029c0688b4b16a2009458f400183060d8c1b0800125420aac17b804504be05ec0844001811e060c1b18361017e00049a88311055a0bbc1f18c1d220a1b12000c36306c22dac17b9143000204c49888a56811f03ac1498183017a06a41868363011e02b600082f6811f061c0c180bd04be06a4186841506f202fc30c8131007200bc1448485011e02b47a040bd817e10540c181e503520a4c0c383ad06c620a45a88a5725fe12b464381312286330c0d681350366032c05e8bc3050e06c20d4c0db030500960128a00832b00e411f802e82cf1e0c82740998192108a039c09901a5017e0b481cb002e3c3c0b38dd11e22017c785845309461adc05d814300e60594163823680bf059c00b8dd11e1e065402f8a710352088a0cac17d1e2206543b9877110363f140f6805f858e017c1048654832b20e48378655058e08420b3c4dd032a059c05d419585e6005c78783b9017e00b47888ef70d7205aa0b3c167002e3c3c78889f11dee1ae40ca4167802e29c402084dd08123c0c7878455226e059c73683e90faa1f4c40d8fc51e22044c0f6c1971ded072e0b4807f025607b455181cb04cd07b6786812b1e1e18741818e6d048a202c21788211ba23f1412f851d1d55072e1b5840a82d335cc6bd81cb007104160828870825b01b41a1812d03da07c41098387002e05a45d88b0882d307dc0368ae7029605a43a8878b0f3207d2109c06d031e0b1c0f4c12d03d107d61858285151507a60f481b883e32c940fa814b15c907b61c982c7031e01b418281e9857200e20f3c23f1d2107663a1873f0f361e2c18541c383b2194c0e1822a83b3007c4f8821f167d00ce36e8032839b0db406141c583ca237202ec02b00b9070e095829e837b07948e040898a4a02220dac0010369068e0f2862e80a301446d5418783ca26920a7c55303cd044e16389d2821314ac376410383e20712073c323175d022629a828e80e71544837863b211501c635c87fa802f006c03882a904c2099409585e30be601fc0e6816f00e6005c245911901ce48aa039c12b00fe099400d808900e60aa40b7807104c207942bc935301ce040a044c2a9003604ac03f816f0be6178c132826100e207940a781130ada04240448102822704ac00b82952232039c14d4071825601fc08982a9003e178c2f985dd11fe450c4bf80708227079408980e082df05044af41138256079408191372122044a0a7c01f05e2006a073c1db210e039a089c2611581006e095801b003e3e3455e404f9bd236ec6e687ef1bd9006e0a7811300360b040b7812b009d05be29781d8809f044c00d801f0582149c0f2814f051a1a3c027814f0226006c160863f0a4e14bc15e81c1110212f468281db04ee144a0a7c11300360b0429781e5003e053c10a868e829f044c00d82c10a5e007c095807f1a861cb2027c32f0d8d006e095804f0036044c113810b03ca094408f404f84c2046c00f812b00fe044c0a7812b0226079400f85a5009e4bf4466414f9a920cac4b182f3045a1952089c12b0552079400f85f302260a342ce84a903b6074c0f1856311fe4bbc23681028227007c347814f055217cc2f1807f003e044c0388ecb12fd053e00f807f0e59047e5bd810280433e7c0104115823e07b2085c2bd057e006c8db40b791022072016c28912ea))) (q (q (ReplayFast.packedGroup 6 0x1bd40588f9108f6076c0e980c505fa0fb437a913f152217e44e881c90176414454b869900924a12062c6ef002e04fc17780f7007205c41bd86e8817f011c06184711519027687080470b0a19d4629840b090a07ac2708e4512d600ba04cc83f009d024e54b839313a1023609f8089825600740448137009e02042e08f8d04ce0b7c354882c811304f400e808f010233e485a80db02fe2eec0ff86e504a2095c082401d81120074206406380ba035c0ee912e803b023c00e80ab00ba4bf496292ef010e04ac08d80290022018c15e86670125018e96e801c8053143c378401d810e023c97792fd01560174044812b003a08dc01486f11f3e146c02281ab04723514263821c805301740e1812b002208e4022802905fe003452f401d810e023c08d92ef015601740958141045e007403181c7050602fc1f8882f011900760438141011e4bbc97e80ab00ba164c2cc812b04a60044133801d0aee1714091409382364b7410185a3057902360e1808d01120a14977808702561bc40088099038e0fc4049409980520bfc52f408d8112103200ec089081a017497785932012231c7d3828316f6007404c4089881202ec044809d016e023204ec12b14e20ae2044c2f90086166420480bb01124bbc09585450286015402988ef0156017406480cb017e03cc04e4089811244dc2ee805c8023004402e40b59b2a08ec788406b833629aa025c96713dd008e58f80b501f2008c00b80c501e2013c4cb8e5500da00f41ac804b16722c948c58b2f029a040c3a9875b00d61194598404b8386012a078c023018a03c4036899681e303c401e8199231603ea078c0f9031e03240348b25002e05bc161840d07e2017465980f10ab903ee0258017064e4bbc592801d0586071c40e808c81f32c7c4fb8389164901d60a9815704ea232a02bc05700e9036e128805c8097012c0118b37018a02d458f899718f22cbc997805c81af2e2402e40c5948e003452240bd8de20172047c2f11f1a013a046c2f50326013a045c08b011e013a043c30105f2013a02fc14b03b1013e02f804e807b00f40b4408582d200f403f405f818a0234042846b14e6035c2fe805f159e2af405e8ac9010e2b0c00b81f908ca1134568844915961c1434c84fd13ba07cc0bb827f1542033c16183550b6a1074364408580be2b3c0438717011a2af456180c5084e109456580851002200c3d987550f361e3c06d8ac903f207ec568832706aa1c1434c897915d62a8451383a50cbe0c2c46d85fb14e604a42fc80f1094a0efc0b640db818a023404288030f1e2af4997918b14e6289c1c58aa0810b023456184251596105c02f8acf157a070c568908d0109021e55e8ac30712005c5618abd011a1194565805f159e07e45688ab50e1a27743018177082e021a05ec6d903c6420a02fc05f018902161c489dc80bf023455e8675010a0fb48c5840d12f20d7c02f40878762005c224844d193213ac0538e1718b90216564897918f2289a03cc0ab00e5017e01e805f0636289a02fc03d065a00f44c28343146500f6033805f153e1f343bb80790caa40b418084e2801700f42a783dd0f8a1f943e6873d0e9e45dc087800b010e0214097816102be18843f0861d0a92102c2d583df08ba11ca03cc12b00f2019c05e4079808601e402c83210a8a0bcc16382b904120b4c7c682470936070444086c902d5003600680da80a31af435d805080b7241c02d40f58b8601f2079c2550c1d03b607080af205e2a0a075cee117ca3d9a000c001023d000e000800281c300045a640bb800202ea06dc00114d10366000867a81a7000412d40bf800206fa05ac001040100ce0008032816300042ed40a980020742052c0010519025e0008096814700042ab409380020622046c00103090206000850480fb0004151407b8002040203ac00120d501ce00085a480bb0004070405b80022bba027c0011599012e0008b34808f0004549403f809e37ba016c0d703ee1892015c00100f9009e00080ab01c10096020809f035a09b2010c30d0215004e01080cf002e2cfc00984f30da5004e01080cf008a004c17c841e8027000401080cf008a004c0e180270a4e127c24b802506c2462c0c44025802e05c401080450026070c3898bb1050a00942ba82f706bd009e00080210082070c0dd40218056009c27f84fb02262b0c00b81710056009c27f84fb01a6024c12f811707920444039802105f20bc424c802d01022cfa016c00109763ee40df8713086900ae01384ff09f6034c04a8093022e005c01581b5113212640b8807b03c200b41d984b9167e00041f68188805b00041a88313037d00ae01384ff09f6097c01582f7004e13fc27d825f0056009c27d86fa8057034c04a8093022e0f2400b81c300f6078425a830f022a0d840b887130a19009e00b86d28043005c4f882d3022e01e2003c2cf00950006149803f03ca0084000802b01da001c4dc841503d6019c03483211cae36bc2d480be800f0a4c0108007051200fc0f280210002113456c802701922ae401f80210002079486d802d0b361644013802b064205f484d862d1cae03cc470854d093e010c07e846301ea0c740c64027807e00040f292148043011c01382890042075a023c047004e017402d86c6808f0a4c023405b82b619c425f80270709011e02e899280330064110825c804f) (ReplayFast.packedGroup 6 0x18cc014903d06ca0944125815c8053002c6c682331d15000600580250022007c49182c705de093c3b9881b001a00b433a86870002164c8c7802904fa0d6c0b181248053002c01d87fb021a00f2000c011003a0bbc0168e5b04a2000200ec00b0022007c49182c705de093c3b88fc50ee6206c006830d231e00ec3fd819700790046016800d00160a1401282c7002200a4095801d12460cd40b48031042e1dcc3b8881b1f8a138c680918f032e02d2014c011005a002c1428023004a0b1c03980e703864bf408392c520a62d440b4826b0722138a008c02d001a0a1401282f9058e0aac008801d011a00a402b80328053008c005802880230aac006802d00160a14011802505f20b1c03981c325de199c0e78017002200a601a823b040e138a008c285023600a40088508806b00e42608168804b00d4012802d050a00dc00640418016065201bc04f00160d6418680e925fd00d60068035004a00b414283611ebe484414282ef1ff2127c910903d19c644bc031849703b6401c9954035804a0b1c186918f009500960168285004a013c011800b0d1e02440b4800d1a160ba401a402d806e00b400f804302360104024c09b02ea099a020c037005a0174077804f00920102025c04b0466079a025c00b17d9012600580e90019010e016805d01de00dc027800b0cde09240dc92df22c22362020c00b25fe003201fc00b0dfd00de016801f058e0bbc02e83b106a203bc006800b1246093c3b987ad231e1fec01d803d0d7200dc1cb403d8016364c1198e928077002c422403786ca396a016c037005a002c02e80870cae003401e803b12fd00f604480788077002c3208941228500de043802d00ba005c0058099006e02ac04090b519f2083c5d88237001a05ac84c80e4806f0264347800b046e00346a48941090a3b2c113402d80ba0b1c0128079001a463c20e802c8067463c0164025801a4d8c012402d801633fc80a8b56804b002c025401585da2832005c00d00160b1c8c7802d02860164021854500160b1c03f812b06420054033803b006639ec79e919b1e6208c48378025017602143b680f504da1c7c80e84d8806700ec01b802d028601640218545001601fc0958321002a019c01980491d2602ec118844d08a6248c04280a309320bbc13684d901d644dc0638365073100ee016814300b21514005807f025600540338df11b7602ec1188453010a1264177803e80670054016814300b20154021854500160b1c0be832120de1db43b987710e3e206c3d68fc5004a00cc02e83b100760914050826d22d61ae41cb839d06ca063c12e90bd24de06342968535066222a4339403b828601642a2807f02560c8405d80ab00fa395c0cb84551d0100ce012802d0286014c2a2807f00ce09e4142802300d2035c0428245003a02341a58383048100b6005807f002a0be4019800b005a0b1c03f812b002a00f473d8f3d233606e46ee8f371e7e41bc05d840900761db42268f311e6a1c7c1f4826708aa101a01ec01500fe04ac00582c7005a00f417c8069076226d44f5892305ee05f40c587730ee2206c3d68fc5008202041628365072e0e540598197049a0542020c92303161dcc3d68f730f3a1be4024403d8afa45ac8cd84e11c6e012433c86b9086220e2019c00304e100b69b1800b802a013c005802d0491002e0278015001619bc016c07f025605f4108803d03d5002e027820b041a01fc095817d064200540058545042208241ee87cd0e7a00b40348033007b485405d4033831e082c01788e7046a2f6c8bb8e511cfa172416a402d811233ba005c04f002a019c01281b905c20bb404280690016055401688b90a424a4a016c07f00d2013c0be84090156020445c88810775002e03f812b031e210400580bb081211a4581400b809e01fc095802f1bce0f146208c970015009603f8271002b00cc033807f007a1234020806901420f6c13683bf00aa014c02c802d013e06bc01286510302022c37a8015087a01444da86fd05ed01460279297117100b61ed805900a600cc033807f007a01a41df804101a200b4027845b016e22e2016c03300ce01fc01e8069008209b400f817d091a03443798285008e05cc551825f014e0b1c4da918f005a04a4177805b043601dc028898480b73a4c73d8e5f1d2a22c47294051852e011c032874100be1d6c4f18af1033e01440ce402d80ce00f44da806906ae011c020826d02e60f6c17b82990946110c5e9807b01520a5c036802d00b501b603b850b017101264308f7080670c9c5518033047a00bc16d918f048900ce19380bb008200cc19380d10226463a019c07f003a07f405d8231008205f41ed8aa300aa3a4c5948e950cfa39ec35c8013067200cc19d81ee801b297c0068a56802301d418c801104dd011e50d804703862a5c4b7805d008e030c036809d010a0d5c1aa83bf150e070c38b8049267229dc027805d151e024c201878720162a42049c04f0126274204ec33714ee017402380490b69024e04981e8808f011c54a4049808e009c54a4047839a2a0c05f80470e1202744b780c3069e31e4547918b07da00f44b7867500fa01748278a7706be0e9432d8495009202c40a081de816329dc06181f7093e02c417b848913a203140bb8a90818b0fb414c862501aa11b2058c3ed092a07fc47782d1036e02ec0ac82748093)) (q (ReplayFast.packedGroup 5 0x9f41ad81210192158200dc35300164394025401180120344002800d0002002c027801b0156009c0038109117208cc0a2827b01920332002c3270012033c06880c104be00040068011058e463c00d857d05ee248c00f821900ae0084142802301b20d8493982fb0442271c0028cb30062081c08e82a08043081402e401f8002002c00ec15d007a2fbc01d88b10ff5004600680090002002c0278011000e042445c823308fa05142b784f901990026000808f00120b1c8c7800b04ce000c624800d007a00ec09d87730ee21fec40d836680130004005804f0012007c3788007003a042200fc01f002a002c0138414803f002402780010016099c00880f5000e042445c823308fa05142b786f119d616fc7b782368023013c00a81eb0021006e00a800b0829002602792df0002002c34a801f0012008200ac001011e006c068825f014e00041938015058e00940e1835724e6008c070918f16a24b8c3de875d05ee04a4016839104d600aa016c00b00723cf41358639034900ae000800b1ad2364c6ae88b11b29009600d8015001a0c9c012828506a2011c0708b4f134602bc35a8ae2804b0b1c8c7800d00e60104068800100ba0d840258221000a004c09840158036034412f804f001a00940e18015015601040998119002100560e1804f064e034412f80a70002002c01180e1083647a401c87bd0eba22e400a817504d6483c2bd4025809e01cc012401b803600a6000808e8037002c133801b058e000c8c7802903862d44006803b00e200f2014c2c7231e000c039804b0019006e000800b009e006c03c8007054e042405e92df003b08cc0a2401b8036070c5a8804f04ce090c0058029050a1bc4128916d003900a61938001008e017445e800d15c603b402089a304361e34167889c8037006c014401d8082007401c4029809e01cc0058001001a0d7c02088b3059e00a48a18c24805300340398001047e01ac6148eec802300041ae8c89079a0042012c001000e0a9c02092de80430004258401f8002131200ec04f0002007401782cf25be3b7a00ec06f25be013c000803f059e397a008c0010016069a003c00105d2001a000c001009e0094016800d002201cc040801d04ee00ac043808d01fe0464138401d803a003200dc28506c500460008025005a02ac00e8011005a000400d86f1010e046c3549246803b0004012801b009e007400f811b0091007e005866f03720bb446c401d80160bfc17480e28023037c01085e702c60292000c0250022002c0008073003a401c206401d858e0044177800d231e0074005801f1246093c3b9881b0eda207c016826900761fec01e88670a3e) (q (ReplayFast.packedGroup 3 0x8c02e800904d215f402b82f712460364022804d024e49cc3758083138e463c01882071e7a085c75c82cd204500260038003001a0104002811704be013c00082f7008a049c3758013012a463c4478097050a0182001c007001a013c13380030016312449182170eea1f2c00487731036463c001800100162fbc01e82d90ff500260058039007639c446c4007801a0014000800b058e00240da8267002203d400381090466051413b8ceb0ade176405e84f9209e003c00c83bf0ca2116a008c0070081002600088b8800b0004047800901a2097c00a8001000a003400882c706a6034c1ab918f003616642c98459003e) (ReplayFast.packedGroup 2 0x2e00a4003804f001a0014001825f0012003c1ab81c306a60004056800b022e4d2c437826300810026001825f000e0034004800f8002002c8c7801c8013000c003804f000202b410c800304be001c027800d064e0014000811701ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30821 : (runProg 6 (evenMask 217) (s30821,get4 s30821 0) p30821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h40 h48 h76 h82 h84 h86 h88 h94 h98 h104 h106 h108 h112 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s30821 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z792 79),(R (R (R Z5153 u36 36) u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1813,Z6163,Z1813,Z1813⟩,⟨(R u63 Z2824 63),Z7065,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4078 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1167,(R Z5468 u36 36),Z1167,Z1167⟩,⟨(R Z2104 u42 42),(R Z6504 u94 94),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3093,(R Z7349 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4720 u48 48) u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1350,Z5662,Z1350,Z1350⟩,⟨Z2394,(R Z6672 u122 122),Z2394,Z2394⟩,⟨Z3264,(R (R Z7642 u94 94) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4981 u36 36) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1501,Z5872,Z1501,Z1501⟩,⟨Z2656,(R Z6831 u94 94),Z2656,Z2656⟩,⟨Z3515,(R (R Z7847 u108 108) u122 122),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,(R Z5224 u84 84),Z960,Z960⟩,⟨(R Z1894 u38 38),(R Z6256 u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2881 u24 24),Z7116,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1248,(R (R Z5517 u48 48) u112 112),Z1248,Z1248⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u122 122),(R Z6536 u98 98),(R (R u106 (R Z2187 u98 98) 106) u122 122),(R (R u106 (R Z2187 u98 98) 106) u122 122)⟩,⟨(R u127 Z3152 127),(R Z7396 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4834 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R Z5715 u36 36),Z1390,Z1390⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6704,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3320,(R Z7680 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z694,(R (R Z5016 u36 36) u76 76),Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5998,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2696 u84 84),(R Z6876 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z995 u24 24),(R Z5255 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1958,Z6336,Z1958,Z1958⟩,⟨(R u113 Z2955 113),(R Z7151 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z283 86),Z4502,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1285,(R Z5550 u36 36),Z1285,Z1285⟩,⟨Z2241,(R Z6563 u98 98),Z2241,Z2241⟩,⟨Z3199,(R (R Z7443 u94 94) u122 122),Z3199,Z3199⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4890 u48 48) u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1407,(R (R Z5758 u36 36) u38 38),Z1407,Z1407⟩,⟨(R u113 Z2540 113),(R Z6738 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,(R (R Z7700 u94 94) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R Z723 u94 94),(R Z5061 u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u88 Z1650 88),(R Z6062 u98 98),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2738 113),Z6929,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5283 u38 38) u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2016,(R Z6448 u122 122),Z2016,Z2016⟩,⟨(R u127 Z3045 127),Z7324,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4584 u36 36),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u18 Z1302 18),(R Z5611 u36 36),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2342,(R Z6600 u122 122),Z2342,Z2342⟩,⟨(R u63 Z3247 63),(R Z7595 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z578,(R (R Z4926 u76 76) u84 84),Z578,Z578⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5812 u38 38) u48 48) u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2598 49),Z6790,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R (R Z7743 u98 98) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z750 79),Z5116,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1782,Z6118,Z1782,Z1782⟩,⟨(R u86 Z2788 86),(R Z6988 u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5163 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1854,(R Z6167 u122 122),Z1854,Z1854⟩,⟨(R u127 Z2840 127),(R Z7072 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4122 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5478 u38 38),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2110 106),(R (R Z6516 u94 94) u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7354 u98 98),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z406,Z4757,Z406,Z406⟩,⟨Z1364,(R (R (R Z5676 u38 38) u48 48) u112 112),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6680 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7647 u98 98) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4990 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1507,Z5959,Z1507,Z1507⟩,⟨Z2669,(R Z6837 u94 94),Z2669,Z2669⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z965 u84 84),(R Z5234 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1901,Z6272,Z1901,Z1901⟩,⟨(R u88 Z2898 88),(R Z7120 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z249,Z4378,Z249,Z249⟩,⟨(R Z1260 u17 17),(R Z5522 u36 36),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2193,(R Z6546 u98 98),Z2193,Z2193⟩,⟨(R u127 Z3163 127),(R Z7423 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,(R (R Z4855 u48 48) u112 112),Z459,Z459⟩,⟨Z1395,(R Z5723 u38 38),Z1395,Z1395⟩,⟨(R u113 Z2528 113),(R Z6712 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,(R Z7684 u122 122),Z3326,Z3326⟩⟩,⟨⟨Z702,(R (R Z5021 u38 38) u76 76),Z702,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6016,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2700,(R Z6882 u122 122),Z2700,Z2700⟩,Z3595⟩⟩,⟨⟨⟨Z88,Z3848,Z88,Z88⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R (R Z5264 u48 48) u84 84) u112 112),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z6406 u94 94),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2972,(R Z7171 u122 122),Z2972,Z2972⟩⟩,⟨⟨(R u86 Z289 86),Z4524,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u18 Z1290 18),(R (R Z5573 u48 48) u112 112),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2300,(R (R Z6568 u98 98) u122 122),Z2300,Z2300⟩,⟨Z3217,(R Z7488 u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z517 15),Z4903,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1411,(R (R (R Z5775 u36 36) u48 48) u112 112),Z1411,Z1411⟩,⟨(R u49 Z2544 49),Z6767,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,(R (R Z7711 u94 94) u122 122),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5069 u48 48) u84 84) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6080,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6945 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3637⟩⟩,⟨⟨⟨Z147,Z3882,Z147,Z147⟩,⟨Z1129,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1129,Z1129⟩,⟨(R Z2025 u104 104),(R Z6456 u98 98),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3056 127),(R Z7331 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4634 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z1306 18),(R (R Z5628 u48 48) u112 112),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2347,Z6618,Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R Z7622 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z586,(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),Z586,Z586⟩,⟨Z1455,(R (R Z5824 u48 48) u112 112),Z1455,Z1455⟩,⟨(R u113 Z2621 113),(R Z6808 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R (R Z7759 u98 98) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),(R Z5129 u38 38),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),(R Z6128 u94 94),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2793,(R Z6992 u98 98),Z2793,Z2793⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R Z5187 u48 48) u112 112),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6242,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u127 Z2849 127),(R Z7096 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z218,(R (R Z4174 u48 48) u112 112),Z218,Z218⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5499 u48 48) u112 112),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2116 106),(R Z6524 u94 94),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3122 u108 108),(R Z7359 u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4772 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1371,(R (R Z5694 u48 48) u112 112),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6687 u108 108) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z7651 u98 98) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z676,(R Z5001 u76 76),Z676,Z676⟩,⟨Z1516,Z5982,Z1516,Z1516⟩,⟨Z2679,(R Z6845 u98 98),Z2679,Z2679⟩,Z3543⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3823,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z972 18),(R (R Z5238 u38 38) u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1911,(R Z6290 u122 122),Z1911,Z1911⟩,⟨Z2912,(R (R Z7127 u94 94) u122 122),Z2912,Z2912⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4450,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1267,(R Z5532 u36 36),Z1267,Z1267⟩,⟨Z2229,(R (R Z6551 u98 98) u108 108),Z2229,Z2229⟩,⟨Z3175,(R Z7429 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R Z483 u42 42),(R (R (R Z4864 u36 36) u48 48) u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1399,(R (R Z5743 u48 48) u112 112),Z1399,Z1399⟩,⟨(R u113 Z2532 113),(R Z6720 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,(R (R Z7688 u94 94) u98 98),Z3359,Z3359⟩⟩,⟨⟨Z710,(R (R (R Z5032 u48 48) u76 76) u112 112),Z710,Z710⟩,⟨Z1606,Z6023,Z1606,Z1606⟩,⟨(R u49 Z2707 49),Z6898,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1051 86),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z1975 u98 98),Z6414,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2989 u42 42),(R Z7296 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u86 Z293 86),Z4542,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1294,(R (R Z5583 u48 48) u112 112),Z1294,Z1294⟩,⟨Z2326,(R Z6584 u108 108),Z2326,Z2326⟩,⟨(R Z3227 u94 94),(R (R Z7578 u94 94) u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4910 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1421,(R (R (R Z5785 u36 36) u48 48) u112 112),Z1421,Z1421⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6775,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3432,(R Z7727 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5098 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6091,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2775 u22 22),(R Z6972 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3644⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3959 u48 48) u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1151 u24 24),(R Z5421 u36 36),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2040 40),(R Z6476 u108 108),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3063 127),(R Z7338 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4694 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R Z5649 u48 48) u112 112),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R u106 Z2379 106),(R Z6627 u122 122),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3255 127),(R Z7629 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z591,(R Z4966 u76 76),Z591,Z591⟩,⟨Z1491,Z5837,Z1491,Z1491⟩,⟨(R u113 Z2632 113),(R Z6818 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R Z7766 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z759 15),Z5137,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1798,Z6136,Z1798,Z1798⟩,⟨(R u86 Z2797 86),(R Z6998 u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3787,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,Z5192,Z917,Z917⟩,⟨Z1885,Z6248,Z1885,Z1885⟩,⟨Z2859,(R Z7106 u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),(R Z4210 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,Z5509,Z1235,Z1235⟩,⟨(R u106 Z2169 106),(R (R Z6531 u94 94) u122 122),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3127 63),(R Z7389 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4809 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,Z5706,Z1381,Z1381⟩,⟨(R u49 Z2514 49),Z6695,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3299 127),(R Z7659 u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z690,(R Z5010 u76 76),Z690,Z690⟩,⟨(R Z1524 u22 22),(R Z5991 u98 98),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2687,(R Z6858 u108 108),Z2687,Z2687⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,(R Z5247 u84 84),Z980,Z980⟩,⟨Z1919,(R Z6310 u98 98),Z1919,Z1919⟩,⟨(R u49 Z2932 49),(R Z7135 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4476 u36 36),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1274,Z5541,Z1274,Z1274⟩,⟨(R Z2236 u108 108),(R Z6558 u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3195,(R (R Z7434 u94 94) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u106 Z495 106),(R Z4870 u38 38),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1403,(R (R Z5749 u48 48) u112 112),Z1403,Z1403⟩,⟨(R u113 Z2536 113),Z6728,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,(R (R Z7693 u94 94) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z719,(R (R (R Z5052 u48 48) u76 76) u112 112),Z719,Z719⟩,⟨Z1629,Z6032,Z1629,Z1629⟩,⟨(R u113 Z2727 113),(R Z6921 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1058 86),(R (R Z5274 u36 36) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 Z1983 40),Z6438,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z3024 63),Z7304,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4568 u36 36),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1298,(R Z5599 u38 38),Z1298,Z1298⟩,⟨Z2330,Z6591,Z2330,Z2330⟩,⟨(R u63 Z3239 63),(R Z7585 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4920 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5803 u38 38) u48 48) u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2568 113),Z6781,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,(R (R Z7731 u94 94) u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z746 79),(R Z5105 u36 36),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6100 u122 122),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6980,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4012 u36 36),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),(R (R Z5450 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R Z6494 u94 94) u98 98),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨Z3085,(R Z7342 u122 122),Z3085,Z3085⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4714 u48 48) u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),Z5658,(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨Z2383,Z6664,Z2383,Z2383⟩,⟨(R u127 Z3259 127),(R (R Z7638 u94 94) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4975 u48 48) u76 76) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1495 u94 94),(R (R Z5864 u48 48) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2636 113),Z6827,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R (R Z7811 u108 108) u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z764 15),Z5145,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1808,Z6156,Z1808,Z1808⟩,⟨Z2806,(R Z7036 u122 122),Z2806,Z2806⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5156 u36 36),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1814,Z6164,Z1814,Z1814⟩,⟨(R u63 Z2826 63),(R Z7067 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z194,(R (R Z4084 u36 36) u76 76),Z194,Z194⟩,⟨Z1181,(R (R (R Z5469 u36 36) u48 48) u112 112),Z1181,Z1181⟩,⟨(R Z2105 u42 42),(R Z6512 u94 94),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3096,(R Z7350 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4742 u38 38) u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1356,(R (R Z5663 u36 36) u38 38),Z1356,Z1356⟩,⟨(R Z2398 u112 112),(R Z6676 u108 108),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3265 63),(R Z7643 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4982 u38 38) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1503,(R Z5915 u98 98),Z1503,Z1503⟩,⟨Z2658,(R (R Z6834 u94 94) u108 108),Z2658,Z2658⟩,⟨Z3517,(R (R Z7848 u108 108) u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3797,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,(R (R Z5225 u36 36) u84 84),Z961,Z961⟩,⟨(R Z1896 u38 38),Z6260,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2886,(R Z7117 u122 122),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4354 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1256 u17 17),Z5519,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R Z6538 u98 98),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122)⟩,⟨(R u127 Z3153 127),(R Z7397 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4838,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,(R Z5716 u36 36),Z1392,Z1392⟩,⟨(R u113 Z2525 113),(R Z6706 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3322,(R (R Z7681 u108 108) u122 122),Z3322,Z3322⟩⟩,⟨⟨Z695,(R (R (R (R Z5017 u36 36) u48 48) u76 76) u112 112),Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6007,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2697 u84 84),(R (R Z6877 u108 108) u122 122),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5257 u84 84),Z1023,Z1023⟩,⟨Z1959,Z6338,Z1959,Z1959⟩,⟨(R u113 Z2956 113),(R Z7163 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4510,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1286,(R (R (R Z5555 u38 38) u48 48) u112 112),Z1286,Z1286⟩,⟨Z2252,(R Z6564 u98 98),Z2252,Z2252⟩,⟨Z3200,(R (R Z7448 u98 98) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4894 u48 48) u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1408,(R (R Z5759 u36 36) u38 38),Z1408,Z1408⟩,⟨Z2541,Z6744,Z2541,Z2541⟩,⟨Z3394,(R Z7702 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z726 15),(R Z5062 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1655 u94 94),(R Z6063 u98 98),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2739 113),Z6934,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1112 86),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2019,(R Z6450 u94 94),Z2019,Z2019⟩,⟨(R u127 Z3049 127),(R Z7327 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4604 u38 38),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u18 Z1303 18),(R (R (R Z5613 u36 36) u48 48) u112 112),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2343,Z6608,Z2343,Z2343⟩,⟨(R u127 Z3248 127),(R (R Z7596 u98 98) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z580,(R (R (R Z4927 u36 36) u76 76) u84 84),Z580,Z580⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R (R Z5813 u38 38) u48 48) u112 112),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2608 49),(R Z6792 u122 122),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3462,(R Z7745 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5123 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1784,Z6120,Z1784,Z1784⟩,⟨(R u86 Z2789 86),(R Z6989 u94 94),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3746,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z878 18),(R Z5164 u38 38),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z6168 u122 122),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2841 127),Z7079,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4138,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1216 88),(R Z5480 u38 38),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2112 106),(R Z6519 u94 94),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3119 u122 122),(R Z7356 u98 98),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4758 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z5677 u38 38),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6683 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7648 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4991 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,Z5968,Z1510,Z1510⟩,⟨(R Z2670 u36 36),(R (R Z6838 u94 94) u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z5235 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,(R Z6276 u108 108),Z1905,Z1905⟩,⟨(R u88 Z2900 88),(R (R Z7123 u94 94) u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4384 u36 36),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1262,(R (R Z5528 u48 48) u112 112),Z1262,Z1262⟩,⟨Z2197,(R Z6547 u98 98),Z2197,Z2197⟩,⟨(R u127 Z3164 127),(R Z7424 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z465,Z4858,Z465,Z465⟩,⟨Z1396,(R Z5724 u38 38),Z1396,Z1396⟩,⟨(R u113 Z2529 113),Z6713,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,Z7685,Z3327,Z3327⟩⟩,⟨⟨Z704,(R (R (R (R Z5025 u38 38) u48 48) u76 76) u112 112),Z704,Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6018,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2701 49),(R Z6883 u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3849,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z5265 u84 84),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z6408 u94 94),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2978,(R Z7172 u122 122),Z2978,Z2978⟩⟩,⟨⟨(R u86 Z290 86),Z4534,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1291,(R (R Z5577 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2316,Z6572,Z2316,Z2316⟩,⟨(R Z3224 u122 122),(R Z7567 u94 94),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4904 u76 76) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1412,(R (R (R Z5779 u36 36) u48 48) u112 112),Z1412,Z1412⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6768 u94 94),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3417,(R Z7720 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z737 15),(R Z5071 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6083 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,(R Z6960 u94 94),Z2750,Z2750⟩,Z3639⟩⟩,⟨⟨⟨Z153,Z3883,Z153,Z153⟩,⟨Z1141,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1141,Z1141⟩,⟨(R Z2027 u104 104),Z6460,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3057 127),(R Z7332 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4636 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1307,(R (R Z5639 u48 48) u112 112),Z1307,Z1307⟩,⟨Z2348,Z6620,Z2348,Z2348⟩,⟨(R u127 Z3252 127),(R Z7623 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z588,(R (R Z4935 u76 76) u84 84),Z588,Z588⟩,⟨Z1470,(R (R Z5828 u48 48) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2622 113),(R Z6813 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,(R (R Z7760 u98 98) u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5134 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),(R Z6130 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2794 86),(R Z6993 u98 98),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z5188 u48 48) u112 112),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6243,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u127 Z2850 127),(R Z7097 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4176 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5503 u48 48) u112 112),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2119 106),(R Z6527 u94 94),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7360 u98 98),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4774 u36 36) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,Z5699,Z1375,Z1375⟩,⟨(R u49 Z2509 49),(R (R Z6688 u108 108) u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),(R Z7655 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z685,(R (R Z5002 u36 36) u76 76),Z685,Z685⟩,⟨Z1519,(R Z5986 u94 94),Z1519,Z1519⟩,⟨Z2681,(R Z6846 u98 98),Z2681,Z2681⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z973 18),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1912,(R Z6291 u122 122),Z1912,Z1912⟩,⟨(R u49 Z2920 49),(R Z7128 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4454 u48 48) u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1268,(R Z5533 u38 38),Z1268,Z1268⟩,⟨Z2230,(R (R Z6552 u98 98) u108 108),Z2230,Z2230⟩,⟨Z3177,Z7431,Z3177,Z3177⟩⟩,⟨⟨(R Z484 u42 42),(R Z4865 u36 36),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1400,Z5746,Z1400,Z1400⟩,⟨(R u113 Z2533 113),(R Z6721 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3365,(R (R Z7689 u94 94) u98 98),Z3365,Z3365⟩⟩,⟨⟨Z712,(R (R (R Z5043 u48 48) u76 76) u112 112),Z712,Z712⟩,⟨Z1619,(R Z6026 u122 122),Z1619,Z1619⟩,⟨(R u49 Z2713 49),(R Z6900 u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3862,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1052 86),(R (R Z5269 u36 36) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z1976 u98 98) u104 104),Z6416,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R Z2990 u42 42),(R Z7297 u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z295,Z4544,Z295,Z295⟩,⟨Z1295,Z5587,Z1295,Z1295⟩,⟨Z2327,Z6587,Z2327,Z2327⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z7580 u94 94),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4911 u36 36) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1424,(R Z5790 u38 38),Z1424,Z1424⟩,⟨(R u49 Z2549 49),Z6776,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3433,(R Z7728 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z743 79),Z5102,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6092,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6973,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3645⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3994,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1153 u24 24),(R (R Z5427 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),Z6482,(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨Z3068,Z7339,Z3068,Z3068⟩⟩,⟨⟨Z349,(R (R Z4696 u48 48) u112 112),Z349,Z349⟩,⟨(R (R Z1337 u94 94) u122 122),Z5652,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u106 Z2380 106),(R Z6628 u122 122),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3256 127),(R Z7631 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,(R Z4968 u76 76),Z618,Z618⟩,⟨Z1492,(R (R Z5853 u48 48) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2633 113),(R Z6819 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,(R (R Z7767 u98 98) u122 122),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z760 15),(R Z5138 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1799,Z6140,Z1799,Z1799⟩,⟨(R u86 Z2798 86),(R Z6999 u98 98),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3791,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R (R (R Z5218 u48 48) u84 84) u112 112),Z922,Z922⟩,⟨Z1886,(R Z6250 u94 94),Z1886,Z1886⟩,⟨(R u40 Z2862 40),(R Z7107 u94 94),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4216 u36 36) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,Z5510,Z1236,Z1236⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R (R Z6532 u94 94) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122)⟩,⟨(R u63 Z3128 63),Z7392,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4816 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,Z5707,Z1382,Z1382⟩,⟨(R u49 Z2515 49),Z6696,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3316 u112 112),(R Z7662 u108 108),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z691,(R Z5011 u76 76),Z691,Z691⟩,⟨(R Z1525 u22 22),(R Z5992 u98 98),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2690,(R Z6862 u122 122),Z2690,Z2690⟩,Z3575⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3831,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z984 18),(R (R Z5248 u36 36) u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1920,(R Z6311 u98 98),Z1920,Z1920⟩,⟨Z2935,(R (R Z7136 u98 98) u122 122),Z2935,Z2935⟩⟩,⟨⟨Z277,(R Z4478 u38 38),Z277,Z277⟩,⟨Z1280,(R (R Z5542 u36 36) u38 38),Z1280,Z1280⟩,⟨(R Z2237 u108 108),(R Z6559 u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3196,(R Z7436 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z502,(R (R (R Z4872 u38 38) u48 48) u112 112),Z502,Z502⟩,⟨Z1404,Z5751,Z1404,Z1404⟩,⟨(R u113 Z2537 113),Z6735,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,(R (R Z7694 u94 94) u98 98),Z3378,Z3378⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5053 u48 48) u76 76) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1630 u24 24),Z6040,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2731 113),(R Z6922 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1059 86),(R (R Z5275 u36 36) u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u40 Z1984 40),Z6440,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z3025 63),Z7305,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4572 u36 36),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u18 Z1299 18),(R (R Z5604 u48 48) u112 112),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2338,Z6595,Z2338,Z2338⟩,⟨(R u63 Z3241 63),(R (R Z7587 u94 94) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4923 u76 76) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1442 u84 84),(R Z5804 u38 38),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u122 122),(R Z6782 u94 94),(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122)⟩,⟨Z3452,(R (R Z7732 u94 94) u122 122),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z747 79),(R Z5106 u38 38),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6106,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2781,(R Z6981 u122 122),Z2781,Z2781⟩,Z3661⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4034 u48 48) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1161 88),(R Z5454 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2083,(R (R Z6495 u94 94) u98 98),Z2083,Z2083⟩,⟨Z3086,(R (R Z7343 u94 94) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4715 u48 48) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1341,(R (R Z5659 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u106 Z2391 106),Z6667,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3260 127),(R Z7639 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4977 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1496 u94 94),(R (R Z5869 u48 48) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2645,(R Z6828 u122 122),Z2645,Z2645⟩,⟨Z3508,(R Z7817 u122 122),Z3508,Z3508⟩⟩,⟨⟨(R u15 Z766 15),Z5146,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,Z6159,Z1809,Z1809⟩,⟨(R u63 Z2814 63),Z7056,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5161 u38 38) u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1815,(R Z6165 u122 122),Z1815,Z1815⟩,⟨(R u127 Z2834 127),Z7070,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5470 u36 36),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2107 u42 42),(R (R Z6514 u94 94) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3106,(R Z7351 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1361,(R (R (R Z5668 u36 36) u48 48) u112 112),Z1361,Z1361⟩,⟨Z2401,(R Z6678 u108 108),Z2401,Z2401⟩,⟨(R u63 Z3266 63),(R Z7644 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,Z5938,Z1504,Z1504⟩,⟨Z2665,(R Z6835 u94 94),Z2665,Z2665⟩,⟨Z3521,(R Z7852 u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z962,(R (R Z5226 u38 38) u84 84),Z962,Z962⟩,⟨Z1899,Z6264,Z1899,Z1899⟩,⟨(R u88 Z2889 88),(R (R Z7118 u94 94) u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z244,(R (R Z4356 u48 48) u112 112),Z244,Z244⟩,⟨(R Z1257 u17 17),Z5520,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2189,(R Z6539 u98 98),Z2189,Z2189⟩,⟨(R u127 Z3154 127),(R Z7412 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4848,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,(R (R (R Z5721 u38 38) u48 48) u112 112),Z1393,Z1393⟩,⟨(R u113 Z2526 113),(R Z6707 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z7682,Z3324,Z3324⟩⟩,⟨⟨Z696,(R (R Z5019 u36 36) u76 76),Z696,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6012 u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2698 u84 84),Z6878,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3845,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1037,(R (R Z5258 u36 36) u84 84),Z1037,Z1037⟩,⟨Z1960,Z6343,Z1960,Z1960⟩,⟨(R u113 Z2958 113),(R Z7164 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4518 u38 38),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1287,(R Z5558 u38 38),Z1287,Z1287⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R Z6566 u98 98) u122 122),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨Z3201,(R Z7450 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z512,(R (R Z4899 u48 48) u112 112),Z512,Z512⟩,⟨Z1409,(R (R Z5760 u36 36) u38 38),Z1409,Z1409⟩,⟨(R u49 Z2542 49),Z6745,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R (R Z7704 u94 94) u122 122),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5063 u36 36) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,(R Z6064 u98 98),Z1659,Z1659⟩,⟨(R u113 Z2743 113),(R Z6935 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3633⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z5299 u48 48) u84 84) u112 112),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2022,(R Z6452 u94 94),Z2022,Z2022⟩,⟨(R u127 Z3050 127),Z7328,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4606 u38 38) u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1304,(R (R (R Z5621 u38 38) u48 48) u112 112),Z1304,Z1304⟩,⟨Z2344,(R Z6612 u108 108),Z2344,Z2344⟩,⟨(R u127 Z3249 127),(R Z7604 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z581,(R (R (R Z4928 u38 38) u76 76) u84 84),Z581,Z581⟩,⟨Z1447,(R Z5814 u38 38),Z1447,Z1447⟩,⟨(R u49 Z2610 49),Z6806,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,(R (R Z7754 u98 98) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z752 79),Z5127,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),(R Z6126 u94 94),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2790,(R Z6990 u94 94),Z2790,Z2790⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3747,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z879 18),(R (R Z5168 u48 48) u112 112),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6234,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2846 127),(R Z7081 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4142,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1217 88),(R (R Z5484 u48 48) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2113 106),(R Z6520 u94 94),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7357 u98 98) u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4764 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R Z5678 u38 38),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6684 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7649 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,(R (R (R Z4998 u48 48) u76 76) u112 112),Z669,Z669⟩,⟨Z1512,Z5970,Z1512,Z1512⟩,⟨(R Z2671 u36 36),(R Z6842 u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3539⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨(R Z967 u84 84),(R Z5236 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1906,Z6280,Z1906,Z1906⟩,⟨(R u88 Z2903 88),(R Z7125 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4406 u48 48) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1264,Z5529,Z1264,Z1264⟩,⟨Z2204,(R Z6548 u98 98),Z2204,Z2204⟩,⟨(R u127 Z3165 127),Z7425,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z471,(R (R Z4859 u36 36) u38 38),Z471,Z471⟩,⟨Z1397,(R (R Z5728 u48 48) u112 112),Z1397,Z1397⟩,⟨(R u113 Z2530 113),Z6715,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z7686 u122 122),Z3352,Z3352⟩⟩,⟨⟨Z706,(R (R Z5026 u38 38) u76 76),Z706,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6019,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2705 49),(R Z6890 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5266 u84 84),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z6410 u98 98),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R Z2986 u42 42),Z7294,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z291,(R (R Z4538 u48 48) u112 112),Z291,Z291⟩,⟨Z1292,(R (R Z5581 u48 48) u112 112),Z1292,Z1292⟩,⟨Z2318,Z6579,Z2318,Z2318⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z7568 u98 98),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4908 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1413,(R (R (R Z5783 u36 36) u48 48) u112 112),Z1413,Z1413⟩,⟨(R u49 Z2546 49),(R Z6769 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R (R Z7724 u94 94) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z739 15),(R Z5072 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6084 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,(R Z6961 u98 98),Z2753,Z2753⟩,Z3641⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,⟨Z1142,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1142,Z1142⟩,⟨(R Z2028 u104 104),Z6462,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3061 127),(R Z7333 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4678 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 Z1308 18),(R (R Z5643 u48 48) u112 112),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2358,Z6623,Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R Z7624 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z589,(R (R Z4936 u76 76) u84 84),Z589,Z589⟩,⟨Z1471,(R (R Z5833 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2623 113),Z6816,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3488,(R (R Z7761 u98 98) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z757 79),Z5135,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1796,(R Z6131 u98 98),Z1796,Z1796⟩,⟨(R u86 Z2795 86),(R Z6995 u98 98),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R Z5189 u48 48) u112 112),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6244,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2852 127),Z7104,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4178,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5504 u48 48) u112 112),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2125,(R Z6528 u94 94),Z2125,Z2125⟩,⟨Z3124,(R (R Z7361 u98 98) u122 122),Z3124,Z3124⟩⟩,⟨⟨Z429,(R (R (R Z4780 u48 48) u84 84) u112 112),Z429,Z429⟩,⟨Z1376,(R (R Z5702 u48 48) u112 112),Z1376,Z1376⟩,⟨(R u49 Z2510 49),Z6691,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3295 127),Z7657,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z688,(R (R Z5003 u38 38) u76 76),Z688,Z688⟩,⟨(R Z1521 u22 22),(R Z5988 u94 94),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2684,(R (R Z6847 u98 98) u122 122),Z2684,Z2684⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z974 18),(R Z5245 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1917,(R Z6292 u122 122),Z1917,Z1917⟩,⟨(R u49 Z2921 49),(R Z7129 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4456 u48 48) u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1271,(R (R Z5538 u48 48) u112 112),Z1271,Z1271⟩,⟨Z2231,(R Z6555 u98 98),Z2231,Z2231⟩,⟨Z3190,Z7432,Z3190,Z3190⟩⟩,⟨⟨Z491,(R Z4866 u36 36),Z491,Z491⟩,⟨Z1401,(R (R Z5747 u48 48) u112 112),Z1401,Z1401⟩,⟨(R u113 Z2534 113),(R Z6726 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3372,(R (R Z7691 u94 94) u98 98),Z3372,Z3372⟩⟩,⟨⟨Z715,(R (R (R Z5047 u48 48) u76 76) u112 112),Z715,Z715⟩,⟨(R Z1627 u24 24),(R Z6027 u122 122),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2718 49),Z6917,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1053 86),(R (R Z5272 u36 36) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1977,(R Z6432 u108 108),Z1977,Z1977⟩,⟨(R Z2991 u42 42),Z7299,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z300,Z4550,Z300,Z300⟩,⟨(R u18 Z1296 18),(R (R Z5594 u48 48) u112 112),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2328,Z6588,Z2328,Z2328⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z7583 u94 94) u108 108),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1427,(R (R (R Z5792 u38 38) u48 48) u112 112),Z1427,Z1427⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6777,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3434,(R (R Z7729 u94 94) u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z744 79),Z5103,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6095,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6977 u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3647⟩⟩,⟨⟨⟨Z174,Z4006,Z174,Z174⟩,⟨(R Z1154 u24 24),(R Z5433 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R Z6490 u122 122),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨Z3071,Z7340,Z3071,Z3071⟩⟩,⟨⟨Z353,(R (R Z4710 u48 48) u112 112),Z353,Z353⟩,⟨(R (R Z1338 u82 82) u122 122),(R Z5653 u36 36),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨(R u106 Z2381 106),Z6660,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3257 127),(R Z7632 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4969 u36 36) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1493,(R (R Z5857 u48 48) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2634 113),(R Z6824 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R (R Z7768 u98 98) u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z761 15),(R Z5139 u38 38),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1800,Z6148,Z1800,Z1800⟩,⟨(R u86 Z2799 86),(R (R Z7000 u98 98) u122 122),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3792,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R Z5222 u84 84),Z934,Z934⟩,⟨(R Z1892 u38 38),(R Z6252 u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u40 Z2871 40),(R Z7108 u98 98),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4218 u38 38) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1241,(R Z5511 u36 36),Z1241,Z1241⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R Z6534 u98 98),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u63 Z3140 63),Z7393,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4822 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,(R (R Z5708 u36 36) u38 38),Z1388,Z1388⟩,⟨(R u49 Z2516 49),(R Z6700 u122 122),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3317,(R Z7673 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z692,(R (R (R Z5012 u36 36) u38 38) u76 76),Z692,Z692⟩,⟨(R Z1526 u22 22),Z5994,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2694,(R Z6869 u108 108),Z2694,Z2694⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z985 18),(R (R Z5249 u38 38) u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1922,(R Z6312 u98 98),Z1922,Z1922⟩,⟨(R u113 Z2952 113),(R Z7144 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4494,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1282,(R (R (R Z5547 u36 36) u48 48) u112 112),Z1282,Z1282⟩,⟨(R Z2238 u108 108),(R Z6560 u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3197,(R Z7441 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u106 Z503 106),(R Z4874 u38 38),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1405,Z5752,Z1405,Z1405⟩,⟨(R u113 Z2538 113),Z6736,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,(R (R Z7695 u94 94) u98 98),Z3380,Z3380⟩⟩,⟨⟨(R Z721 u94 94),(R Z5056 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1631 u24 24),Z6054,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2732 113),Z6924,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1075,(R (R Z5276 u36 36) u84 84),Z1075,Z1075⟩,⟨Z2003,Z6442,Z2003,Z2003⟩,⟨(R u63 Z3036 63),(R Z7321 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4574 u36 36) u48 48) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1300,Z5606,Z1300,Z1300⟩,⟨Z2339,Z6596,Z2339,Z2339⟩,⟨(R u63 Z3242 63),(R (R Z7592 u98 98) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4924 u76 76) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1443 u76 76),(R (R (R Z5807 u38 38) u48 48) u112 112),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2594,(R Z6783 u98 98),Z2594,Z2594⟩,⟨Z3456,(R (R Z7736 u98 98) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5111 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6108,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u86 Z2783 86),(R (R Z6982 u94 94) u98 98),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4066 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R (R Z5460 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2096,(R (R Z6496 u94 94) u98 98),Z2096,Z2096⟩,⟨Z3087,(R Z7345 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4716 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1343,Z5660,Z1343,Z1343⟩,⟨(R u106 Z2392 106),Z6668,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3261 127),(R Z7640 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4979 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1497 u94 94),(R (R Z5870 u48 48) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2647,(R (R Z6829 u94 94) u98 98),Z2647,Z2647⟩,⟨Z3510,(R (R Z7836 u108 108) u122 122),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z786 79),Z5147,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1811,Z6160,Z1811,Z1811⟩,⟨(R u63 Z2815 63),(R Z7057 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5162 u38 38),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R Z6166 u122 122),Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z7071 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z4108 u48 48) u76 76) u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5477 u38 38) u48 48) u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2108 u42 42),(R (R Z6515 u94 94) u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3115,(R (R Z7352 u94 94) u122 122),Z3115,Z3115⟩⟩,⟨⟨(R Z401 u104 104),Z4756,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1362,(R Z5671 u36 36),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6679 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7646 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4989 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1506,Z5942,Z1506,Z1506⟩,⟨(R Z2668 u36 36),(R Z6836 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5231 u48 48) u84 84) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1900,Z6270,Z1900,Z1900⟩,⟨(R u88 Z2892 88),(R Z7119 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z247,Z4370,Z247,Z247⟩,⟨(R Z1259 u17 17),Z5521,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2191,(R Z6540 u98 98),Z2191,Z2191⟩,⟨(R u127 Z3162 127),(R Z7422 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4849 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R Z5722 u38 38),Z1394,Z1394⟩,⟨(R u113 Z2527 113),(R Z6708 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,Z7683,Z3325,Z3325⟩⟩,⟨⟨Z697,(R (R Z5020 u36 36) u76 76),Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6015,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2699 u84 84),Z6881,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3847,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1038,(R (R Z5259 u38 38) u84 84),Z1038,Z1038⟩,⟨Z1970,(R Z6348 u122 122),Z1970,Z1970⟩,⟨(R Z2961 u122 122),(R (R Z7166 u108 108) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z288,Z4522,Z288,Z288⟩,⟨Z1288,(R (R Z5562 u48 48) u112 112),Z1288,Z1288⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R Z6567 u98 98) u122 122),(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨Z3211,(R Z7467 u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4900 u48 48) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1410,(R (R (R Z5764 u36 36) u48 48) u112 112),Z1410,Z1410⟩,⟨(R u49 Z2543 49),(R Z6747 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3408,(R Z7709 u94 94),Z3408,Z3408⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5064 u38 38) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6068,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6936 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3635⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R (R Z5303 u48 48) u84 84) u112 112),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2024 u104 104),(R Z6454 u98 98),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3051 127),Z7330,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4608 u38 38) u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u18 Z1305 18),(R Z5624 u38 38),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2345,Z6616,Z2345,Z2345⟩,⟨(R u127 Z3250 127),(R Z7611 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z585,(R (R Z4932 u76 76) u84 84),Z585,Z585⟩,⟨Z1452,(R Z5815 u38 38),Z1452,Z1452⟩,⟨Z2619,(R Z6807 u94 94),Z2619,Z2619⟩,⟨Z3464,(R Z7757 u98 98),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z753 79),(R Z5128 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),(R Z6127 u94 94),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u86 Z2792 86),(R (R Z6991 u94 94) u122 122),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R Z5179 u48 48) u112 112),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6236,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u127 Z2847 127),Z7095,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4146,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),(R (R Z5495 u48 48) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2115 106),(R Z6522 u94 94),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7358 u98 98),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z423 1),Z4767,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1370,(R Z5679 u38 38),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6686 u108 108) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7650 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z671,(R Z5000 u76 76),Z671,Z671⟩,⟨Z1513,Z5978,Z1513,Z1513⟩,⟨Z2678,(R (R Z6843 u98 98) u108 108),Z2678,Z2678⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R (R Z5237 u36 36) u84 84),Z969,Z969⟩,⟨Z1907,Z6284,Z1907,Z1907⟩,⟨(R Z2906 u104 104),(R Z7126 u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4426,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1265,Z5531,Z1265,Z1265⟩,⟨Z2214,(R (R Z6550 u98 98) u108 108),Z2214,Z2214⟩,⟨(R u127 Z3166 127),Z7426,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4863 u36 36),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1398,(R (R Z5739 u48 48) u112 112),Z1398,Z1398⟩,⟨(R u113 Z2531 113),Z6719,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R Z7687 u122 122),Z3357,Z3357⟩⟩,⟨⟨Z708,(R (R Z5027 u38 38) u76 76),Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6022,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6891 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5267 u84 84),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z1974 u104 104),(R Z6412 u98 98),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2988 u42 42),Z7295,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4540 u48 48) u112 112),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u18 Z1293 18),(R (R Z5582 u48 48) u112 112),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2319,Z6580,Z2319,Z2319⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7577 u122 122),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4909 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1414,(R (R (R Z5784 u36 36) u48 48) u112 112),Z1414,Z1414⟩,⟨(R u49 Z2547 49),(R Z6774 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R (R (R Z7726 u94 94) u108 108) u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),(R Z5092 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6088,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2755,(R Z6970 u122 122),Z2755,Z2755⟩,Z3642⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3886,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1150 u24 24),Z5419,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2029,(R Z6474 u108 108),Z2029,Z2029⟩,⟨(R u127 Z3062 127),Z7334,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4680 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1317,(R (R Z5647 u48 48) u112 112),Z1317,Z1317⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),Z6624,(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨(R u127 Z3254 127),(R (R Z7626 u108 108) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z590,(R (R (R Z4962 u48 48) u76 76) u112 112),Z590,Z590⟩,⟨Z1490,(R (R Z5834 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2624 113),(R Z6817 u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,(R (R (R Z7762 u98 98) u108 108) u122 122),Z3489,Z3489⟩⟩,⟨⟨Z758,Z5136,Z758,Z758⟩,⟨Z1797,(R Z6132 u98 98),Z1797,Z1797⟩,⟨Z2796,(R (R Z6996 u98 98) u108 108),Z2796,Z2796⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z5191,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1871,Z6246,Z1871,Z1871⟩,⟨Z2855,Z7105,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z226 65),Z4186,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5505 u48 48) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2135,(R (R Z6529 u94 94) u122 122),Z2135,Z2135⟩,⟨(R u63 Z3125 63),Z7375,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4803 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1377,(R (R Z5704 u48 48) u112 112),Z1377,Z1377⟩,⟨(R u49 Z2511 49),Z6692,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3297 127),Z7658,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z689,(R (R (R Z5008 u48 48) u76 76) u112 112),Z689,Z689⟩,⟨(R Z1522 u22 22),(R Z5990 u98 98),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2685,(R Z6851 u108 108),Z2685,Z2685⟩,Z3559⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3829,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z979,(R Z5246 u84 84),Z979,Z979⟩,⟨Z1918,Z6302,Z1918,Z1918⟩,⟨(R u49 Z2930 49),(R Z7134 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z275,Z4470,Z275,Z275⟩,⟨Z1273,Z5540,Z1273,Z1273⟩,⟨Z2235,(R Z6556 u98 98),Z2235,Z2235⟩,⟨Z3194,(R Z7433 u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u106 Z492 106),(R Z4867 u36 36),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1402,(R (R Z5748 u48 48) u112 112),Z1402,Z1402⟩,⟨(R u113 Z2535 113),Z6727,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3373,(R (R (R Z7692 u94 94) u98 98) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1628 u24 24),(R Z6028 u122 122),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2719 49),Z6920,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),(R (R (R (R Z5273 u36 36) u48 48) u84 84) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z1978 40),Z6436,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3018,Z7303,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),(R Z4560 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1297 18),(R Z5598 u36 36),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2329,Z6590,Z2329,Z2329⟩,⟨(R u63 Z3235 63),(R Z7584 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4919 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1433,(R Z5794 u38 38),Z1433,Z1433⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6778 u122 122),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3437,(R Z7730 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z745 79),Z5104,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6099 u122 122),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6979,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3649⟩⟩,⟨⟨⟨Z180,Z4008,Z180,Z180⟩,⟨(R u88 Z1156 88),(R (R Z5439 u48 48) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z6492 u122 122),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3083,Z7341,Z3083,Z3083⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4712 u48 48) u112 112),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5654 u38 38),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2382,Z6663,Z2382,Z2382⟩,⟨(R u127 Z3258 127),(R (R Z7633 u94 94) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4970 u38 38) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1494 u94 94),(R (R Z5859 u48 48) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2635 113),Z6826,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,(R Z7796 u122 122),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5144 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1801,(R Z6152 u108 108),Z1801,Z1801⟩,⟨Z2800,(R Z7015 u122 122),Z2800,Z2800⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z941 u17 17),(R Z5223 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1893 u38 38),(R Z6254 u98 98),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u40 Z2873 40),Z7115,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4234 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1247,(R Z5512 u38 38),Z1247,Z1247⟩,⟨(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R Z6535 u98 98),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122)⟩,⟨(R u127 Z3151 127),Z7395,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4828 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,(R (R (R Z5713 u36 36) u48 48) u112 112),Z1389,Z1389⟩,⟨(R u49 Z2518 49),Z6703,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R Z7679 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z693,(R (R Z5015 u36 36) u76 76),Z693,Z693⟩,⟨Z1553,Z5996,Z1553,Z1553⟩,⟨(R Z2695 u84 84),(R Z6875 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3578⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3837,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z986 18),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1923,Z6316,Z1923,Z1923⟩,⟨(R u113 Z2953 113),Z7149,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z282,(R (R Z4498 u48 48) u112 112),Z282,Z282⟩,⟨Z1283,(R Z5548 u36 36),Z1283,Z1283⟩,⟨(R Z2240 u108 108),(R Z6562 u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3198,(R Z7442 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4879 u48 48) u112 112),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1406,(R (R (R (R Z5757 u36 36) u38 38) u48 48) u112 112),Z1406,Z1406⟩,⟨(R u113 Z2539 113),(R Z6737 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3392,(R (R (R Z7696 u94 94) u98 98) u122 122),Z3392,Z3392⟩⟩,⟨⟨(R Z722 u94 94),(R Z5059 u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u88 Z1649 88),(R Z6060 u94 94),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2733 113),Z6928,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R (R Z5281 u38 38) u48 48) u84 84) u112 112),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2015,(R Z6446 u122 122),Z2015,Z2015⟩,⟨(R u63 Z3037 63),(R Z7322 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4576 u36 36) u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1301,Z5607,Z1301,Z1301⟩,⟨Z2341,(R Z6599 u122 122),Z2341,Z2341⟩,⟨(R u63 Z3244 63),(R Z7594 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z569,(R (R Z4925 u76 76) u84 84),Z569,Z569⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z5811 u38 38) u48 48) u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2597 49),(R Z6788 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R (R Z7740 u98 98) u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z749 79),Z5114,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,Z6112,Z1765,Z1765⟩,⟨Z2787,(R Z6986 u94 94),Z2787,Z2787⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4070 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1165 88),(R (R Z5464 u36 36) u38 38),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2102,(R Z6500 u94 94),Z2102,Z2102⟩,⟨Z3091,(R (R Z7348 u94 94) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4718 u48 48) u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1349,Z5661,Z1349,Z1349⟩,⟨(R u106 Z2393 106),(R Z6671 u122 122),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3263 127),(R Z7641 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4980 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,(R (R Z5871 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2654,(R Z6830 u94 94),Z2654,Z2654⟩,⟨Z3512,(R Z7842 u122 122),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5148 u36 36) u38 38),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1812,Z6162,Z1812,Z1812⟩,⟨(R u63 Z2821 63),(R Z7058 u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30821 ok30821)
