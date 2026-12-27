import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s23258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927848737165393964) (lf 57349) (lf 57349)) (node (lf 56628540203047) (lf 1135001672419639340) (lf 56628540203047) (lf 56628540203047)) (node (lf 64327135158341) (lf 74771354484744) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980598971) (lf 120958897029212) (lf 16980598971) (lf 16980598971))) (node (node (lf 92918464454789) (lf 756683907067609104) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 12818571332) (lf 1417261) (lf 1417261)) (node (lf 139103053717661) (lf 909828289731313684) (lf 139103053717661) (lf 139103053717661)) (node (lf 3375377) (lf 8560235117180634153034) (lf 3375377) (lf 3375377))) (node (node (lf 12013707411) (lf 6443040792) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 1044940128051331110) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577781959) (lf 103365099421732) (lf 16577781959) (lf 16577781959)) (lf 3408207)) (node (node (lf 121508719730843) (lf 8855220874082240544808) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217821732469624815622) (lf 108864469516356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990771) (lf 1098981674580869162) (lf 1990771) (lf 1990771)) (lf 878297594512916496))) (node (node (node (lf 1335435) (lf 95668451147822) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 8855392014166615818286) (lf 1384489) (lf 1384489)) (node (lf 14832803989) (lf 891816089439748104) (lf 14832803989) (lf 14832803989)) (node (lf 141304224719069) (lf 990902981044699210) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11476787339) (lf 783705504831881232) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 1044940126038065160) (lf 131403384971431) (lf 131403384971431)) (node (lf 1585337444088922144) (lf 990873288056537108) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3359007)) (node (node (lf 85771907383428) (lf 774704902646890524) (lf 85771907383428) (lf 85771907383428)) (node (lf 1414197357163462682) (lf 12819333168) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 15638241449) (lf 1044925280752042020) (lf 15638241449) (lf 15638241449)) (lf 3375457)) (node (node (lf 1319063) (lf 963862685677174824) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 1004423676739420234) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727329169461) (lf 127555697705008) (lf 68727329169461) (lf 68727329169461)) (lf 94568939094040))) (node (node (node (lf 1351813) (lf 1135014320695902262) (lf 1351813) (lf 1351813)) (node (lf 101716168335497) (lf 117654187327540) (lf 101716168335497) (lf 101716168335497)) (node (lf 138003542139083) (lf 1098953083654602760) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 108864268501062) (lf 2105583) (lf 2105583))) (node (node (lf 94568470102148) (lf 1080949679992307736) (lf 94568470102148) (lf 94568470102148)) (node (lf 3288703017) (lf 909832138022010900) (lf 3288703017) (lf 3288703017)) (node (lf 1925315) (lf 1098959680724369428) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 10330320810210796666888) (lf 85768350007324) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399599773) (lf 909832140035276850) (lf 103916399599773) (lf 103916399599773)) (node (lf 68727060930605) (lf 103365233639462) (lf 68727060930605) (lf 68727060930605)) (lf 3178861)) (node (node (lf 6509830169) (lf 837764092583641132) (lf 6509830169) (lf 6509830169)) (node (lf 13893197967) (lf 6567707497755597504520) (lf 13893197967) (lf 13893197967)) (node (lf 2023667) (lf 134148203774000) (lf 2023667) (lf 2023667)) (lf 963877533110681628))) (node (node (node (lf 7305658333200028598407) (lf 116554675683395) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 58827831877675) (lf 113256140750920) (lf 58827831877675) (lf 58827831877675)) (node (lf 8389369947) (lf 81368424251412) (lf 8389369947) (lf 8389369947)) (node (lf 8657969249) (lf 1098987168514752580) (lf 8657969249) (lf 8657969249))) (node (node (lf 1187857) (lf 1135001672419213336) (lf 1187857) (lf 1187857)) (node (lf 133603213598867) (lf 105014366863396) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443580645) (lf 909817289648767012) (lf 16443580645) (lf 16443580645)) (lf 3408193)) (node (node (lf 12550627475) (lf 6862963506918730334248) (lf 12550627475) (lf 12550627475)) (node (lf 175930450772000) (lf 122609640865874) (lf 175930450772000) (lf 175930450772000)) (node (lf 16040911023) (lf 1098969576329019430) (lf 16040911023) (lf 16040911023)) (lf 3391869)) (node (node (lf 88255274414891845003001860) (lf 981879282807144492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 102158438020455122562727954) (lf 8560027915313891016712) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248985273) (lf 1098979476094484530) (lf 17248985273) (lf 17248985273)) (lf 954855490918711336)))) (node (node (node (node (lf 155659) (lf 94568939520044) (lf 155659) (lf 155659)) (node (lf 100617059377319) (lf 1080959575597154350) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132995510293) (lf 74774038839304) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250171) (lf 108863999754308) (lf 16846250171) (lf 16846250171))) (node (node (lf 92368171745412) (lf 774698304234946576) (lf 92368171745412) (lf 92368171745412)) (node (lf 59926672416805) (lf 860278797419986952) (lf 59926672416805) (lf 59926672416805)) (node (lf 1135028616763703452) (lf 101165002752020) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326229) (lf 9003002015344788996178) (lf 3326229) (lf 3326229))) (node (node (lf 12013756563) (lf 117654187327512) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 105015709876266) (lf 100617327796375) (lf 100617327796375)) (node (lf 62129453998121) (lf 1044938478649671716) (lf 62129453998121) (lf 62129453998121)) (lf 3539279)) (node (node (lf 12684861589) (lf 981877083783725096) (lf 12684861589) (lf 12684861589)) (node (lf 1035941177349128326) (lf 120959097602116) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577896691) (lf 8560181056392919564330) (lf 16577896691) (lf 16577896691)) (lf 927848735286345744))) (node (node (node (lf 7158066364012550996100) (lf 1135002774548742190) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 1080959575597514798) (lf 26940786663433) (lf 26940786663433)) (node (lf 12618104422856248573974) (lf 103363220701192) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060609606975676) (lf 1044956072177893468) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 13624500363) (lf 1080943082922737680) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 1004392886789505044) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 942183) (lf 8560181044298291658772) (lf 942183) (lf 942183)) (lf 3522847)) (node (node (lf 116558702747780) (lf 783712100559470620) (lf 116558702747780) (lf 116558702747780)) (node (lf 103916399583387) (lf 111063492804656) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315742795) (lf 103365233475622) (lf 7315742795) (lf 7315742795)) (lf 3490145)) (node (node (lf 1564827) (lf 1080956277062631464) (lf 1564827) (lf 1564827)) (node (lf 1053955576127045770) (lf 1098989372571549770) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434676543674628493180980) (lf 108864268189744) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 13086654488))) (node (node (node (lf 4764803079) (lf 1080966176089964602) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160357) (lf 7822257256844736544822) (lf 128105521160357) (lf 128105521160357)) (node (lf 138003407790235) (lf 738671707312914452) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056431) (lf 1098989372370223178) (lf 2056431) (lf 2056431))) (node (node (lf 5301739535) (lf 92362466721816) (lf 5301739535) (lf 5301739535)) (node (lf 3288670225) (lf 105013293449236) (lf 3288670225) (lf 3288670225)) (node (lf 8929278100447367282850) (lf 747687702660694052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359023)) (node (node (lf 1261025489527668744) (lf 8855392004271011168284) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 103916332482716) (lf 105015306715186) (lf 103916332482716) (lf 103916332482716)) (node (lf 110016824881924623630630956) (lf 103365233967142) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3457393)) (node (node (lf 10805813393) (lf 981879282806980652) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 7305577260705321746440) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880279) (lf 990902974870536240) (lf 16577880279) (lf 16577880279)) (lf 774711497837576227))) (node (node (node (lf 22541666164741) (lf 1135024766928781398) (lf 22541666164741) (lf 22541666164741)) (node (lf 90068884478223274941366282) (lf 119853210615880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 68725987057749) (lf 81371108605972) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050865) (lf 990907372917112900) (lf 17249050865) (lf 17249050865))) (node (node (lf 9731956873) (lf 927837185984806936) (lf 9731956873) (lf 9731956873)) (node (lf 1089973376418857106) (lf 990896932388569124) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1892455) (lf 1098968476816900132) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 14698373275) (lf 7895981175048344272936) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 14966784108) (lf 581699) (lf 581699)) (node (lf 62129856946281) (lf 891806189405732906) (lf 62129856946281) (lf 62129856946281)) (lf 3383707)) (node (node (lf 125905424130181) (lf 7822347323339725979692) (lf 125905424130181) (lf 125905424130181)) (node (lf 120410819158163) (lf 828753600028393480) (lf 120410819158163) (lf 120410819158163)) (node (lf 2105577) (lf 1044932977064706098) (lf 2105577) (lf 2105577)) (lf 107213658783784)))) (node (node (node (node (lf 1204357) (lf 1080958476085649452) (lf 1204357) (lf 1204357)) (node (lf 127004935774343) (lf 7822257252446690033710) (lf 127004935774343) (lf 127004935774343)) (node (lf 12544200348022960848916) (lf 103366442156040) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 70926889558125) (lf 127555697705028) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2885804043) (lf 7822194185559232315408) (lf 2885804043) (lf 2885804043)) (node (lf 103365704237220) (lf 105015709597704) (lf 103365704237220) (lf 103365704237220)) (node (lf 778327) (lf 909830488754569236) (lf 778327) (lf 778327)) (lf 3473689)) (node (node (lf 1220629) (lf 6420223628153316507676) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 909832139498405930) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13282128667113555558440) (lf 990882084149559332) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391829)) (node (node (lf 8117414157133615939732) (lf 837761896110571560) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 40136939708425) (lf 14966161476) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577880275) (lf 103366038798384) (lf 16577880275) (lf 16577880275)) (lf 89619862126608))) (node (node (node (lf 4630585349) (lf 117660831105076) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 100062001020980) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430036119) (lf 1098953083654275080) (lf 14430036119) (lf 14430036119)) (node (lf 1153060609204125884) (lf 108864268189764) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10537279621) (lf 1080943082922901520) (lf 10537279621) (lf 10537279621)) (node (lf 26941189365777) (lf 860285395295158292) (lf 26941189365777) (lf 26941189365777)) (node (lf 1990885) (lf 909808495837659156) (lf 1990885) (lf 1990885)) (lf 3260709)) (node (node (lf 5838921751) (lf 9297942725255005323292) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 12818677808) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040943787) (lf 91266713255974) (lf 16040943787) (lf 16040943787)) (lf 3195235)) (node (node (lf 1826967) (lf 6715398563727063498796) (lf 1826967) (lf 1826967)) (node (lf 7315628107) (lf 1044956072647655516) (lf 7315628107) (lf 7315628107)) (node (lf 16980549845) (lf 12617351216) (lf 16980549845) (lf 16980549845)) (lf 117658683621400))) (node (node (node (lf 10134560903) (lf 10939531336) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468516) (lf 100062001168438) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 9224371956933029609626) (lf 846767999343181844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 127555966173288) (lf 2023647) (lf 2023647))) (node (node (lf 11745239183) (lf 783720896249823256) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 860280998322323492) (lf 1466419) (lf 1466419)) (node (lf 7047258181) (lf 846770199440212004) (lf 7047258181) (lf 7047258181)) (lf 3162419)) (node (node (lf 6107144219) (lf 8855419025868775440412) (lf 6107144219) (lf 6107144219)) (node (lf 1135011022429847708) (lf 14966816952) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7449731119) (lf 1098969576328691750) (lf 7449731119) (lf 7449731119)) (lf 3178869)) (node (node (lf 417827) (lf 819749695013699628) (lf 417827) (lf 417827)) (node (lf 16107815056) (lf 6125057697579801018376) (lf 16107815056) (lf 16107815056)) (node (lf 16577896681) (lf 1044956066809086000) (lf 16577896681) (lf 16577896681)) (lf 878297596123529256))) (node (node (node (lf 40134926016521) (lf 138551552344160) (lf 40134926016521) (lf 40134926016521)) (node (lf 129204361732267) (lf 981901273442500692) (lf 129204361732267) (lf 129204361732267)) (node (lf 68725987057693) (lf 801722102096216084) (lf 68725987057693) (lf 68725987057693)) (node (lf 3219847) (lf 1098999263142838340) (lf 3219847) (lf 3219847))) (node (node (lf 10805715081) (lf 95663954444312) (lf 10805715081) (lf 10805715081)) (node (lf 64324987412501) (lf 1099000915631702052) (lf 64324987412501) (lf 64324987412501)) (node (lf 7986798631) (lf 7305712384087305895972) (lf 7986798631) (lf 7986798631)) (lf 3293509)) (node (node (lf 10478164982626875818004) (lf 9297933724652820332584) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1663171) (lf 108864470483014) (lf 1663171) (lf 1663171)) (node (lf 13577380161132323242088) (lf 9002812842170206535722) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 89619861536784)) (node (node (lf 8412490009117514285188) (lf 954857685445673004) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8043744303020015894674) (lf 846770197561163784) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153056760913526968) (lf 9002956961756329164850) (lf 1153056760913526968) (lf 1153056760913526968)) (lf 783720904101576748)))) (node (node (node (node (lf 1204359) (lf 878301994572759086) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447522) (lf 95663954657326) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 134705007206611) (lf 990893082218823688) (lf 134705007206611) (lf 134705007206611)) (node (lf 14020102025498824900700) (lf 945864785747656774) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1171595) (lf 9297933711458680799248) (lf 1171595) (lf 1171595)) (node (lf 61026049810471) (lf 891817738707189768) (lf 61026049810471) (lf 61026049810471)) (node (lf 1827023) (lf 1098981673104474132) (lf 1827023) (lf 1827023)) (lf 3375389)) (node (node (lf 46732801155093) (lf 756690505747988508) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416630952) (lf 105014769844266) (lf 12416630952) (lf 12416630952)) (node (lf 132506789404841) (lf 8560181053094384680996) (lf 132506789404841) (lf 132506789404841)) (lf 3359067)) (node (node (lf 221207) (lf 927833888658145320) (lf 221207) (lf 221207)) (node (lf 6107553867) (lf 1044943978019749958) (lf 6107553867) (lf 6107553867)) (node (lf 16309182643) (lf 12348588080) (lf 16309182643) (lf 16309182643)) (lf 1134996725959720976))) (node (node (node (lf 1122437) (lf 138549404860468) (lf 1122437) (lf 1122437)) (node (lf 10920940892388331913224) (lf 113256140750900) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1794139) (lf 9002902895471056437256) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 12617351236) (lf 974959) (lf 974959))) (node (node (lf 774704907479498884) (lf 774704900767711256) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 62125695688745) (lf 105015978131476) (lf 62125695688745) (lf 62125695688745)) (node (lf 1990887) (lf 990873289130475540) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 14429642887) (lf 1080949679992504348) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 105015978377266) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126030764498567338) (lf 103366442401830) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3178857)) (node (node (lf 270365) (lf 783720899605282860) (lf 270365) (lf 270365)) (node (lf 12322920488879339945998) (lf 127556167499880) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023543) (lf 115454224400432) (lf 2023543) (lf 2023543)) (lf 756694358065217564))) (node (node (node (lf 13355835527) (lf 138551552344136) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962452104) (lf 954865382027067450) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6510321755) (lf 9002776801278559600660) (lf 6510321755) (lf 6510321755)) (node (lf 9445859000902036996286) (lf 945864778902454340) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 11745222791) (lf 954857684640038936) (lf 11745222791) (lf 11745222791)) (node (lf 63225878437907) (lf 105015709827108) (lf 63225878437907) (lf 63225878437907)) (node (lf 7315693605) (lf 101166076002340) (lf 7315693605) (lf 7315693605)) (lf 3359035)) (node (node (lf 10537361555) (lf 9298239962830412316700) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 122608835559494) (lf 1564847) (lf 1564847)) (node (lf 16175194287) (lf 8560235097389424853030) (lf 16175194287) (lf 16175194287)) (lf 3252619)) (node (node (lf 1466531) (lf 9297978762848117375020) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 828752500516749320) (lf 1728595) (lf 1728595)) (node (lf 16577798329) (lf 134148204101680) (lf 16577798329) (lf 16577798329)) (lf 837761900606865448))) (node (node (node (lf 79791760605869319544422404) (lf 6346436645261274316816) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633913991695816810658) (lf 1080983764853325914) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8389369885) (lf 9002812830075578630164) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 8117477228414757322822) (lf 3178761) (lf 3178761))) (node (node (lf 5570207763) (lf 6442876952) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258007) (lf 105015978278950) (lf 65424633258007) (lf 65424633258007)) (node (lf 15638257863) (lf 101166076166180) (lf 15638257863) (lf 15638257863)) (lf 3293511)) (node (node (lf 1279072873855819796) (lf 783718698971414568) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 1630279) (lf 127556168155240) (lf 1630279) (lf 1630279)) (node (lf 13577380161132188991536) (lf 909830490230964266) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 878294295977984016)) (node (node (lf 30239724216359) (lf 9298122878036193493036) (lf 30239724216359) (lf 30239724216359)) (node (lf 1744981) (lf 765686710691774472) (lf 1744981) (lf 1744981)) (node (lf 8255135803) (lf 1098976173398786098) (lf 8255135803) (lf 8255135803)) (lf 837764099630121004))))) (node (node (node (node (node (lf 90117) (lf 954857689941966892) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 9298239971626505338924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734814781461) (lf 891787497708060680) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315739) (lf 127555966795880) (lf 16846315739) (lf 16846315739))) (node (node (lf 756683911430455428) (lf 756683908678221840) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055131685) (lf 134153237332063) (lf 26941055131685) (lf 26941055131685)) (node (lf 138553297944788) (lf 945857086750343188) (lf 138553297944788) (lf 138553297944788)) (node (lf 3457297) (lf 8560280153176907939914) (lf 3457297) (lf 3457297))) (node (node (lf 14161191059) (lf 113256140750872) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 1098983323579875366) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577781927) (lf 891816091318796324) (lf 16577781927) (lf 16577781927)) (lf 3440975)) (node (node (lf 10805813397) (lf 837761893560385576) (lf 10805813397) (lf 10805813397)) (node (lf 118211393151111) (lf 111063492804676) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852679251) (lf 891806189405896746) (lf 7852679251) (lf 7852679251)) (lf 89619861766160))) (node (node (node (lf 1597579) (lf 107214061436974) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 9298113871936450363438) (lf 26940786663461) (lf 26940786663461)) (node (lf 134705007206549) (lf 909830487949262856) (lf 134705007206549) (lf 134705007206549)) (node (lf 141304224522429) (lf 1044946176573243466) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 13624270987) (lf 783705506442493968) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 105012488142856) (lf 131403384971407) (lf 131403384971407)) (node (lf 843877) (lf 1044916484390289428) (lf 843877) (lf 843877)) (lf 3408159)) (node (node (lf 116558702747794) (lf 7822194192156302082076) (lf 116558702747794) (lf 116558702747794)) (node (lf 1414197357163397146) (lf 12617244720) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 16175145129) (lf 9003056033251550101540) (lf 16175145129) (lf 16175145129)) (lf 3408225)) (node (node (lf 1319055) (lf 981877084186689576) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 1044946177043005514) (lf 120410416439435) (lf 120410416439435)) (node (lf 64328208916533) (lf 12348915760) (lf 64328208916533) (lf 64328208916533)) (lf 107213926793240))) (node (node (node (lf 11074183301) (lf 107214866546746) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 119853210615860) (lf 128105521160359) (lf 128105521160359)) (node (lf 138003542139035) (lf 738671705970737172) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105567) (lf 990902981313134666) (lf 2105567) (lf 2105567))) (node (node (lf 94568470151300) (lf 1134992876326060056) (lf 94568470151300) (lf 94568470151300)) (node (lf 3288702993) (lf 945860935041040404) (lf 3288702993) (lf 3288702993)) (node (lf 1925283) (lf 747687701318516772) (lf 1925283) (lf 1925283)) (lf 3195179)) (node (node (lf 1261025489527685140) (lf 927827291588378652) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 139100906021037) (lf 945860937054306354) (lf 139100906021037) (lf 139100906021037)) (node (lf 7584194605) (lf 909830489962528806) (lf 7584194605) (lf 7584194605)) (lf 3244397)) (node (node (lf 270353) (lf 94562832252972) (lf 270353) (lf 270353)) (node (lf 16040714439) (lf 828743704423596040) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 990900775847247920) (lf 2023655) (lf 2023655)) (lf 981891931620196380))) (node (node (node (lf 1122313) (lf 116561319559252) (lf 1122313) (lf 1122313)) (node (lf 32438747488267) (lf 116554675683400) (lf 32438747488267) (lf 32438747488267)) (node (lf 6241869853) (lf 909808493555744788) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 990902974870536260) (lf 1056881) (lf 1056881))) (node (node (lf 1225005489071464462) (lf 95661001654296) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 837769598262853778) (lf 891817740586237988) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15638241445) (lf 990882084149395492) (lf 15638241445) (lf 15638241445)) (lf 3440961)) (node (node (lf 14698111123) (lf 774711499716657192) (lf 14698111123) (lf 14698111123)) (node (lf 175930450772000) (lf 120959098355804) (lf 175930450772000) (lf 175930450772000)) (node (lf 16040714415) (lf 101166478655530) (lf 16040714415) (lf 16040714415)) (lf 3416479)) (node (node (lf 88255274414894044026257412) (lf 94564443029548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 102158438020456222074355730) (lf 738665112927502344) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007273) (lf 990895284060651570) (lf 2007273) (lf 2007273)) (lf 954870334661230632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213927219244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 7822239238048180518958) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327672045589) (lf 1098953083654111240) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 111063023042628) (lf 16846119099) (lf 16846119099))) (node (node (lf 92368641532038) (lf 6715389541134645952528) (lf 92368641532038) (lf 92368641532038)) (node (lf 11611234469) (lf 860280996443275272) (lf 11611234469) (lf 11611234469)) (node (lf 138553297895580) (lf 1098979474081218580) (lf 138553297895580) (lf 138553297895580)) (node (lf 3375385) (lf 1099005860212736104) (lf 3375385) (lf 3375385))) (node (node (lf 14161240211) (lf 131948912312344) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 105015978311722) (lf 135801968418983) (lf 135801968418983)) (node (lf 13282160193960349040712) (lf 103365099749412) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162451)) (node (node (lf 14832345237) (lf 92365419610152) (lf 14832345237) (lf 14832345237)) (node (lf 1035945575395639430) (lf 122610311200836) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846332147) (lf 891806191956049962) (lf 16846332147) (lf 16846332147)) (lf 954870333050617872))) (node (node (node (lf 1089541) (lf 13086818356) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 1135002771931267118) (lf 57727649128487) (lf 57727649128487)) (node (lf 14430134471) (lf 990866690986770440) (lf 14430134471) (lf 14430134471)) (node (lf 9445872513900345000124) (lf 120958627971164) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537279627) (lf 8855256889685120040976) (lf 10537279627) (lf 10537279627)) (node (lf 1071961176664227982) (lf 860278798225293332) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 106994141370981130044981282) (lf 9002902902068126203924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789)) (node (node (lf 1237015) (lf 7822203199355556839452) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 115461539381296) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315742763) (lf 91264028901414) (lf 7315742763) (lf 7315742763)) (lf 3514795)) (node (node (lf 1826971) (lf 1134999473396383784) (lf 1826971) (lf 1826971)) (node (lf 1053962173196812426) (lf 1044950575089516626) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980549875) (lf 111063291478064) (lf 16980549875) (lf 16980549875)) (lf 107214597963800))) (node (node (node (lf 2617368583) (lf 113262784528456) (lf 2617368583) (lf 2617368583)) (node (lf 128104447385737) (lf 837769592691966006) (lf 128104447385737) (lf 128104447385737)) (node (lf 9224371956933029675210) (lf 7305649324896429572116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 115461338267730) (lf 2056415) (lf 2056415))) (node (node (lf 5301985295) (lf 954855485616750616) (lf 5301985295) (lf 5301985295)) (node (lf 7583703081) (lf 1098983322371915796) (lf 7583703081) (lf 7583703081)) (node (lf 1876069) (lf 8560036937906308562980) (lf 1876069) (lf 1876069)) (lf 3408175)) (node (node (lf 1269787) (lf 9298113862040845713436) (lf 1269787) (lf 1269787)) (node (lf 138551150198956) (lf 1098983324385181746) (lf 138551150198956) (lf 138551150198956)) (node (lf 1957999) (lf 1098981674312433702) (lf 1957999) (lf 1957999)) (lf 3482023)) (node (node (lf 303139) (lf 94564442865708) (lf 303139) (lf 303139)) (node (lf 16174932113) (lf 8559955857719852957704) (lf 16174932113) (lf 16174932113)) (node (lf 16577880247) (lf 1044946171204288560) (lf 16577880247) (lf 16577880247)) (lf 774711505823563816))) (node (node (node (lf 40133852209157) (lf 119859854442586) (lf 40133852209157) (lf 40133852209157)) (node (lf 90068884532266470469812234) (lf 131948912312392) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53332555767837) (lf 1098959680723877908) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105585) (lf 1044950569250865220) (lf 2105585) (lf 2105585))) (node (node (lf 10805715081) (lf 954858784151683096) (lf 10805715081) (lf 10805715081)) (node (lf 8929061901273685835922) (lf 1044940127917113380) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7047274567) (lf 828760198977306660) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 8043618171440365453450) (lf 8043555127638289121320) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 134153237889140) (lf 614467) (lf 614467)) (node (lf 62129722695729) (lf 990885382684278826) (lf 62129722695729) (lf 62129722695729)) (lf 3506559)) (node (node (lf 125905692565637) (lf 927836087681400876) (lf 125905692565637) (lf 125905692565637)) (node (lf 133605361377491) (lf 846767998537875464) (lf 133605361377491) (lf 133605361377491)) (node (lf 17248886969) (lf 1098976173398458418) (lf 17248886969) (lf 17248886969)) (lf 1080956280485314600)))) (node (node (node (node (lf 1335429) (lf 1135001675037114412) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 837765194645454894) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832804051) (lf 101164197117960) (lf 14832804051) (lf 14832804051)) (node (lf 68727329366109) (lf 12348915780) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2885902347) (lf 8043555114444149587984) (lf 2885902347) (lf 2885902347)) (node (lf 1433647) (lf 122607895642120) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 990895282047385620) (lf 778319) (lf 778319)) (lf 3490073)) (node (node (lf 29139004497941) (lf 756690502795198492) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 945860936517435434) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13282160193960348811304) (lf 1044925280483311652) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3424597)) (node (node (lf 270363) (lf 8855274917277769089064) (lf 270363) (lf 270363)) (node (lf 57729259986953) (lf 134153237332036) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577880243) (lf 97863783039024) (lf 16577880243) (lf 16577880243)) (lf 107212048171024))) (node (node (node (lf 2483200005) (lf 10939531316) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 954865381221548084) (lf 57727112224777) (lf 57727112224777)) (node (lf 9076798001593970114710) (lf 7453376393276635529224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056891) (lf 111063291478084) (lf 1056891) (lf 1056891))) (node (node (lf 11611021445) (lf 1080943082923098128) (lf 11611021445) (lf 11611021445)) (node (lf 62125695688749) (lf 1004400583371014164) (lf 62125695688749) (lf 62125695688749)) (node (lf 1876163) (lf 9002920916466635718676) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 12282159251) (lf 954848888547082268) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 134153237332016) (lf 138001260109979) (lf 138001260109979)) (node (lf 16846250187) (lf 846774597621006374) (lf 16846250187) (lf 16846250187)) (lf 3260771)) (node (node (lf 1564815) (lf 6862972516317008347180) (lf 1564815) (lf 1564815)) (node (lf 7315628101) (lf 120959097733212) (lf 7315628101) (lf 7315628101)) (node (lf 16443547861) (lf 134153036005424) (lf 16443547861) (lf 16443547861)) (lf 117660831105048))) (node (node (node (lf 11208302727) (lf 13087014984) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 954863183003811894) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9224371956382669815962) (lf 747678909252026388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 1099005865044639848) (lf 2023615) (lf 2023615))) (node (node (lf 13892722831) (lf 94561490010136) (lf 13892722831) (lf 13892722831)) (node (lf 32439284441139) (lf 105014366699556) (lf 32439284441139) (lf 32439284441139)) (node (lf 7047258149) (lf 7305676355290286866468) (lf 7047258149) (lf 7047258149)) (lf 3326259)) (node (node (lf 3959644171) (lf 9298140883638609985564) (lf 3959644171) (lf 3959644171)) (node (lf 138551150084252) (lf 12819300420) (lf 138551150084252) (lf 138551150084252)) (node (lf 16175194347) (lf 8560181054193896308774) (lf 16175194347) (lf 16175194347)) (lf 3277173)) (node (node (lf 1351843) (lf 7822239236948668891180) (lf 1351843) (lf 1351843)) (node (lf 16107815056) (lf 6272631650169745866760) (lf 16107815056) (lf 16107815056)) (node (lf 2023669) (lf 120953527566384) (lf 2023669) (lf 2023669)) (lf 107213658423336))) (node (node (node (lf 40134926082057) (lf 774698303697911824) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082649227) (lf 1080980466318442580) (lf 102816082649227) (lf 102816082649227)) (node (lf 8389369941) (lf 7305712375291212873748) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 127550597431364) (lf 3260675) (lf 3260675))) (node (node (lf 1204243) (lf 1080959575597105176) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 860285396503117862) (lf 64324987297813) (lf 64324987297813)) (node (lf 6912794663) (lf 8560090981101837107236) (lf 6912794663) (lf 6912794663)) (lf 3342661)) (node (node (lf 10478164982626875818004) (lf 783718697629237288) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1728707) (lf 111063493738570) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992432) (lf 103366442434602) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 107212047581200)) (node (node (lf 1026913085091496068) (lf 8855392013067104190508) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8929188018558074372242) (lf 765686708007419912) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056315) (lf 9003001997752602951730) (lf 2056315) (lf 2056315)) (lf 878297596391964716)))) (node (node (node (node (lf 1335431) (lf 837765199141748782) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 1080959575597318190) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510330785941) (lf 1044936277747367944) (lf 121510330785941) (lf 121510330785941)) (node (lf 139105067245789) (lf 1044943977549987910) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269899) (lf 783705503489703952) (lf 1269899) (lf 1269899)) (node (lf 11142328842871013457934) (lf 909832137216704520) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1585337444088922204) (lf 891794094777991188) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3391773)) (node (node (lf 46732801187861) (lf 8855193845887406506012) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 1098983323848310826) (lf 1531963) (lf 1531963)) (node (lf 15638257833) (lf 891802893421166628) (lf 15638257833) (lf 15638257833)) (lf 3391835)) (node (node (lf 221199) (lf 954855486422417448) (lf 221199) (lf 221199)) (node (lf 7181295691) (lf 108864469827654) (lf 7181295691) (lf 7181295691)) (node (lf 9224480056519836713138) (lf 108863999754288) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1135014318145765392))) (node (node (node (lf 10000343173) (lf 107214598111286) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335525) (lf 116554675683380) (lf 101716168335525) (lf 101716168335525)) (node (lf 104576584825608357357895706) (lf 8560199052099731406856) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093889000144529899614) (lf 134153036005444) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 85771571773572) (lf 783712100156669976) (lf 85771571773572) (lf 85771571773572)) (node (lf 3288719377) (lf 122608164175892) (lf 3288719377) (lf 3288719377)) (node (lf 1892547) (lf 9003001981259928535060) (lf 1892547) (lf 1892547)) (lf 3227943)) (node (node (lf 14429905047) (lf 1134992876326256668) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 122608164421682) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 62129722712109) (lf 101166210383910) (lf 62129722712109) (lf 62129722712109)) (lf 3211625)) (node (node (lf 6509830173) (lf 8855220876281263800364) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339913230) (lf 1099005865245966440) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896951) (lf 120952453627952) (lf 7986896951) (lf 7986896951)) (lf 774708756574732316))) (node (node (node (lf 11208417415) (lf 113262784675918) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 963872581281824826) (lf 1400875) (lf 1400875)) (node (lf 68725987057755) (lf 801722100888240148) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067569) (lf 990900775847247940) (lf 8658067569) (lf 8658067569))) (node (node (lf 13892706439) (lf 981879282806915096) (lf 13892706439) (lf 13892706439)) (node (lf 92487031301390908245950482) (lf 122607895871524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852564549) (lf 103365099257892) (lf 7852564549) (lf 7852564549)) (lf 3391803)) (node (node (lf 10537361547) (lf 6420241649148895789096) (lf 10537361547) (lf 10537361547)) (node (lf 21475229728) (lf 111063493705802) (lf 21475229728) (lf 21475229728)) (node (lf 16040943823) (lf 9002956955159259398182) (lf 16040943823) (lf 16040943823)) (lf 3449251)) (node (node (lf 1351717) (lf 7822257251347178405932) (lf 1351717) (lf 1351717)) (node (lf 63227757764691) (lf 846766899026231304) (lf 63227757764691) (lf 63227757764691)) (node (lf 2023609) (lf 103366442500146) (lf 2023609) (lf 2023609)) (lf 92369916067880))) (node (node (node (lf 79791760605869320014209030) (lf 6420223621556246741008) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8633859947400709554314) (lf 1135026961187078234) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 139103053766869) (lf 103366442254356) (lf 139103053766869) (lf 139103053766869)) (node (lf 3211529) (lf 8560199086184591867974) (lf 3211529) (lf 3211529))) (node (node (lf 5570453523) (lf 131948911951896) (lf 5570453523) (lf 5570453523)) (node (lf 1396146124410372118) (lf 105014501081126) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15638257831) (lf 1044936279626416164) (lf 15638257831) (lf 15638257831)) (lf 3162443)) (node (node (lf 10537361557) (lf 7822203205952626606120) (lf 10537361557) (lf 10537361557)) (node (lf 47834058006599) (lf 12819333228) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194345) (lf 990895283523780650) (lf 16175194345) (lf 16175194345)) (lf 774708755769425936)) (node (node (lf 30239321546759) (lf 981879283209945132) (lf 30239321546759) (lf 30239321546759)) (node (lf 51132995625029) (lf 801715503818473480) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599027) (lf 12617973828) (lf 16980599027) (lf 16980599027)) (lf 94568939323436))))) (node (node (node (node (node (lf 286725) (lf 963877534184423468) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553314) (lf 954858784151732270) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 64327135158293) (lf 990866690986606600) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315707) (lf 12617973868) (lf 16846315707) (lf 16846315707))) (node (node (lf 79174032212100) (lf 8855193839290336739344) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926672416811) (lf 860268901815189512) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510666338460) (lf 990893083024130068) (lf 121510666338460) (lf 121510666338460)) (node (lf 3490065) (lf 990902975944425546) (lf 3490065) (lf 3490065))) (node (node (lf 12013723795) (lf 116554675683352) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 105014769352746) (lf 135802102669491) (lf 135802102669491)) (node (lf 15503777959) (lf 909830489828311076) (lf 15503777959) (lf 15503777959)) (lf 3457359)) (node (node (lf 12684894365) (lf 92363808997416) (lf 12684894365) (lf 12684894365)) (node (lf 1035945575865442498) (lf 122609103093828) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852679219) (lf 1044928579018194986) (lf 7852679219) (lf 7852679219)) (lf 878301992559493136))) (node (node (node (lf 1335443) (lf 1080959579020197934) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 963865984212058158) (lf 22542605918217) (lf 22542605918217)) (node (lf 1098999269653364884) (lf 990895281242079240) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664395965) (lf 111063023321162) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11476885643) (lf 8855220860888101011472) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 1098983321566609416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 876645) (lf 81371108769812) (lf 876645) (lf 876645)) (lf 3440927)) (node (node (lf 116558232961156) (lf 774704904257503260) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 12818350128) (lf 103916399648939) (lf 103916399648939)) (node (lf 1080992019110461608) (lf 846770199574429734) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440993)) (node (node (lf 1269911) (lf 8855419032465845207080) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 111063493083210) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13724936101522781798484) (lf 134152767569968) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 95668450738200))) (node (node (node (lf 1105927) (lf 981886984287633466) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 131948912312372) (lf 128104447402121) (lf 128104447402121)) (node (lf 138003407855819) (lf 828752501322055700) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 1044946176841678922) (lf 2105535) (lf 2105535))) (node (node (lf 1171471) (lf 774711497837576216) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 990896931314827284) (lf 7583703085) (lf 7583703085)) (node (lf 1990851) (lf 828753601907441700) (lf 1990851) (lf 1990851)) (lf 3244331)) (node (node (lf 1261021641035644936) (lf 8043735265026314502172) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 139100906021021) (lf 990896933328093234) (lf 139100906021021) (lf 139100906021021)) (node (lf 8389501029) (lf 990895283255345190) (lf 8389501029) (lf 8389501029)) (lf 3342701)) (node (node (lf 6509830161) (lf 927836086473228332) (lf 6509830161) (lf 6509830161)) (node (lf 13893165199) (lf 846758102933078024) (lf 13893165199) (lf 13893165199)) (node (lf 2023639) (lf 1044943972181000240) (lf 2023639) (lf 2023639)) (lf 107212853477404))) (node (node (node (lf 22541666164743) (lf 117660831187030) (lf 22541666164743) (lf 22541666164743)) (node (lf 58827831894059) (lf 1080980466318344264) (lf 58827831894059) (lf 58827831894059)) (node (lf 68725718605853) (lf 945837291111579668) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056865) (lf 1044946171204288580) (lf 1056865) (lf 1056865))) (node (node (lf 10035244966473436872712) (lf 819750793317302296) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1089973376620322978) (lf 909832139095752740) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16443547813) (lf 1044925280483147812) (lf 16443547813) (lf 16443547813)) (lf 3473729)) (node (node (lf 12550627467) (lf 7600833269868454576168) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 127556168122472) (lf 1597507) (lf 1597507)) (node (lf 8855513644349823500462) (lf 103365501911082) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539325)) (node (node (lf 95119098552453) (lf 1080958476085690412) (lf 95119098552453) (lf 95119098552453)) (node (lf 120410953392339) (lf 9002749773083725561864) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443580601) (lf 103366039273522) (lf 16443580601) (lf 16443580601)) (lf 963877533915988008)))) (node (node (node (node (lf 1106053) (lf 1080958476085461027) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 819750796135940142) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327135043605) (lf 8560090965708674318344) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 115461069619268) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 92368641532036) (lf 6862963493724590800912) (lf 92368641532036) (lf 92368641532036)) (node (lf 12684992683) (lf 105012487651336) (lf 12684992683) (lf 12684992683)) (node (lf 794719) (lf 103364025679892) (lf 794719) (lf 794719)) (lf 3408153)) (node (node (lf 14161436819) (lf 138546787385368) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 105014769516586) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13282160193960349040680) (lf 1098981674178215972) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293523)) (node (node (lf 121508719730837) (lf 1080956277062271016) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486466157489704943750) (lf 127556167467076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662547) (lf 1044928579286925354) (lf 16443662547) (lf 16443662547)) (lf 963877532305375248))) (node (node (node (lf 1409359877) (lf 113262784528436) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 9298239972726016966702) (lf 57727112241161) (lf 57727112241161)) (node (lf 16577650899) (lf 1044909887320522760) (lf 16577650899) (lf 16577650899)) (node (lf 1153060609606779068) (lf 1098999267706437724) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 11611021451) (lf 8855274904083629555728) (lf 11611021451) (lf 11611021451)) (node (lf 8781505959233624260750) (lf 860280997248581652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1892581) (lf 8117477200926966628372) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 3691192343) (lf 783712103512260636) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393243) (lf 120959097602096) (lf 138001394393243) (lf 138001394393243)) (node (lf 7181262891) (lf 891803990382477350) (lf 7181262891) (lf 7181262891)) (lf 3539297)) (node (node (lf 1237135) (lf 9298239969427482083368) (lf 1237135) (lf 1237135)) (node (lf 6241738821) (lf 115461539594322) (lf 6241738821) (lf 6241738821)) (node (lf 16443662549) (lf 120958896275504) (lf 16443662549) (lf 16443662549)) (lf 13086818328))) (node (node (node (lf 4765048839) (lf 117660831105096) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160329) (lf 954863182198407222) (lf 128105521160329) (lf 128105521160329)) (node (lf 8191345281055680184474) (lf 8560027921910960783380) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 1044956072446328924) (lf 2056383) (lf 2056383))) (node (node (lf 9731956875) (lf 92365419511832) (lf 9731956875) (lf 9731956875)) (node (lf 7583703057) (lf 1099000914557960212) (lf 7583703057) (lf 7583703057)) (node (lf 7315726437) (lf 747687705345048612) (lf 7315726437) (lf 7315726437)) (lf 3440943)) (node (node (lf 1946378251) (lf 963856088607408156) (lf 1946378251) (lf 1946378251)) (node (lf 138551150198940) (lf 1099000916571226162) (lf 138551150198940) (lf 138551150198940)) (node (lf 7584211023) (lf 891803990382641190) (lf 7584211023) (lf 7584211023)) (lf 3506545)) (node (node (lf 319523) (lf 1080958476085526572) (lf 319523) (lf 319523)) (node (lf 1966286) (lf 666607518889443336) (lf 1966286) (lf 1966286)) (node (lf 16577781943) (lf 111057922768944) (lf 16577781943) (lf 16577781943)) (lf 774711499381112872))) (node (node (node (lf 22541666230281) (lf 1135026965952036954) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816082665643) (lf 138546787385416) (lf 102816082665643) (lf 102816082665643)) (node (lf 8389402717) (lf 828760197903564820) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 1098993765584617540) (lf 3162371) (lf 3162371))) (node (node (lf 1187977) (lf 963865983540641816) (lf 1187977) (lf 1187977)) (node (lf 29140480991253) (lf 105014367191076) (lf 29140480991253) (lf 29140480991253)) (node (lf 7047274535) (lf 846774597486788644) (lf 7047274535) (lf 7047274535)) (lf 3178821)) (node (node (lf 1286173) (lf 774711501327269928) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 134155385372788) (lf 680003) (lf 680003)) (node (lf 70926084186161) (lf 1044928579018031146) (lf 70926084186161) (lf 70926084186161)) (lf 3539327)) (node (node (lf 774711505958748292) (lf 9298086849239174463532) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 133605092909203) (lf 8560036922513145774088) (lf 133605092909203) (lf 133605092909203)) (node (lf 2105529) (lf 9002902918560800620594) (lf 2105529) (lf 2105529)) (lf 1080971124227833896)))) (node (node (node (node (lf 1597573) (lf 95668450787374) (lf 1597573) (lf 1597573)) (node (lf 127005875298439) (lf 8855274920576303972398) (lf 127005875298439) (lf 127005875298439)) (node (lf 16443416787) (lf 891813890416492552) (lf 16443416787) (lf 16443416787)) (node (lf 14020102025499227619420) (lf 134152767569988) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5033385995) (lf 774698307187736592) (lf 5033385995) (lf 5033385995)) (node (lf 26941189349415) (lf 105015978033160) (lf 26941189349415) (lf 26941189349415)) (node (lf 1827035) (lf 1044938477575929876) (lf 1827035) (lf 1827035)) (lf 3522841)) (node (node (lf 46731190542357) (lf 7822176177757792567324) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 990896932791222314) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13282160193960214593576) (lf 90167201792036) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3359063)) (node (node (lf 270359) (lf 92365419773992) (lf 270359) (lf 270359)) (node (lf 57729259970569) (lf 909835989198389318) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846315731) (lf 1098976173398310960) (lf 16846315731) (lf 16846315731)) (lf 1080953530431176720))) (node (node (node (lf 4630683653) (lf 13087014964) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 116553870278708) (lf 57727649128457) (lf 57727649128457)) (node (lf 1761493) (lf 8560181037701221892104) (lf 1761493) (lf 1761493)) (node (lf 1056887) (lf 120958896275524) (lf 1056887) (lf 1056887))) (node (node (lf 11611119761) (lf 9298239956233342550032) (lf 11611119761) (lf 11611119761)) (node (lf 3288719401) (lf 105015709696020) (lf 3288719401) (lf 3288719401)) (node (lf 1876131) (lf 8117513229723985657876) (lf 1876131) (lf 1876131)) (lf 3326245)) (node (node (lf 14429642899) (lf 981870486713958428) (lf 14429642899) (lf 14429642899)) (node (lf 138001260044443) (lf 105015709941810) (lf 138001260044443) (lf 138001260044443)) (node (lf 16846250155) (lf 8560090982201348735014) (lf 16846250155) (lf 16846250155)) (lf 3309923)) (node (node (lf 8191210140627507527822) (lf 783720897994670124) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 182526178721860) (lf 122610311331932) (lf 182526178721860) (lf 182526178721860)) (node (lf 139104664461525) (lf 108856349327408) (lf 139104664461525) (lf 139104664461525)) (lf 13087014936))) (node (node (node (lf 13355786375) (lf 131954482479176) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 102261024423994) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1810525) (lf 9002758786880050085908) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 134153036005484) (lf 1958111) (lf 1958111))) (node (node (lf 11745222795) (lf 94562832187416) (lf 11745222795) (lf 11745222795)) (node (lf 32439284424723) (lf 860285396368900132) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852630117) (lf 8560054952304818077732) (lf 7852630117) (lf 7852630117)) (lf 3359031)) (node (node (lf 6107389979) (lf 1080949679992864796) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 14966784068) (lf 1564859) (lf 1564859)) (node (lf 16175194343) (lf 8560199068592405823526) (lf 16175194343) (lf 16175194343)) (lf 3309941)) (node (node (lf 1368227) (lf 819749696624312364) (lf 1368227) (lf 1368227)) (node (lf 16107815056) (lf 738665108900970504) (lf 16107815056) (lf 16107815056)) (node (lf 16577896633) (lf 1098999263142838320) (lf 16577896633) (lf 16577896633)) (lf 819747502097350696))) (node (node (node (lf 79791760533807327459983364) (lf 79168327057424) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167055019) (lf 1135023662652194900) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241820701) (lf 7748434233061047418900) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 1099005860212703300) (lf 3293443) (lf 3293443))) (node (node (lf 1812111379) (lf 1135002771930857496) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 105015709843494) (lf 30239992635415) (lf 30239992635415)) (node (lf 16040927463) (lf 9002812838871671652388) (lf 16040927463) (lf 16040927463)) (lf 3162439)) (node (node (lf 1279072873855819802) (lf 6715398561528040243240) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 5704851525) (lf 115461540249682) (lf 5704851525) (lf 5704851525)) (node (lf 13577380161132323242032) (lf 101166479147050) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 878287698908119056)) (node (node (lf 1026915284114751620) (lf 9298113870836938735660) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8929206032956583854226) (lf 7305676339897124077576) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615707) (lf 1044932977333436466) (lf 8389615707) (lf 8389615707)) (lf 94568939159596)))) (node (node (node (node (lf 1597575) (lf 107214061240366) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 927837187193028654) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 134704470319253) (lf 1098979473275912200) (lf 134704470319253) (lf 134704470319253)) (node (lf 139105067245757) (lf 108864000065606) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1400971) (lf 6715398548333900709904) (lf 1400971) (lf 1400971)) (node (lf 11142328842871013425166) (lf 945860934235734024) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12987084341976450695200) (lf 909808493555908628) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490077)) (node (node (lf 83418980840614172431630340) (lf 9297915703657241051164) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 32439015923739) (lf 105015306240048) (lf 32439015923739) (lf 32439015923739)) (node (lf 16175145189) (lf 9002902910864219226148) (lf 16175145189) (lf 16175145189)) (lf 3539291)) (node (node (lf 10551960966120767406094) (lf 8855392010868080934952) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 5302214667) (lf 1098987173548294214) (lf 5302214667) (lf 5302214667)) (node (lf 2007157) (lf 111063023042608) (lf 2007157) (lf 2007157)) (lf 92369915805720))) (node (node (node (lf 11074084997) (lf 107214598307894) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 1080980466318344244) (lf 92919941079177) (lf 92919941079177)) (node (lf 121510733439179) (lf 1044909887589253128) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 990900782289879110) (lf 2105595) (lf 2105595))) (node (node (lf 94567664795780) (lf 954848888546885656) (lf 94567664795780) (lf 94567664795780)) (node (lf 7583703087) (lf 105013293121556) (lf 7583703087) (lf 7583703087)) (node (lf 1892515) (lf 1044916484659019796) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 963870385950048390) (lf 819740900531290140) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 105015306387506) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389501035) (lf 891813892429758502) (lf 8389501035) (lf 8389501035)) (lf 3309929)) (node (node (lf 2214797329) (lf 9297942734051098345516) (lf 2214797329) (lf 2214797329)) (node (lf 13893198023) (lf 134153237332076) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 127550328700976) (lf 7986798647) (lf 7986798647)) (lf 783715955829489692))) (node (node (node (lf 13355901063) (lf 1080977173353726030) (lf 13355901063) (lf 13355901063)) (node (lf 32438747504683) (lf 1080966172667281466) (lf 32438747504683) (lf 32438747504683)) (node (lf 53332555816989) (lf 101165002260500) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067553) (lf 1044943972181000260) (lf 8658067553) (lf 8658067553))) (node (node (lf 13892968591) (lf 94564442800152) (lf 13892968591) (lf 13892968591)) (node (lf 92487031319405306755432466) (lf 105015978262564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852564517) (lf 90164517273636) (lf 7852564517) (lf 7852564517)) (lf 3350935)) (node (node (lf 12550643867) (lf 774711498374479912) (lf 12550643867) (lf 12550643867)) (node (lf 21475885104) (lf 122609103994954) (lf 21475885104) (lf 21475885104)) (node (lf 16040943791) (lf 1044926380263669798) (lf 16040943791) (lf 16040943791)) (lf 3187075)) (node (node (lf 29140078370853) (lf 927836086473392172) (lf 29140078370853) (lf 29140078370853)) (node (lf 63227757748243) (lf 738665110243147784) (lf 63227757748243) (lf 63227757748243)) (node (lf 17248985321) (lf 101167015690290) (lf 17248985321) (lf 17248985321)) (lf 107213658587176))) (node (node (node (lf 79791760605869320014209028) (lf 756683905725431824) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8633913990596238000266) (lf 1135039055815114848) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510733455517) (lf 101165002424340) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293449) (lf 1044943972449714246) (lf 3293449) (lf 3293449))) (node (node (lf 10134659219) (lf 100062001020952) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759362289686) (lf 945860936248999974) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 16040911047) (lf 101166076493860) (lf 16040911047) (lf 16040911047)) (lf 3391821)) (node (node (lf 12684861595) (lf 8043564134837543878696) (lf 12684861595) (lf 12684861595)) (node (lf 56630151028807) (lf 134153237921908) (lf 56630151028807) (lf 56630151028807)) (node (lf 17248952553) (lf 1044938479052324906) (lf 17248952553) (lf 17248952553)) (lf 878296495001272336)) (node (node (lf 56628540153895) (lf 9298140892434703007788) (lf 56628540153895) (lf 56628540153895)) (node (lf 64327672045651) (lf 101164196954120) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599019) (lf 108864269123654) (lf 16980599019) (lf 16980599019)) (lf 107213927022636))))) (node (node (node (node (node (lf 90119) (lf 981879287706239020) (lf 90119) (lf 90119)) (node (lf 88859811084653856798556166) (lf 95663954493486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327672045637) (lf 1044909887320358920) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250203) (lf 134153036562548) (lf 16846250203) (lf 16846250203))) (node (node (lf 756683911430455428) (lf 6420241635954756255760) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926403964965) (lf 860277697908342792) (lf 59926403964965) (lf 59926403964965)) (node (lf 138553297944732) (lf 1044936278552674324) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293461) (lf 9003056054142271029322) (lf 3293461) (lf 3293461))) (node (node (lf 14161207443) (lf 1080980466318344216) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 860285396771553322) (lf 101717107859607) (lf 101717107859607)) (node (lf 1908841) (lf 990895283121127460) (lf 1908841) (lf 1908841)) (lf 3490127)) (node (node (lf 14832378013) (lf 954855485616848936) (lf 14832378013) (lf 14832378013)) (node (lf 963883583311200390) (lf 115461539381316) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7718199347) (lf 93465736675370) (lf 7718199347) (lf 7718199347)) (lf 107212047974416))) (node (node (node (lf 1597587) (lf 1080971124630487086) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 981880382721572910) (lf 57727112241189) (lf 57727112241189)) (node (lf 1761367) (lf 1044938476770623496) (lf 1761367) (lf 1761367)) (node (lf 1153060609606975708) (lf 1098993770148298834) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13624369291) (lf 9297942718657935556624) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260774) (lf 860277698713649172) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 876647) (lf 1098959680724041748) (lf 876647) (lf 876647)) (lf 3490079)) (node (node (lf 954848892909928580) (lf 8855211860285916020764) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648923) (lf 108864469516336) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925227) (lf 101166210220070) (lf 1925227) (lf 1925227)) (lf 3473761)) (node (node (lf 1269903) (lf 9298140890235679752232) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 122609103372362) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724904574675183108148) (lf 12617023536) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 107214061027352))) (node (node (node (lf 2617319431) (lf 102265520914490) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 138546787385396) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410684874907) (lf 846766899831537684) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 111063291756618) (lf 2056439) (lf 2056439))) (node (node (lf 3154255887) (lf 783718697226534936) (lf 3154255887) (lf 3154255887)) (node (lf 62125695672337) (lf 1044940126843371540) (lf 62125695672337) (lf 62125695672337)) (node (lf 1990819) (lf 846768000416923684) (lf 1990819) (lf 1990819)) (lf 3326251)) (node (node (lf 1261025489527685128) (lf 954848889352650780) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 139100905906333) (lf 1044940128856637490) (lf 139100905906333) (lf 139100905906333)) (node (lf 8389500973) (lf 1044938478783889446) (lf 8389500973) (lf 8389500973)) (lf 3285391)) (node (node (lf 794657) (lf 954857684640104492) (lf 794657) (lf 794657)) (node (lf 16040714383) (lf 666607516205088776) (lf 16040714383) (lf 16040714383)) (node (lf 2023607) (lf 108858899480624) (lf 2023607) (lf 2023607)) (lf 1135014318951071772))) (node (node (node (lf 40133852209159) (lf 1080981571400237142) (lf 40133852209159) (lf 40133852209159)) (node (lf 90068884532267570048622626) (lf 1135023662652096584) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6510321749) (lf 990873288056373268) (lf 6510321749) (lf 6510321749)) (node (lf 2105597) (lf 111057922768964) (lf 2105597) (lf 2105597))) (node (node (lf 1187983) (lf 95662343831576) (lf 1187983) (lf 1187983)) (node (lf 1089971177395601554) (lf 945860936114782244) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134155989721252) (lf 90167201628196) (lf 134155989721252) (lf 134155989721252)) (lf 3506497)) (node (node (lf 14698111115) (lf 7822194198753371848744) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 12819300460) (lf 565315) (lf 565315)) (node (lf 1974385) (lf 93463052156970) (lf 1974385) (lf 1974385)) (lf 3359103)) (node (node (lf 125905692598437) (lf 1135001672419442732) (lf 125905692598437) (lf 125905692598437)) (node (lf 133605361361107) (lf 747672308155727880) (lf 133605361361107) (lf 133605361361107)) (node (lf 2007225) (lf 1098981675117740082) (lf 2007225) (lf 2007225)) (lf 92369916264488)))) (node (node (node (node (lf 1138821) (lf 1080958479508570156) (lf 1138821) (lf 1138821)) (node (lf 100616656707719) (lf 8855256906177794457646) (lf 100616656707719) (lf 100616656707719)) (node (lf 12544308438262509879364) (lf 9002812823478508863496) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2072701) (lf 120958627840068) (lf 2072701) (lf 2072701))) (node (node (lf 1138699) (lf 774698305577123856) (lf 1138699) (lf 1138699)) (node (lf 12684992677) (lf 860285394489851912) (lf 12684992677) (lf 12684992677)) (node (lf 778331) (lf 891816090245054484) (lf 778331) (lf 778331)) (lf 3424537)) (node (node (lf 7748434236364146507923) (lf 6346436651858344083484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 891817740988891178) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 108807456308923179341512744) (lf 891802890871013412) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342675)) (node (node (lf 14832607389) (lf 819747497601056808) (lf 14832607389) (lf 14832607389)) (node (lf 57729259987013) (lf 12818677828) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443662515) (lf 101167015542832) (lf 16443662515) (lf 16443662515)) (lf 981891930814890000))) (node (node (node (lf 2483101701) (lf 116559171977268) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 954863182198259764) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430134423) (lf 74774039003144) (lf 14430134423) (lf 14430134423)) (node (lf 1139548161054572732) (lf 127555697737832) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11611119755) (lf 79171280240656) (lf 11611119755) (lf 11611119755)) (node (lf 3288719405) (lf 105013292957716) (lf 3288719405) (lf 3288719405)) (node (lf 1925349) (lf 8560199058696801173524) (lf 1925349) (lf 1925349)) (lf 3227941)) (node (node (lf 5838675991) (lf 8855220867485170778140) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 127556167467056) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040943819) (lf 1044926379994775590) (lf 16040943819) (lf 16040943819)) (lf 3162467)) (node (node (lf 1564823) (lf 783720896652492844) (lf 1564823) (lf 1564823)) (node (lf 7315480645) (lf 1098993770618060882) (lf 7315480645) (lf 7315480645)) (node (lf 16980549861) (lf 127555966140464) (lf 16980549861) (lf 16980549861)) (lf 113262784528408))) (node (node (node (lf 9597689991) (lf 119859854393416) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 963870381587365942) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 9224371956933029675162) (lf 9002749779680795328532) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 120958896406620) (lf 2023663) (lf 2023663))) (node (node (lf 9731956871) (lf 1080956277062172696) (lf 9731956871) (lf 9731956871)) (node (lf 91882494582086001678942224) (lf 860278799299035172) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 7852597349) (lf 828755800930730020) (lf 7852597349) (lf 7852597349)) (lf 3244337)) (node (node (lf 3959660571) (lf 981870487116922908) (lf 3959660571) (lf 3959660571)) (node (lf 1135011022429847708) (lf 12819333304) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7584210991) (lf 1044926379994939430) (lf 7584210991) (lf 7584210991)) (lf 3539313)) (node (node (lf 352291) (lf 1135001672419278892) (lf 352291) (lf 352291)) (node (lf 1687696) (lf 9002677715489687502856) (lf 1687696) (lf 1687696)) (node (lf 16577650871) (lf 1098993765584617520) (lf 16577650871) (lf 16577650871)) (lf 783718705078321192))) (node (node (node (lf 40133852274697) (lf 131954482479200) (lf 40133852274697) (lf 40133852274697)) (node (lf 96218878664843) (lf 1080977167783559246) (lf 96218878664843) (lf 96218878664843)) (node (lf 6510321693) (lf 846774596413046804) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 1044956066809086020) (lf 3187075) (lf 3187075))) (node (node (lf 1319057) (lf 981880382318559256) (lf 1319057) (lf 1319057)) (node (lf 64324987412517) (lf 1098983323445657636) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449927719) (lf 801730898189238308) (lf 7449927719) (lf 7449927719)) (lf 3195205)) (node (node (lf 1279039888305635348) (lf 8855211866882985787432) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1630403) (lf 12819333188) (lf 1630403) (lf 1630403)) (node (lf 70926084153393) (lf 846774597889441834) (lf 70926084153393) (lf 70926084153393)) (lf 13086818339)) (node (node (lf 1026915284316102818) (lf 8043735273822407524396) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8929206034056162730178) (lf 765686706665242632) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1908921) (lf 9002920932959310135346) (lf 1908921) (lf 1908921)) (lf 1134999476013858856)))) (node (node (node (node (lf 1138823) (lf 107214061076526) (lf 1138823) (lf 1138823)) (node (lf 6715398561535624495238) (lf 954858784151896110) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14295916693) (lf 945857085945036808) (lf 14295916693) (lf 14295916693)) (node (lf 14020102025499227553884) (lf 909835988728627270) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5033517067) (lf 8855211853688846254096) (lf 5033517067) (lf 5033517067)) (node (lf 25841409253391) (lf 105012487815176) (lf 25841409253391) (lf 25841409253391)) (node (lf 1827031) (lf 103364026007572) (lf 1827031) (lf 1827031)) (lf 3277083)) (node (node (lf 29138736029701) (lf 8043537106642709839900) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416639145) (lf 1044940128319766570) (lf 12416639145) (lf 12416639145)) (node (lf 16175145191) (lf 1098968476817063972) (lf 16175145191) (lf 16175145191)) (lf 3424599)) (node (node (lf 270351) (lf 1080956277062434856) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 945864786217418822) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 12617973808) (lf 16846315699) (lf 16846315699)) (lf 1080971122617221136))) (node (node (node (lf 4630814725) (lf 131954482479156) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331929608) (lf 6443040820) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1753300) (lf 891787500258377736) (lf 1753300) (lf 1753300)) (node (lf 1056879) (lf 127555966140484) (lf 1056879) (lf 1056879))) (node (node (lf 11611119749) (lf 756690501989793816) (lf 11611119749) (lf 11611119749)) (node (lf 26941189333009) (lf 122607895740436) (lf 26941189333009) (lf 26941189333009)) (node (lf 1925351) (lf 9002956945263654748180) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 12282159239) (lf 85768349843484) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 122607895986226) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15772246187) (lf 9002812839971183280166) (lf 15772246187) (lf 15772246187)) (lf 3342691)) (node (node (lf 2214830105) (lf 7822203208151649861676) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 1098999268176199772) (lf 1695823) (lf 1695823)) (node (lf 1135041812513980628) (lf 111055641018416) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 131954482479128))) (node (node (node (lf 11208351879) (lf 138549404860488) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 927843784262795322) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53332555817045) (lf 846770198366470164) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958079) (lf 909835981346619460) (lf 1958079) (lf 1958079))) (node (node (lf 13892706443) (lf 927836086473162776) (lf 13892706443) (lf 13892706443)) (node (lf 63225878470707) (lf 1004400584444756004) (lf 63225878470707) (lf 63225878470707)) (node (lf 7315693637) (lf 801730896981262372) (lf 7315693637) (lf 7315693637)) (lf 3424567)) (node (node (lf 85232590957988797898440714) (lf 1134992876326617116) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564855) (lf 108864470450246) (lf 1564855) (lf 1564855)) (node (lf 16175194319) (lf 9002920926362240368678) (lf 16175194319) (lf 16175194319)) (lf 3342709)) (node (node (lf 1400995) (lf 8855256905078282829868) (lf 1400995) (lf 1400995)) (node (lf 1966224) (lf 6567779555349635563528) (lf 1966224) (lf 1966224)) (node (lf 2023657) (lf 127550597431344) (lf 2023657) (lf 2023657)) (lf 878301994170105896))) (node (node (node (lf 79791760605864921497911300) (lf 79169669234704) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6862972516324592599178) (lf 9298239993616737894484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 68725718556701) (lf 8560090972305744085012) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326211) (lf 134148204101700) (lf 3326211) (lf 3326211))) (node (node (lf 3422724115) (lf 116553870114840) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 122607895887910) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577798375) (lf 103366442385444) (lf 16577798375) (lf 16577798375)) (lf 3211591)) (node (node (lf 1279072873654468628) (lf 6862972514117985091624) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681115941660810297348) (lf 120959098388572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13577380161132323209264) (lf 103365502074922) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 756694357259911184)) (node (node (lf 1368103) (lf 963864884700430380) (lf 1368103) (lf 1368103)) (node (lf 8929206034056095482002) (lf 8560054936911655288840) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 9003056040948131495986) (lf 8389615675) (lf 8389615675)) (lf 819749701120606252)))) (node (node (node (node (lf 1204363) (lf 981880387217866798) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 954858784957300782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16443482325) (lf 103363220373512) (lf 16443482325) (lf 16443482325)) (node (lf 139105067049149) (lf 1098987173078532166) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1663115) (lf 6862972500923845558288) (lf 1663115) (lf 1663115)) (node (lf 96218744414351) (lf 990896930509520904) (lf 96218744414351) (lf 96218744414351)) (node (lf 12987084341976450695200) (lf 945837291111743508) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3522845)) (node (node (lf 83418980840616371454885892) (lf 6420241642551826022428) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 67623924949035) (lf 12819300400) (lf 67623924949035) (lf 67623924949035)) (node (lf 132506789388457) (lf 8560199067492894195748) (lf 132506789388457) (lf 132506789388457)) (lf 3318163)) (node (node (lf 1319067) (lf 9298113868637915480104) (lf 1319067) (lf 1319067)) (node (lf 7181393995) (lf 990902981514461258) (lf 7181393995) (lf 7181393995)) (node (lf 68727329415221) (lf 120958627840048) (lf 68727329415221) (lf 68727329415221)) (lf 107213658325016))) (node (node (node (lf 1220741) (lf 1135007172595253302) (lf 1220741) (lf 1220741)) (node (lf 128104447402149) (lf 1135023662652096564) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510733439131) (lf 9003056017858387312648) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 1044943977818423366) (lf 2105591) (lf 2105591))) (node (node (lf 94568470151306) (lf 85768349646872) (lf 94568470151306) (lf 94568470151306)) (node (lf 62125695688721) (lf 891817739512496148) (lf 62125695688721) (lf 62125695688721)) (node (lf 1990891) (lf 9003056024455457079316) (lf 1990891) (lf 1990891)) (lf 3424553)) (node (node (lf 13745439023113) (lf 954848888547246108) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 891817741525762098) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389533805) (lf 1044936279760633894) (lf 8389533805) (lf 8389533805)) (lf 3342697)) (node (node (lf 270361) (lf 819749693805723692) (lf 270361) (lf 270361)) (node (lf 16040714443) (lf 6051198663690790535176) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 7248314416) (lf 7986667575) (lf 7986667575)) (lf 107212853280796))) (node (node (node (lf 13356032135) (lf 116554675683363) (lf 13356032135) (lf 13356032135)) (node (lf 32438613270539) (lf 954876376337989704) (lf 32438613270539) (lf 32438613270539)) (node (lf 6241869909) (lf 103364025516052) (lf 6241869909) (lf 6241869909)) (node (lf 1056893) (lf 108858899480644) (lf 1056893) (lf 1056893))) (node (node (lf 7600842263877932630150) (lf 1080958476085461016) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 122608164306980) (lf 133603213631667) (lf 133603213631667)) (node (lf 6778560549) (lf 891802890870849572) (lf 6778560549) (lf 6778560549)) (lf 3375425)) (node (node (lf 14698127515) (lf 6715389554328785485864) (lf 14698127515) (lf 14698127515)) (node (lf 21475885088) (lf 115461540216914) (lf 21475885088) (lf 21475885088)) (node (lf 16040911055) (lf 9003056034351061729318) (lf 16040911055) (lf 16040911055)) (lf 3219847)) (node (node (lf 88255274378863047984037892) (lf 954857684640268332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102158438002440724053245970) (lf 7305649318299359805448) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2105589) (lf 101167016017970) (lf 2105589) (lf 2105589)) (lf 927848736896958504))) (node (node (node (lf 92918464454791) (lf 6862945479326081286160) (lf 92918464454791) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 105014367084580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 139103053766813) (lf 891813891221798932) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326217) (lf 9003056051943247773766) (lf 3326217) (lf 3326217))) (node (node (lf 10403094675) (lf 116553870278680) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759362191382) (lf 990896932522786854) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 16040911015) (lf 1098979475154960420) (lf 16040911015) (lf 16040911015)) (lf 3359055)) (node (node (lf 14832345243) (lf 783718700582027304) (lf 14832345243) (lf 14832345243)) (node (lf 98531217785703672605851654) (lf 134155385405556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140753663541480) (lf 103365502402602) (lf 140753663541480) (lf 140753663541480)) (lf 783715955024183312)) (node (node (lf 30239724199943) (lf 1080958476085887020) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132995624981) (lf 103363220209672) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599003) (lf 111063292379210) (lf 16980599003) (lf 16980599003)) (lf 927836092177694764))))))
set_option maxRecDepth 524288 in
private def p23258 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d8238dc7630e351c463b187108dfb1d8c37e46db8ec61b6a397c7690e5d19d63b486748e331da438c47158ed21c5237fc7690dfd1b663b486d88dab1da436a41578e8e055a399c7470ea51b3e3ac86ce8d4f1d7435344918eba1242385c75d0e1518ee3b6863a8e631dac31d472f8ece18ea255c73309551aa639884aa8d4f1cbc25546a58e6e12aa350c73509550676353819c8d2f1aa40ce46778d4a067233ac6a10339055e34b8156801719dc00546738cea002a336c67300151246336800a8853124421443bb89260eea1f0c36d07c11276246849c8937123424d4f81838e3d9a7aec3551eb904a624a81289ea708f47a94f4d8c923d327aac1d71ea93d161aa8f449e4b074c7924f2783a63c9a77cc6651df109ae296826a9e1b0dc47864eff86e23bfa768c0551da13b0e0ec8ec28247074c0914f0786e23c1a773c3691dcd07be1ac81ee9d4311fc75042a786b20a9a156c359055907ce0e981f283db074c0f643c989320f2213bc1d704ed09ee0eb827a84f3075c13c444b892a112a1d3c371074d0e961b883a49d37076474d430f86ae0c3a189c35706250c561ab831487df0dcc1f7433f86aa0cfa19cc35506710cde1aa8336843b075410e421983aa086210fc1d5043d09f60eb827c85c7076417142e783b20b9a1fbc37307ed0fc61b983f0842f075410b438b86de0e2a219c49708650c361ab830c86230d5c18842eb83b20baa172c1d905c90ba60ec82e884ff075c13f438d86de0e321c4c36f07110e161b78384870f0dbc1c343a986e20ea21d5c37107550fd61b983f488a71254229444f892a113a226c4950899114624a84509d330dc474c4f6d86de3db27a4c3731e913ce60eb8f389eff13947894eed83b23bb2764c3571d913df60a18f7b8e4a1a3e3ad868e8d471a8c0ce46bf8eb61afa36bc75b0dad3de602b81b49eef15642bf4f75842e086400684ad03e53dce2d383770de21d527b8c42101193dbe34387549edb017c282838c9ed7036406a802886ef0d9c1bb4f698976007410d4f67891a199424e4f6586b203440f74f63895a030a7b0c1b9029e05ca7afc40d1cd310147344167881a101473540cd82ce03340da469f8dd61a7a77ec1c71df93d763008338894312342504e898aaa154c2644e71997639c42018e889eb718fc32386269eb319a43144dcf9b8231ac2018dce9eaf19a47788f4709913bf624686651df93d561b8853709910cee1aa833a9ea700f47a8c05301051b1e36e86c69e9f005400e80829e973d1c7a54f4d8c8218b27a5c05304393d2624a849707dd3d1e28184ff0cb10b6e0e882da9e8b180419d4ef18cd23bc21f9c37307e53d0e27580490a2201e47a0c73d0cfb1c7c33e4f3f86de13e41c44f3d83aa13ec10c433d86aa0cf279dc3550c020cf279cc537015209f2155c359055507d60e984e503e93cde26885109e6b0a9c799c5610aba1322798c39509a20dda797c04302413cb632d86149e570d542c5858f067109ae0e7809704d53ca60e9828f1e491bc638f86f08d0f1c7c3434f27808207b2792c04103e93c8e37986898dba1a22790c4b70972183278fc4af0962183274ec5051d393c7632f835e893f1234330849e9e3700143554f1983e2199c32c45eb8bb217ac32c4f17812e09a2368c75d0da13c562a1853f14013c4e0e9804303e519ee33d86ee9e230a2c787c04101853c3604f83a69e17125c752802902b206d2364c7690d9105c60b88f098e461a6e3b1869a83e317f42fd84c88187074c0f840bf817e003c061421b83aa086a783c09f07513a760ea8e9c9e0b14cc1d483a50042180c2644f038bfe11fc3164f0182a210ea15cc54f057215da77fc09f07553bf677c849f1df71b9c394c72b0e513be60e383629def00fc36080289deb17e40aa83209de70d543048ef18aa61962777c49506aa182c32c4eed8b3204341734eeb85e2103407b811e9dd3134c0f04ee789e601341c04ee5844a3b8e0ef875f80ee1ab433dc75f0cf53b8607680869dbf03b405d4edd8e72144276dc6010cb13b660c780c09daf19a43134ed58466077a769c2310506077a768c4b3095a0e22767c613081616a2766c0b902f6060c0da4ecb865206d23a1c7590e8503ae0c280eb01713b262e7813b06213b1e2b383d09d8b03b40424ec38b2e182c1744ec1880a03e408f4ebf89ba0bcc0f14ebd8ba2177432c41ef8ab20aaa094c5ff089d048e27181ee811b04a4008812281170234006808a9d77175c2f486589d6f0dc475b4eb98d82048275bc53701520ea275ace0504763522360c0ff01fa06d235bc6c10d6d0aa61ac82a88c6312642b183c88c5f18bc31e86309b6f36ec1d88db69d67138c2728e748df31c7c37c46fb876239ba37ac75d0df519be33786f49d631bd4360c75d0e7100163ae86c080070014001852b04d13abe1d88dba8e7713ac1bf46718ce21cea37bc6710ded1b0e2718e72854b0d6415246b98d721d7c3614ead8eba1ada362c7590d893aae0e981f49d53040c20b81269d4f1c9c341c74b0d053a9609a813900513a8e09b813300513a862ff815f089d3a7e06382bb01c93a7602f821c9d370404173408180fe02040144e9982b6057c1d541df8396077a74bc1d509720b7c10f4e9599b60bbc6c8489f859a227a749ccf71bb60bbc7034e9180ae016c0da4e8f807e049a746c1c706bd) (q (ReplayFast.packedGroup 6 0x15ac2a44aff86aa0d5c57cc10d0b320baa57ac35506b2416a567c18906912a2657c8a89159e2bd432683550c8a0a3c794834909ca2bf60c7862695f70aec5044af595122b3c1aa828f06952bce2c782e48847108c0c5808c955714dc13f4a89a0962bcc5448af505de179c5814a8995ea17bc57a904b15e6411c1108b0109a62bec01b87470d661ac4378873315fe0e5454485e7160616142d3840d07f210045558afd0076414257fc37707f2179c581840d080e2aac57f808d031a2be282ec18b1d1d416e04e8276a0b30e4c27580490701415e1c784eb1e6d4156215905389f20e2a828c1030249412e823822106aa0d5c1728eed2016163c57e8aab16061014179803309ba078435887332095413e1aa835705ca0b8c258801103e541362c285a6a0970d541ab82e50b02163c2d38b02a09319141ab8653063217c2823c35706322bd2822c03d208713940f9504186ae0d640298216a07f17dc39746858cc6070c16686849f873f0c0ef43ed89720e241f6503d83ae075415343ed87da10ca7f0c66b0a4615fa2cbc5971fc140ee15482ab04e208342644fe581963f9281cc63f0c9e15fa81bc1690c16113a30ac65d0c2905360a681748643053c2fb8320a06b071425050338b7e04c417f50319a1630a41178db08d3f06dc23c869e9b8b37141c88dbca05f375c61e822f1a413cc67988618a05740ac816d02d19f608bc6d0502d846a08cc66c502b97fa306c1188bd89def02740eb8ef6a05302740604f15a0523c544ff50299e2a151c53e5027827610ca812c10b020e06d24a9c46d08de11644a948c388da11bc461502387920f324a5c46d08de119c4a55021801e005c0444f7b83823dea80fc00d002e030280ec1bf1e39406e1aa815d03693fc60ae833c9fdf01bc7f84e979d2e3fba802c13120093e3e191901106c117e612e85f902aa3e3c19190118db61b827f5c3451fd53d160ae8f449d4f3a9c0724163a022058c17150078ac6401a80cc06f028d4046776901105c9405e29a827ca02b044c0db81729faf06ec7eb501385de302a808c597089d3b0e3238ec30621403e01d80848e0b1c14393500d85a63bd2805c10105c5185624e8f310c2940261fb8424889b0dcc1b8844ca00f037415550058b7e0bf2801c01902413f262d0811b19751c0e7e487028e131a5c384469f829e17dc34f81748cef1a3c33b50018ce21aa27ffc1f91a4d3d2e06e8f4a9ffb1b040924fe386aa3f8a7fdc05d086214041c54ff9895e09ea071c0e307713fde1b08ff582ea3fce34e86e69fa73f0c1bb4f0b81623c2a0adc25b1fa505660ac815b00513fc609681469fdf0c241734fed8e361c027f5c15d1e753fa612e8d649fcf0e647f2c55107713f8e302833b1fc3164c32c4fdf8ce21ab27eec05501093f6e34d86e11e391a060a7817481c71a040714fd98d061b941b14fd788e2197424e4fd58c920cf27e9c14f0bee0c8a746ce8d09413f460e3866509413f3e3328e8c9f9b070c16186849f97082418981ad03dd3f2638b84289ef712847bd81469f8f0a94155855d04f93f160ba869b0e463d9a7e1c6b50de53a9e75384a0887717e41cc843a9f831a6c370835e9f7f0d7c34981469f7b3a8c1894fbb81960eea7dcc60b08a53ede05980ad00513ed6229845107ca122a7d9c37b0b7e04c42144fb18576031c3424faf807e02ea342c3610d0a038a170c60502c20b8419f4f9d8a9e0af47ce4fad81a209b41544f9d9f3a3eae3a785748ecb1a6c351469f8c2e1a7c3b24fa982aa17e41914f87837611bc7c34fa780a6086a7d2c4fb04353e8e09781469f43057c228471d8a0a0e2a34ac1690c1611422bcc6950e3915ce2bc86370ae5126e236849a9f3f06ec24e4f9d83723e6e33183608d0b1a143734f99838e3e5e33283611f2b1b9c39484a09f27125c1f28ea09f2303441544f8f8cca0d827c6c0d11ead3e2e77d849c9f1318cc24e4f878cca12747c2c72d0dd20d7a2bbc7370aed3c26784849c8e9f1ba43a74f83807a3c023a6c74d09411a4e34986e69ee73bc40434e8d8e5a1ba4746474d8e521d32340c6ff0d013d7e068826d1eaf15641544f4b8ac60aa27a1c55105393cd61478f269e631cd43914f17845a3392782c6f10d413c0627181f29de3013c02881b49dd719cc3504731833a1cc2041c01701053ba626d8f7289571ccc2554ee5807a07b2770ccdd09b633a2769c40118c13b3e06a82a49d9b15641534ebf821a16641744e9f8d1e051a3b6c1d51ead1dae01f8ecc8ed30d6479a476787263d0a3b1c1d51e951d860178ee48ebb1354767475b88163d7a066c49501991d660188f308ea717f4778474b8a5a3c5a247c48f1e011cee1b4873a8e9300cc75f474783963ba2075c03901d51cae1b88f048e3f00d4775470780723b821d0c4d31da5099e0e7826684d3073c134436b86d60e82375c1c31d3d0e061b48380840b07341024207839a081a101c1cd040507860e581e083c7072c0f142dd83a20b721efc36d07bd0dfe1b4837e87c70db41f1443b891e10ea1dcc49307711a5e37586968dd31bac37446958dd61a520cec72b03391a76395869c8dbb1cac38346858e561a12349c72b0d25002e36e800a8d6b1b7435a467f8dba19fa369c6dd0da519ce38f86728e1b1c7c38647378e961d22382c74b0e091c4e3ad87128e2f1d6c38b47358ec6) (ReplayFast.packedGroup 6 0x14e403c8aeb05de2d1a03cd0810b3a419c03c8ae315da2b542c28b99150e2b3c110904880f34204833835706b20bbc01b8b3f16920e3c03c82170442420c0ef8289163914e657082ef16790da6833836917022e345708b8f09d62c9c54b8393046600bc83581e086d3038c8338aa10b0a2a6c2b48ae3173614e411983688a73419c5cd83af0d5214e4295907f161d15a654d86f915da2a7c01b838f09d616140e88367009208cc76e85690cde1a9c1bb837f080e10041db839b17662eb45d2843d20c51be654d838f09d616140e8836706aa0d5c1ac8b9517322a1c0248acf0442085c10c8017096e09fc568852b075e1a8457286f916560ea2567c4eb03a20d9c1d78ae520fe2b442958acf0d412e66820824115b12e562c2835506ae0d645ca82210466085c10c90410d52005c25b852b04fe2a2a550c0e320ce2ea45cc8aeb17722d1c01b8aff173a2eac110840103c21acc378837707220ecc1d78b7915422ec45d1803901da027c0c780ba97530d9c833905715c62cfc5cd81cb006e2bfc5ce8b970442160c20081e10d561acc35886f10e661d642d48ba90a7a1a9a82bc38f20d22bfc5ce822120ae2bb45d68037080241b67e981e0a0af2e741108aff071e13ac1b3835506ae0d645ca8ae70b06100482b821f096e12e4175801f020209fc5538ad1006a073c2958f0506ed415e1c7836706aa0d5c1ac8045002e006402982eb150e12fc3ac827f0dda2b440e79070973b0d541ab8359042e086400c906c972b00dc0f086ad0ce2415a071c0e3172a41cc5ce506b8d5a19c4287856b164941a6833835706b22cf459f8ad5169200dc03c82170442420c3a34b9da0ce0d541ab8359173a41dc8408ad5169200dc83584b700f2085c110908303be0a041439068a107088427586ad0ce2143c2b58b1c80f341ac25b803706aa0d6400b805304fe2a3c583823300f20a1c0ef506b806e0d541ab83590432087c110801700a62a3c03c81df05020a1c835508186aa0d5c1ac907d85ca0b8c25c907b8032087a5cec35506ae2e7283bc35506ae41da839c35506ae41cc83bcb9315e62cf283ac27f052141ce833835506ae0e3c5cecb3f15e62e725cac35506ae2eec5798b4681c7038c5c68a9b95362e545504ec7813a09fa5cad06717320e440248aeb006e2ee41ab8359165e08bc14481df0d561acc337867d00ee03841d983af17622e8c04f907f172a087c00680bd0176063c1484b95896e13a47838b2b876e0dfa54dc6570c8a15fc20cc0ed07ad038e071841915362a5c593d04104822d4a54dca9b153f2a8c820824116cd2a6e1d7853920fe2a6c2958a8b208209045844a9b875e14e435485810b0e2a7a29cc0371752419c54d8b950a7241041c7822120f52a7e1ab8359164e088410b82192082005c25b8a9d075610f41d98a9e964f41fc01b906706ae0d645938a9915162a741c7828703be1acc378837707660fe47638a9e964f00dc5d4835706b2014c10f84b7164e077c35686710a1a15ac59583b316062cb237bcb57163e0e3c83c46a9875e00dc1b38ba903a20d5435486a50dee1ad4839822103be0a0414385391e722c241208a8aa0e7419c1ab8359042e08648208045002e12dc54c8a9b07520e3c1db873a9753419c1ab835909d213ac10f8053153114e632683550cae0d5c1ac8281164e12dc29c821f002e09da593c35506b20a04144828704f22c1220cc0e320ce0d5c1ac8ae1150e2b8c5778aed071e410402984eb04422b4c10f856b0972143c39c8419075e2b9220cc36703a241fc568852b08321a9a071c1d120ce0d541ab835901c60884119821704322b845718aef15da011400b84b7097213a41b3839504fe2b4429583af15ca0ea41db873b0dee106435440e3a0ce2ea40718b8115c62e6c1b4c369075e2e521b4c395006e419c83f8b0f050e077c35686710a2a15ac59340e381c62b8457683af15ca13ac1b481d120fe2b442958acf0d42160420cc58715ce0d5c1ac83b315d21064763c43d013e0fd41d58019096e087a567d07f15a214ac275839300920da40e886f90e760edc1d9906315d210f457385870d4e1ce482b407980620ebc03c40e389d60e4c02490670cae06cc01780e3171e2b3c83b86b30d5a2c3433e867120fe01dc28783c901c23b1a567c3550e8e077c1768281157a2b3c5b7456989d60e4c2b440e389d60e4c1b480e30eb215a683986ee81c700bc1c9804906aa0fe483e9075075e01e43a381df05da0a041438aad159e2c2a03cc4eb0726012435586b30d5a19bc33e86710e7601e403b850f037a03242b5856901c541d601784eb072641d41aa874703be0bb41408ac9159e2dea76ec4eb07263b7283ec4eb06d207441aa835706b241f457a809d050209fc0ef8527096e12fc355821f0cde1a9c00c83810b0e109c1f98baca0ff0d541ac8aaaa0fb0ebc04e835506b209fc13b8537050241ee0ef86ad165219c483cc56b0a1d2ea61aa835917262e745778bbd006e0e5483b8b1b075e2ea4555c09f155541de275828703be41d635690738ce21442838c4eb06d219bc353873b0a5a14ac1db83a9174941be24886ab03c141b625c82eaa0d709dc583506984f22c1a833c35706b24196282805f043d418e1ab8359074a0e9c830c4b7002e087a82fc08520a3005c05d504b85220302823c3bd1d6d2c0e21e8efe9603))) (q (ReplayFast.packedGroup 6 0x12e1aa8189069a179c32686451ee2189a005c64d06aa19140058aa7007e0624081834d024e107420d86268017099416d8755069e2bbc2c282f10016012a1a7c355069d0e860c783b315d10b6e1aa868705b62bbc1a7c34f069a0e7e0c786f6869f189437b42db86aa0bc438f800b02da0d22025c4db06aa16a4307834f031e2ba43ae8aec8017161426d803506ce29fc03c81cd05020a345768ad115a614ac14a81530eba2ba400586a509e60ebc5718ae5077a027c21e83a6801703dc03c86890d8e1b4c005811f023a099c16d814f036e04b402541538a5600d407b836700f21d443aa8757000a1b44343800b04d2099c16d811f023a054c09681b70766012e33a869902e9002e0e680910096002a132c39f15ce0fe41aa826515d2063c1a6862515de103455381031d1d0e7e20085e715dd09962048aa7007e062475440f3873e2bac1328aff15ce2b841aa835705c6402c17280f3154e160425f858f15de2b742d2834d031e0e84574861315d916965778ae715c22a9c30783a08af32bf41a443a188062bb41d087550b490e86201870d07c210e41d78eff15c909965758aff00f207341aa835706b2099454e83a105c60b94827801f0b0212fc13f8aa30af22b2c5d78b1b06ce100c2958b6b048e0924552875917752a8e1aa835705ca12c41328aa31e522ae2551c35506ae0b8c17284b1097e0d6400f827f0b02413c1d08aeb15463ca45b74aa39e5210341b38079039a2d3c5858247049214ac54a8b790eb31d642768f0487432a745de8265171e2b2420683a116cd1bb61458af487430d9c03c835506ae0b9482784bf0442091c12483a115462ee45988b19008e1d6427682950dda2bce756820695d72bac26d84d5171d2bae1aa83570af2135c5798bbc873f0b441cf84df09ba41da567c01701792a8601c905e9537004400f80ba95170d541a580b506990e7e5458265073e2a6c550803715fe0d541ab8aeb16be2b3c5798b6a95d700dc57f8a9d0bde2eac5dd8acf85e62a640f04aa1958e17bc55a4a9d86aa0d5c5794a9b80f2088c110835706322c7a545c26515fe0b4403c8b87157a00cc5458579153207841118b249533160c20285a78d621ccc2d34a8b85e641da2bcc2d120ed09961aa83572015080610082650d4d0e861aa83591d8d0e7e1aa835720162a6457f835506ae0e7c56183a1080215e21d0c36700f213b411383a1150a0e543ac86ef0ce23cda2bccaf315950e861aa835705c6006401c8ec4873f2a6401b836700f213b41138aff039a0e843a386ab0d661ac434386f10e662a2c206875906ee0e3c1cf8a9d172e0f7e01c80ed1fb90e7e38580f90b063b0408e86a707be0f842d481b7025e0e7c2fa8463091e15e40a34a8b806e01e411387470d661bc43438a9b15160d541ab8359013a09fc25f82e495170d9c57f835506ae2c4c58d80f90806163c08f875905d605b45458011003e3b7a54dc03700f2089c3a3807909da0d541ab8a9b05c92a7e0768aa4953716042c78a9a87432a6401b807909da0d541ab835905e60b8c172801f0b0212fc2c7827f16362a6c1d08b3295370d9c03c81cd0d561a9c2958bbc95330b441aa83571532402c83b82f315792a6657f8b8706da01e42768227039a0d541ab835905c6402c172801f157a160425f803304fe1d1c58686ab0d4e14ac5c74a89852a2c92543c289050e2c1239fc0771e82143a2fcc2af0bf11be639c850e818713ac28740799512030c03c46f795d20ecc576467b897e09fa20bc67b06ed0b66210812683a300c41bb867b00ed030e1ab835909f6087c00b8045001a3cf41108243048a08fc8338ad9163e2d4c5488b5709be00dc1c880c303be1acc33e86f100ee0ddc07080bb0bc62dac2068407156a062c5b140c385020a0c54f8b0880f32a24833835706b201e437c8a871536030c1408a99044208ec5a98a9116ae42041b3873f09d6012459a81d10dee19bc1c0842705b2149c25b84bf0d4e087c2c2858700322dac5af8369882a0fca16cd06716ae2a44024866f0702109c0e88b5300620d9c1ab8359082e2dac16c808f002e124410f80fb09722d7c1b480f715690b665ab866f06fe0edc00281d106aa0d6413f8aa107522c243538b5b012e09ac16c8490882f419c5ab8a91009219bc1c081d116a600c41b38585159e2ad43538aa1084e0744548906716ae01245a9803106ce0d5c1ac808f002e007c10f84b9092203ec5af841707e51bde39c86f6959f16140e8836701ee10341bb86ed0cde1a9c248808f15430d541ac827f16ae2c241bf852d076e0ea45ad48ad86aa0d5c45488ad05a622aa54cc1d506ae0d647ba40c395362a1c54c823b16a62a6411d82210df2419c1ab83590e7e030c550803100822d5c024807701c202f400b821f095a3aaa54cc35706b2085c0068a9895431be45484a9986ae0d647b182188e7f0e3c1ca8a98818719fc39f9067159e2a840614acfa0ce0d5c1ac84ad04322a86110823b0def2d9c5ab84eb0ded030e1ab8359042e00340614a9b95362d9254fc35506ae0d6413c906104ed2a1e5438b8d09ae2ee254dc1d506ae0d6411d8f74950f13342688b8e8df308f4820407980f21be426984d115c11be65c684df15d501e603c8a888d530aec4ad456986ae0c6229cc22106310da6081841d07e5038e0068019024901e607183692102) (q (ReplayFast.packedGroup 6 0x11c28886b7040d274e0c481208ecf027413d4761892a1084242475d89a200c43b3475985ce0cfa3abc1430d260d7a20dd0010a19105620a841a823b0a5408e4755808e1d823a8c10102411c762768047045a081a387c4d31da91c3626981de8e131c241dc46f789a20e541198510807700ec12086d380a60222093c4df024d1b4627286cf807a3aaa363c0ed079d1ace32a8643093215fc1e646a5851e14b2344c18f0c51161e20f85868d0f12e417345a794ee0af451145a5867e0d322c3c495090516062c782e88aef183c243452d89ca3c920facf6f0b51010e02181f48a4f125424c8f0c891312241b144e98cc60d72244c5770dc9113e07083d4883716347a443f18c1605a419e43ef83aa074c12843a180be1c721cfc6691db50da6812836886ff08d483c434f809a081a16ed037089e057c1a642db85b60bbc1788bbe85b72f041798bd685af14dc1d542d5859e19ac32c42cf8b8a10da132c4eb072601241bf426386020872130c4eb0726144212fc30105cd07fe29f8a6483fb072c387870b0d6a1d443a485470b5107ee05380a9067905362e79026827f005c1d44127806e078a08ec207059e1b3c35d4103803e030207dc22303bd012e00580f30206049c08e813f1672012c1768ab880972ce426f803707f22ae402580f70d561acc3858687023e0fe420a841f16ea03ec5bb413f83fe2ce41fc8b7d0b0a137c01b85a7009503ee23180fa823b002c093810301e6054c26f803707f207f40ff811d15622ab45648acb050e098a08ec1fd03fe054c26f803706ce0fe403c81cd04be03dc1308b1b15062ef414381e30d561acc343811f023a05b40db83b303f6011c09f84910122024c3b2814c84c3137c01b826104ca098e13181e284cb054c20d8b1884c3054c26f803704c62a1c0f1425f83fe137c03c81cd160e2d245a582870e922a645a183b308262d120ffc3a115620bcc5a541fd84ca07f40ff8ac905da2d220ffc25f05da0b6a0fec4df006e07fc359868704be07f407b82db1691097e56283b3159107fe1aa81e3050216c41a541fd87f20d5408f816d03fd049e08183f9001603cc1aa8b3d157a00cc17680f716de054c5868127171e0a1c0f186b30d0e047c0b681fd172607fe2d8834c83fb00cc0798b3d01ee0bb40a98b0d050e078c3598687023e04740db86b10e661aac36885850b521d740fe412789b22e3a081c127020607fc55e4201803e02f20ffc00b04022d4c0ff825f0bce2e4a12fc07902a62c340e6840508162e1c5c4818f04be0a043a48b8f164a1aac2958223000a3ab43a582691706001c581843d040e12fc1f784f308562e0212fc355069108060ff80f3167a0bb41ac8a0483ff054c5868a8900f1040e093800b01e6040c0ff8ab1081210345a28265169507fe08181ff0402097c2048407158e178c565425f820607fc100825f081a09845db85e3176109862068265177617bc5b5425f80f22b1413283a11596097c1118aae84bf100456184df006e01e40f082610d56129c27484f30dea2afc215838507160edc00c83f1087210f4560809706d5080603c822709da080412f8ac504c20994565426189be00dc1b38079039a1614177840103c22b0c35586a70a4e14b45818ac084bf101c56585e7156908061768409081a08040c78bb70bce2d8a100c079044e137c01b81e10d5e1d0c3558ead000a1ad41b3835504020d22102c1b91fed080603c84ed039a0a041008bbd166614ac14a86a504ce0b5c102420186aa09941a68bb3165a183c2958b0083ff054c5568409081a2c541328b1a8207054c0818aad02a62c1c17681ff06b228144e382af160907fe0a98b0705da137c01b828103c62c64358873307662c5482682011635054e1468af48207054c03c810315622d2c1798359163a0a5450241fb954a2a7c5504153820607fc1d0815302060e8426f803706ce07ec1a741fd85ba0c747ed817483f70a0c599415381ee137c01b836700f207341aa83590b0a098c3a481e10502054c0fd81fd03f2284412f82611dd5098e2c285a683ff0e8426f803706ce0e7c0ff8283155d07fe0a9807906aa0d644ed89b705aa098c0ff43a185de0bb4565410382060e8413283ad15890e8604b807906b20ebc5a482ed01ee0e840a98a0503ff137c01b8367039a07e40ff906e82a70d541ab83591492282c12e89d28207040c26f803706ce2d0456082ed174a0a1c1a7410382a62b245a484df006e0bb408181e308370a0c598410386ce040a1d0c4df006e0d9c1cfc281069d054e143839f15620e84355870b07662b140c78625091210e421e8ac301f703ec0a943a189be00dc03c81df044e2ad42f28ac6873f0a1c26f803706ce099416d82ed069f078c081c1030d550b6e1d98b4484cb0d540c78625069908060c786250915054e2c383e0824f002c0798b3916de2ae41b3803709be0bb402586ab16f6049c1d78b7320fe040c5854127957210345be840316ea16342048b7716f600dc26f8b3905da012c355866f00f20ebc5b98375087a3c341f783bd084e3b9c5b8410380f207341aa835706b228bc5198a0505ae0802025c07903c2088c590400b95ba03cc570835500160e7c1a4400b95aa2b640058ae70b0e09941aa8aed00962a9c08183a10699040e03c828d15a22b4c14a8aed09ae0a0453f860f069e2bbc17881530b51) (ReplayFast.packedGroup 6 0x2e2636b9032901b34844068be2964f01240e849e999fa15ac67d4811837e2c9a406c3931a3507ee0fd89fc8ae306fc4f441fb83f62042265c2cb1189106e327880c83f707ec20d8f270476132c2b8856e970723445c0c1bf170515c62b684af062e0af45c081bf06be27a437186c31d3d132e0fd841b0ae2132a5c1c9e913712d8e04e82a489973c9c11d856d095e2d8c5b984cb057a2e0646886bb15322e040dc88b9068a14fc4704b8193d22372265c23b04420c5c0df835f13d21b8c34786d70d86132c0a146c3825a2752265c11902262e0426582f113aa27c4802843513ed132e07084e309ca12bc26584ad0cae19547598d5f01ce011c0e883910d8639fa5c0c1c912492dd67be84a096e7234c0df89e913952dc62df8b6b86f610a25b1cb6316cf0b344394b63859a06fc4f4889496b70af4165895a9687071c4f44571883615ac4fe441b89c607ec20d8e2f0ae227f2361c3c30712159400b805d0d763b2c7e345718ade138c7938247187a08ec6ae804703d2139474586c304420c5c07084b1099612b42a580ef01ce15c45a18cbd081a0bc40e88df507220b9c73e801907860e225a1c6570caa062475c457191a6198c0df835f0ae21b92593c9e912d92c6e1c983951cbd106e20d89fd91be06fc4fe4a059f9e3e024fec9ff13d31994746491f9e8201da20dc41b1023193c27184e5101b19042f84759803e026c3ac456f8a7a158c1e9441b83f63c9c123823b0442139425784ad0c92190418b841b0aca14f4070856f0c4e063c7b882bd123e23444d78113179a329433c8c528adf12c425786570c920d2c1a9815d030a2a9c055827b168a0cfa29ec2bd059a221a20dc4e503f63c9c18b81e9047608842b784af0526158c20d853d0d76034454c809d06523b6407084e5096612bc324865515120d4c4f689d911c2061409681bf20362cd41af8ea508a21b8c4fc89fd0d1e1b5c2df8399028e0bfc33c8e668a7b1924320853d0c4e1d6e0c780be8a7b0b3444c441b8996139479382210476091c149841b0ac607a425984b1095e195c32486550c1e0d2c1a98189031e05740c283d501a202ac0da8b351d4a114429e8611a04a0fda29ec4250c2216844f7853d13d118464e384730eb632e229ec46107323a1220dce771ac231042768395140907ee0fd853d083633dc2718e028837106c27084e51a2612bc59a83af1a3d106e308841a8df3158c1e646c5859a0b2c43c461189c63c9c0f48611050a1b146be46118c92190431484e31ca61be450186110c26237c4ff901d037e3e2a37ccf27047607a415e82cd0a7e22644de86bb0d8b12bc3628a988a7b07ec29e46bb81a20a922b8c7370ae114f672884e31a1507ee0fd853d09ca33da2cfc2bb137514f632085070c9e17c20fdc507095e2d0c35d81fb050a14f437c8cd08a7b1aec5a181fb047607a43628285095e14f45ad83af153235e229eca991aed07ee0fd841b895e34041d78b351a0907ee2b5880d1022088425784cb0c921904272823b048e18a44e68a030a7a106c58d81fb099615ac408880d0c9219043148a030a7a106c5ad8b1a883738ec6a0859f09da106a58dc53d075e350c6118e4909da0e542cf900106fd1aee35d84e51a151be604e827b05422d0412946bb8d762d0c28384e703d21b141238221095e132c71c8eb518522a6458d84ed1afe0a5437c8b268d771aec5a14b5f813a02f235dc6bb1a152d5e15e891e8d8b12c425786490caa1b1404e827b018202f4151815d01de2d5a5adc4af095a0efc79c85651d9e0ea25abc33b20360c0c5a2c10505cd1b1619e8ff102ca030235dc1e9048e088471c8eb5185212bc35d8d7f013a09ec05e829301c219e235dc295164e19e435d80e10d8a1d2405e809f1c8d2d0e7938b430ad62d141158235095e12b46638bdb1f4e158c68083af1e0e34125a2c4af12de0a146808cd1075e2a640fd8d0496873c9c68546f98cf23ab416386f88cf300c41ca80470e3a19e403b4b4181da2cfe01c80bc83f719241df81fb075126b64b7854713592cd61df8f0696370e541c78b1b18512cae02a8388964f1c745618c29009a2c6e72083c31da1105615f850e86d310541b44b159e6640ea1bfc4cd06fd2c4e02d8e96961f06f47f74b098cc63e72580c1c31f612bfe23b8fc88ec741043b14a8788ba2a1a1cfc355073d2b1e0658fe68877055421d474b826e2b1a387c02f0e1d1d260e7874a8397072c3a44af7892a3a82577c2af056a1f2a576c34b15d70d4c0ae833e95d314ac13444f789ea13dc32c4ae7849e138c12b4ae5813a02641544ae3893a1c141dd4ad78cc214fc7988fd695ab007c00880ef030e02ea1f6c05d070d04d600c813507d92b4627e8388959301640da4ac7841e0c4a562c1c9019e06d2561c4ed040d2b0656082ef05da32aa560cc7305e637b255fcabf1bee0bcc63b4abf85de0bb465f4ab9872a0e446a94ab584963e0a558cf7f1e26138c8244aad8b2e0ba2553c49901a606d23d9c1bf02851ec63d887b309912a8e55183b3075e390a551ce35076238ca54fc55b09912a6604e827c951319043248626950f05440dd8174950706e43404a7f9f020b2c39686e91df1292617982f115ad28be2c7825e84d73c6c13546c789321b1a511c01905cd1b4e01e86d29423125c24c8b591eda2bda33ccead0cf1282e01b906c940b)))) (q (q (ReplayFast.packedGroup 6 0x155c2ac86490c82238446888d702e616d446e862708aa11ec24088db11722b1c1cc81bb0e021bfc38d87211f12123a0b9c14911b2248c46e414982920abc0fd83bb0aae1564324864102e616d4313845508f612040df8571143a289c496839902a205d434c869b0e321b84247863306bd05ce0fd83bb0b7e147c2ac86490c82193c2d786290c4e11540df8173143e17c450383170232283409687b30d161a3434786d50d361b8c6ae835f125a18d41a2888705f905ce1dd86490c8216bc6fa414983f60eec2df85570ab219243208b81029216d4313845508f6120436181bf0ae227ec4928ac702a21c044e5869b022605ca0a4c55702921b0e2b889ea8293155c28f8149037e1924320864f0926032c47189f106ea16bc2f889cb0c4e0c5c08c84550d861ecc345868d0dfe19d43888fe5158e052c208839707b327ec1ec845291c706fc33284a10e421bfc7f28397158e238c491c4671409238e32489ef1b0e3e1c4914149837e192432089e313ba19940a489df0b6a189c22a847b093a238c4f041498cca06fc324846709421c8439186ff0d362b1c7f289e1072e361c490811502911c4e050827a8b7f16fc157871291c71c145634713877616fc32486410b5e189c22a82b5140a25b22dfc1fb0ab21c4c2b885be8e2715645c043bb819a07ec2ab855907760abc0fd855913b10eee2a589bd13ce27b450081bf0cca128439287210e261bfc7dd837906f627e421a89cf13ea0464233837511c60eec20849d98ae228aa476c43b1fda2b1a474c453034a10ca472c1191229238e4fa8a01139e276423381190e070704096887a88a3032c098c13108a11a8e0978c348c331b6c35145bf855e0b044bf45a183ee0942066c0cd03f6155c2ac857b0b7e168451282af0cba190432788e711d2238c0e3854708da127439187030e6a239430c831711d9289615788f08b4316fc0fd857b019a155c2ac8571055e19043278a19143a281c32f8547203a1b8c37087170e6a168450f85b3086a17c45128317025e2dc450645a188e6168430c48ed8b3a17c22dfc0cd03f615642df82c1055e231a381c65d0e4a1c8c38b87351f66186447685a1086a23aa2dfc1fb019a15641608e33055e25fa228c37b0b7e1c0a207c41308a50f9616082af12f1033671781fb0aae15642bd8e67019a2e6a1ddc3d90299033625686410c9e0eec2f884e50b6639f41288259086e014c07480f1019a04ec10f43bb8c92152c18b8e77168626e44f589cb13aa032c24981bf203a04b437186e70dbe19d438986dd02962b1c7f283bb13f60e5c1bd845308a227dc1ec83e508aa27c41ba85a1081d3a2e719896c9d0b2ae46a74bed8462088c5f64e7f8cba3dea73ecb991656094a73bce3313c5399e0fd85591c9215c472fc96d056a26e2724c8c5056a2342665c235045208bc6654e4380a6021271dc2af114538ce33281bf08da3e2c80e4e2f99e607ea6fac62708aa28126c3c47f1f41358615d89b899e7155c1e74887941a0b4c509487b9efa3d9a354c6a910f60b0415a888690f71aa443c82af10f51aa616482c30d512eee09d831496c72afc4dd839302f12b065b18fc692732eec56089389777044c08a8a3c958304644a44abf957e2b046798d2282f305e45dd4cf385e20bcc6794c0d85de3032381c7030775033625a84b30962195c32a864f0866409404080cd07e931360968cd2954f07245534c3188e22812616cd13045e30b25adc1a506292b0655f8c4c93772b04618459f8736400229ec8a50a7a167a0cac19517a62d6c15a89ba9a1f0e541c98d0e9abb044c0a44d1d91a20af446f41fb8df207ea2b7c049123e030a0fdc1fb01da15ba0fdc4af095a159425a81fb17060a0c1448a1b095e1d9c5fc8d8707220f0c6c546778cee050a678c65f1869335608481b499a7199461a4b8393fa1be415e8b82999f0af44dc4c77852a1d2261ec02f0e1e0e4c024875e912f1ce4756834e8adf0f442b188a50ac615bc2cfc59f112d2bce09d83128adf0b142b7474595e61aaa35acc3d1ce60e4473e44f3868a18b2001c7410e8a001435a800303bd0d3e279834e950f063c544496f82122eb216dc1b91e3906565e98b5b12dd05e60ed82db179e0bb460741779e122a1a0a4c177032605e20a2c149032a0512442c19902e51b1644286c512de0b2444b4c73871203641524c4b97a2017c2b18ad083f707ec37c8b95858a2e52620c285199d30fe0c78352914b0b144524c3980b6087261ac1bf1f7d30c668e8c4b05e233c2458c2c5116102e604d80b8910b0b144424be5848e3b9250dc2c514352f4e1628bd2977b0b145de4b9596862e5250dc2af14352f5e0b4833e97a70b04157898097a3017c10d4bc197a208ac5f04bbd8582265a5d4c05b175120365de880d050a33541c98cd2977f02f45b1c0d516c51ade276871d0d6e143a5decbe3050a2f4a5ddc2db17c92ee65a18a72976f30e461f838f18612ec61bd8c34975f0174218838a975b0c9c17448b1858622c25cac2af145127a6522857111f5229616182af1149221616182c11109204602980510629132e0e084a083f727f40fd8b9513d2148426582cb102102e60be80b8975704b47bd46b9801a2e5a103c6b9040d2ea6183821c972b17bc0fd8b94973b0e446894b9b968623725ccc3c300be0e225cbc09b02fa03025cac5e709cd) (q (ReplayFast.packedGroup 6 0x8d427583930e7d244648882bd123528a65148db4824f10340934b13820a2c4a2fcc1c70bf1348626f8d208e37171c38d45c98aa23eea09ac5c90269361e2ff8d8695e7173c5794bd18a0a2f4259ac52f16693c0e1a28f449dd736846cc838f1b35312e27f8c4a9dcf0f0c5684ee3844e349a770c0110032022276fc43f02d508de11b86bf0dc53b76009801b01111a4e0a3869306b5373e0298d2e94e3118c2378a70888f029c223816a9b73059c73a4c659b7231946e74ed99db236ba6e0cdc118d6101c6304dc1881610246e04edb856a0b2c5104ed999b6089c6944be789fe0862514c2b5059628a25e0cbc117cd3b5646782bd118d3b4e27a84e30a49078626983930092078236ac12d037706ec08a86d49d9f30241198ce690f7070443d45758aea3e6a739cda11b320e545fe474f968625b22bac74f0ae9332e0eb81d305212fb614a86789783332c5f68bc092f725ec15e899c824f049c26f80371fa5348e26d8d22990731f464584011905348626b84d11a41389e26984d909be39ca697c4ff0435330e77084dd09be370233cc22d0cf1301e603840d0806389a603ce15080a38325f3ccc3180e2f9c5ea4cc39a5e3c5c6614d2f846608946974db99b9e10142068db8820700440814be78466089c5f345a98b0616a25f7cc0917aa0a1c5f74ecb9a4e2ff41128cd89b8b11bc0dd8fc49b6b26a415e897e904f36d416582b5104d36d63f682bd0fa1300e6da8c0718060e3c6004db59b8a0e4c1ca8db48ebf0a8450641e1805e1d7c0f04d6d806a10347744afb8092011c69645998b322bea6b4cd991b360e445fe4ce599ca35b41438dd69acf359c1438cdc99bf337c1438d689d8b35946d8828719b53b060098021018132d665a8401194115d6331857498cb3b4c6324eb5838e06fc0dc88be9caf19240b08e57067d0f9e1f3848a9d670d1c78143bf8a5e0efc1d24a2d859a28b2754c47b0c4d22a675f814c82b71b640ad489d91522272750caa31c091a6e34d86e120393a7e12c830704a53a5e04e8290945b0aec5164e8f8c921904147862891530b3445446558cae19546b08f79043d3a3612c82511c8700e47214c1d953622ea57dc10d07e922d660e83911c2922ae01c8084913b22744554795857a1e52454c2bb141d227615e889c870722a444d406187060182459c2cd15f522a615e88a8914f229c15e88b49147228c1668e8c9147228c4594e8d857628a2451c2bd114539f60098021017522be50c82bb115d39de00690508777032c24983ba91d3192432788e89ccf0e3c0614e5f871e26ea5d6c6570caa193c18a81b5175a395e32b8655020a3352724ce050ad6380a719c66306bd38be0528d3885f704b417d4dff857a287a1c6c4fd071928ae15e8a2a9beb163c17340cf819e01826c6c649051a0cec69c437f89d60dfa6c5c0491ae700bc7714d6180b627ea4a8c46f08b225426aec6570caa3ae269cc53104fd346627e83849867033c09b806094d72d0c5354bf98036005c006820f1d460182527c12f025a293a54fcdff1c0a0ebc6fd4a6b953e29aa5cec955057a24b25cccd39052a35ca5c1c1b902df248c7f9816e970306e47fa892293f7195c32486550c8227ea5b8c52f07512a7e15e8a18944f026c04c81b4944b042419382e2943b01641c445b5813616d2506c53104f520364068283051236346c5839317f127ee7a3821e93f30a246bf49e182f603023d9c8bf023623e23a5c46d14091b56235887a87d70fac36a471182560c52380c53104f11a3608a8986893b35cc1428e0488230a1466843d988d612720a1cb8313c2148c2aa85570aa61ecc06686410a96193c0a18b4313d626e42df89e3019616b421a85f113ee0c5c09889d4828703343d98b8313c21d2c1ec89f911ba10dc2aa85570aa61c040a143d991ba0c5c4fc81438aae27ac4dc89cb13e2275424980cb037e046409681430d161a3434786ff0cea1c44371814b203a28042d589e313e2155c4f580cb0a960ee41cb864915120dd4563845507b210424fcc5550aa616fa3a5c57117351c06327874b1d9204ec5688701086527864f087b31cbd27d60978cd293db01cc66949e18f6615c472446dd8dba1b9a4eec4fd17311c161bd87050941276627a85248e0b1c147dd492383720d7a47ac1d503a6093a477c3eb0b3511a62348a048acb12e425f8564910b044c0db888506bd238e15d87f288ef04540df84771e3a221637186e70d1e1a74442480586e60dbc0a6880491c311e47b048db86220c3c09b821a91af192432782df11ae0c520a0c0630281235e0d2833e917700fc09048b983aa076418748878a621d9a392c6490c8218a224ec1b7093a1c94391868f0d362216442814290170af44db4199857a26ba0b8c19902e1157e2af8a9e8e1306fc38447b38ab21be23abc5630ab20f5238dc209062e2bca384c1130ead1c060ec83730b32132236ac2e30b351b0e3d087a3099116fe404880b099116d60bf80c089372e7468c448f83ae075435d4149855e052217ecd61112907ee6198e7b072a395a0bbc65d093505ce06f81b482930b0c45040cd83f615643248641029205cc06682fd0b6a189c22a847b0902289415788bb11de19940e3817687770e6438442fd82e60abc0fd855902e60524512892311d503360fd8173029203342ac82af11e905ce0a480cd03f6) (ReplayFast.packedGroup 6 0x115422d8471109e33243df47058aa21c127c1cd210796209a0fdc36f06e207ea77dc0c9018e3bea420c36f06e604bc09688409f03199432f88709b3b36741d78da29efb0f341eb80d307913dee1bd85c89eeb15342a78efb90b63484411469b8d3640520d5c1ab0cb10c3e2e3830e9d5f057419b4e298cbe2d0c43286a30f69389e2b383b707a934fe3f2837b0fbd09ae13581de9a4708fc10e4b6f89be077a434c6470c512106420814d10d11dd622a847108b61dd2365cb6f0d95114e1b8837308a51176691845d0f8d2af655e8ab48ecb04b43b2901490db0dc41b988431e92213a3c7c36f06e604b4097883d029a219222bc46b08ae1dd63ba8cc90f1d1176438845d10d9348e691846508e221aa691c7c508b61f0a690c56306de0dc406e83c89a2f0b246324cfb99f60b2415a878099f71de415d87d0983338a41ca8c1899ab0dbc1b88557079133260af844c91c70dbc7378c2b0726396a3bec8e30efa0abc3c048e38586238a318c0dd0c6132668088ef4990712b425c85170405223e164888e98f316cc1544c75992e342c1798e54888b19642228c6f8b220fd24bcc2bb12f12fce02a8706928b116423784671289267e33385f10b6210da3f5c46d08ce267a3f0c7e108ce1f9a1eecbf307b91f3e3f582bd0f9d30f64c682bd12e52b8e065855115c52e4e3bb82bb0f9d05ce513817291f721f415d89729183137c5c9411b9272230408d88fa9777401c5b88bba980f1bfc2e44bbb9d6e0a9a5dace271a4234542668d12974316ac2d784c8972700dc7e18376971f401c75b4ac3850a0a542958ac3000e09a25c6c24720891b7636e82da970f2e1c664822b1a252e1e11882231a9d2dbe5b78cc5045633ea5b7c2311a7d2d4e57280c09417137c5054b3d81a20aaa15cc5090cc20ae2592c6691eed21e60a1857e8b9f173c592887900e621ca592c07100de23122e7c963111e01b446a44f18b9e2eea248cd9505da31aa1eec4f11a2d0db6024836d0cde12441ee9058961b14cc22083aa87830ef460640a381460f041d34af9877a0e22570c43d07e92af617782f318dd2ad664c82ed1bcd1a0610482aa82b711e4340869902b60a4254ec2bd0ae922a64548ec8952f08cc61e4a818dda012a507c3f9011a1b6a4dbc1c9032125de32f815108ca08124bac3af1d5d24a61788ce88d2f13441ca81d0844b08945fe463b980e320a2b6c2b51ffd146e28d8521099113c60ed8bf31bd60bb465344ef89a2348a156c1d70559099e1ab813319aa081e2e3831084073a242bf409386ae0d644d782d31361000e4db8003051e2dba001cb2500f225dc4ba8a970452011c0798b3d171e2a74586852b174226dc1408a8106aa0d64570804b05221364001802f0312081c0ef8745069a024c04886ab09e213bc30780051d5a152413382030ada0c7c17a82d30c7624a40dc869692ef03cc59e8b25153a2e845c783550cae19141ab8359171a15fc2b58a15141e0b4c5044975956a2c9454e8ba106aa0d645a9824d12ee2a740798b3d164a2e841ab835912ea0b4c4b94ab5964a01e4111822b15c22ad45c64a9d82a62dba4dbcaf5171e2c941aa835706b22c345d08285136626c44db89af20160b4c59e49b796de0d5c1ac89b106aa26cc55e89b7167a0b4c4d749b78c9a0d54322835706b22be454e8b8717260d2c1a484050c4e12044db4207961a01e45d08223040d2e8603c8295161911462a8845097172ed42938ba1075e2e2a253c49709323dd21f0c09d168103e607c84050b060f82252c4a518f2100463a44a5881a100c6f84207894e1294251820704d1129e0ef87450d56129c002826884c3134c119870f1fbe09823a2c74503bd387e467891b022626322d9cbd101ba3032166ce1f1df60b322d6c5b30b5a13227bcc3590ac219627bac4f907093dbe4a08901022628da7b5c11314753d8e0b4860b067507fe0ff8a6688a717fc2294f4982d23ee2301c6030c0e13227a2c05511553d0e0c58f7081f7137c07d4f418b5616bc2af4f3786ae171c32c4e918b72193c17f81f705550b5e05482d6981b017c6064d838a3a145c2644d0f8b8a17c2100c011040131c6009802101793126748821e97e7312417982ef18e12f7e6c18d8507262fca24dcbdf1a1e126a606c50507112f865ef823118192f7e5f08bdd071e2f7a677c2ef17f521d6039807110e932e61959016989331241788cee943b28741534cb18b2e0b92652ccb9194a0eb46584595851a02fa2c8c5950b22196250ec0d504f907be79f84f9143a017c0f74f318492048a2c5c4fb043916262c585890cb13c6e27285b69e2f180419f4f0981963d0a2e0c5c30b8213223a6c1c31fb20392166c2cd1f350ae63a682b89e0b06f480c4e1f8cc240d21d1c3a3079101f6333862680f70ad4102400180fa000403d48b58a9a3c12280c5010cb122ce45a8e1e870722cc1c14ee387420aac2b18d189bab40f40148f6b00a60aaa69fc2231a7d0ab60ea82ac9b83004c00d808686c3070c1b048b19162223c16689e48ff71fec3fe80289b7712e450e46db9b8236ec6ea840d18cd1b2e6d08ee319b10a6e29983a484bb1204317419b8c9218f42bf41978a3a145c0f84193855e0974331854f03260a6c0cb819b1f1d064e36586c90db61b7c19181931f35146628c851f03e13c163318fab06b936d6024856b099a))) (q (ReplayFast.packedGroup 6 0x7ec3c28773025a334c3c941fb803a12ec10e8f65056a2064411866517563a9a0a3c20703620734032801d028a12ec10e801506de0a740a3808703f5051e00e84bb043a0f2c7b281471f3220f20a3c30903f2051a184cf991045051e7cc882306de0dcc42d8f090d9a1a3c36b903310ca171421987b5025606fc0a3429d90761e1c1e58f6510962074065855103f20a7436486df1df2214a103c4b30976149442a801d002a0dbc7ce41fb97fa17bc60141b1839a01940d882c901c21bac42941b1802a00740708087039a051425d821d0362005400e80e1010e07341b782c91ad1073603281450fae1e7c0968cd30fd106c625980150bde07cc5e0406988ce3bf2032c14506de0dc41848065040e01a422e801d097608747b281b106f6018c60b836f07960e441c98e110bc607ec45941b186de34f41c88d3a80d3007425d821d1eca1f7441d856d10390196184801d028a12ec10e836f0bce17bc0d888550fba1eb441d8f6500d2019440e81f9039a354c11a8d2c839b21547b2881d0796212c0a2883b03f21dbc0e683651a9e133c1af4365828a20ec0fc84c5004e0dc41b984db06be35646aa858308020e64774886d05a60b9c69a435f83f213ac28582350e723c2433786cd17120e020e6c36506e20dcc6ab8d5b1abe35441cd839d09d61344285873906da1a9a0d8c5ef0bce00740a284bb043a0dbc1b981b107963d941af837b0f3e1f7c3f487d70fa211443f284350fc60dd423381cd0e060e4c6dc437b80e61e9c0fc87aa83f71e7c69f87e90fae10d43f18467080a1c0a0e6c0630bde0dbc00e8145097608741af81cd0bce0d941b981fb1cb239747308583045a13b426787df0b3e14321afce8515720e4c6a641b18f6e01cc3f6414583620c5c0a285ef08ae0dbc259801503e6018c3ba8c03045e126a184c3090f3e0dec3d64145828a0dbc1b9814d10a61eb44fa884c828b06c418b801d002a02241af8727028a1e7a1afc1b1062e12cc00a81f3003a02241b785ef0936300c1b9814d106e1f4c418864b04622ec44164145836206fc1b78317002a007404485ef096607cc24d8c030bce2edc1b9814d05e62d0c0a2868b0d1e1c54371835f0c6a1134325885b0e4e1f940978b6a8e4f0dbc2f78c030bce2edc18b84b3002a07cc5e0830117c1192e69083cb19f511360d88317002a0074044836f0bde300c1b9814d10ce209c0978b6b1a422172184c3090f0e01b43ee430980e601bc3bc41b1889a06c4103c7ed0f6e007425984bb002a0dbc42a80890a4a01cc3d78c12836311341b78373029a06c418486151ed23484103437b80e21dca184c1ad19aa0dbc1b9814d040f3d3c1b7820706121e7c3bc87dd1a7e1e02184c36f05921e343b9878906f61e1a103cf4f06de35a45fe87870fba01b43d641b1889a1314013801d002a02240d88615040e3da47c6877506120cbc174430986de35a430a8f6901a23e342ac81f7079619ac2e38373029a0d5c2598f1119f20c2432c8a1107222a4a184c64b01de06d20d8c015003a02241b783cb0cd6171c1b9814d06ae12cc011812b03621c9c2ac8f651f1a19641848f110efa40ac2f1878b1d261ea441589ed10691e2e1468cb88efb0dbc1b887dd1a7e1172393c7270f3e1f943ef87dd0fa21fa40df86650e091c9e00a801d01121c9c3bacb4310a51c9e1b78d691d4e0ad40398cd310450dee039837a88af1fa42b8879e889b12cc00a844d050217d429184571d5603b412c445785021c9c2e38fcb0efa36243c98efd08aa1dd422b879b0b621e2a393c5c71f960a043be81c31f2e171c7e5877d0a460dbc1b9814d0e4d1e060378c148e4f1ed477d8853133e01bc7c0874c889b11342facb4310dd11767048e17075e38721bdc37b18291136393844d00c6171c291836f06e605344cf836f06e605345a18e2910e111362e38fcb1b12148c110836f04b2113422e85f50f021e8c40e806f0f5d1e8e1b78e091c22304c1c9881c8beb148c1b785f51c1238446098d9907260aec3c345f58a460dbc2fa82bb0f0e1e8c3d7cc15071e306a3d1c36f0ebb0e441ca8e1a8beb0dc46ce445d86de1e9c3b982bb17fa36846cd875d1b3111362e3836f06e6053426284b3098212ec1e5899f1f0211343d887ad0f4e1ed43d781c70e0911361b78373029a171c4cf80b5089a04bc420878f18621f02226c4c506de0dcc0a685c7133e3c6c20f802706e2113422e8ec3089511760df84c51e36107c7c08817016a1c2422e87bf1832238a226c1bf0b3a171c1b78373029a069405a8437133e3e0440b841f0e1211342fa47278b8e3f2c29184b3002a201439387a3025e06fc3f98063028e1a2c37f8e0d079620047bd87fc9c1b007400a808499f30dbc7048c1319f208bc69f4c1786de0dcc70c8e0d0722305a7cec08918053a9e3cf82b50f4d349e33585231eed1c9e75582588dd71e1c0e186650942349c393884b0d063484375881c9b1319ac29185f0902f20ac41b88351062205c1e587051059349e0648ea68f8f089469347c3872a362230ac5c7062517d63e187c70bea117430a87c49b9318041a18f5890d721ac1cc885a92eb374c4ba8dc8840b054423182049c8f2a8c7238e39075a393a7c7c3cf0aae3e2e334857e96eb07045ba4f89890210926b1cd6319b20a1c6d14cc996861ed2340c0d10d01116e40e82af1dfa) (q (ReplayFast.packedGroup 6 0x547854159802a0562238c0150a31065e00a819688bb00542e0445b802a3ef222bc0151e81114e00a8bf8889b00542af441d802a2c52208c0151ded100600a8f3287a300547db43a9802a3a221cec0150ed90e6600a87688703005478c41f1802a07c21bdc0151d450dc600a8ea4810300540404029802a00a21b4c01509910d864948cd686bb074c0ea8bc104423b7219bc1bf0d2506ae0d481aa852f0a5c3e742258446089215cc1c105710c862ff8ea881f700dc07d42af813a0aba18fc03716dd0c7626f84ee85f32bbc0a842f5813a1e2a157cd8d110d0a662c6836883f311d453841e1846607820e2c4ff0ca906760e981d501da2f042f78eca82b711b477e414182a2075c157815b033a05440a083cb199620243bd81c505763e5a0a0c1d303ae0a440a081f9098600841d48d8702a207540eb87ff100e0e646bc8d43052a36aa0cec321033a07e405a880f0532202477c86e70e52071c0a0849f08ce116440188071f260bd217bcaa31b610bd60fc8141098e009457b847f02be0fcc317841d136d0afe0a882bb0f2a05420cec1d303ae0a440ce8321055e05440ec81d503ae1dec40780c70a9e0afc0e186631f3635946948b230dbe0c7418f867505ea1cbc09583710fed056e0ad8fe8855f0abc6658c70855f07640eb81411eba211c0a881d903ae05047ae82af10920af42a781f9038e15d42a180b50ff10abe0ec81d702823d740fc81510042130c1e580b5108e0ea43fc8d87055e211422c8efc85330af40a840658a0e019212ac08504a90a5e15a815083f3332c760415b855e05420a0c32102b6332c40982f703a6075418b87f70fea1e840968299203a06fc0ce829703f21b8c17685e50d1e0504129429782a2074c0ea81d7052e336a17bc15103aa075c5cc8d9683f305440ea81d703f10a660ce815103b2074c0ea81d71d2a0bbc14bccd1052a331a0fccdb31a960a546c0419d82a207640ea81d71ade364414a8d3282b7074c0eb829102a2056c15a82f7098e12d426184bd10261fe432f8b2306ba1b9c36f81f9037e1b0a0adc2f702a20a4c0ec81d503ae1fbc3e587d90cbe056c5c987771a522c8c6b28d91018e070c1b08299063a1b9c36f819d207e04ac17c85b9062a1f520adc1d3016a1ee40dc815a83f305440ec81d503ae34a46b28d9103f20a6414b831d0fee40fc0ce85b90e210bde19b87ef05ee20fc0a881f9056a075469443758cbe01ea19bc1d3036207640eb833702ba0a440a88aef100e25dc3dd42f783b207540eb8339066e191c5ad42f5863e0bd417b873086e73c5c1a443718b720c52064c0c90e9901c603880730ee10ab606e8563055905460a88341891e075480381d71d9a0f420a8c1510fe20dc44128543058a0d040ec81d31d8206246348ce71b260bb440a4371904228140a88ec118e2208401084c308da1164414881f07960ea46c3434182a21fc4190c1d303ae3b14190828313f10c860e981d702df1044685415199962084190816f0f7a19940a8882906e2206c0a78b8082a305bc30788290f7a20541a681510362207a190c16f06821ef20b7c82106e611540b7832108da1164414881f0cd217fc316432186e60d1c236882882df05bc1904373940a20821b8c1d903ae0d0c7ae434188de2082190c37310520d043de881506ea1b9c36f869d0db2054440f81b110360d3419088e102220bc41b8415182a2119434d87a4868320a4412834106f63c721a0c53f0682206c2fb86630dc21cd430b846d10410dce412816f06e50dee0e180b50efd0dce41088290b3a0dcc3de8341103617dc1ba86e10e6a11b47964375a03a1e921a0c1d903ae0d047574373905211c456b416f904a0dd43de83730686206c0a7816e86e70dd43de81d903ae3d7440d814f104a05be33187a503720dcc0b74375868e332a1b9c11310290dc60ec81d3156a34320d8c16903610dbe009801b01090db65c786ba86cb10ac1d0435f86760cdc29a87668613174c2ef8658859b062c14ec09f1f5d0476142811c840f29b44a0846514d107ee5a18850839b005430286091b0506f63f7879900e2215a0d8c1d903ae182c19f40658cc6122200ec01d183e0e4c71b401d87220e3c613401580ca20d47cc80151a4206c200ac015057a00720d8c0150ace0f320aac4db06ed01966648065002a0b145a181bf1eea05162a1857481cb07141664065898a12cc26084bb168616fc3da878f00ca1e3c42980150ace1e4c1ea8efb00de06f47828d210d22208c34182bf01c9019600a80b50cc61c243e240278726382200ac0150be9008e1ee8e5f157d00560d88023002a00765a18822802b155c664801d028a009c00a836f06e20dcc5a18835107a216c2288865086a23a4092886310d604641ba8c9c80473f84032401d8f5a21540e6881d02aa00740a2883b025a20ac01188590cbe407438486e70f7e1ca405a8787206a214a011c1bf03f6212c2498145107604b442a81cd103a0554011882a83f7215403285571fc1055606280cb19aa212a00ec853091a20ac0a2883b025a070400e88590047055401187be82ab044c33b814b02a2114c42740239056051441d84c5004e0b9c1b98f0315ee210c42781550c32403200ec8530046009c00e80150ff6116c0e6c8550363349c03241478cd63dda032c14500ca07340d8814703f61e5c7c183cc83f7) (ReplayFast.packedGroup 6 0xa6614c82890bde38121f0c1ef07a90d9601c82451ea10a661448e51050635fc04e828105321d4c71c429985120a646a481491ca20a4c71c83e118520b1e15882c70cf10a661448e5105320d9471c839501da30a21b2c29905120a0c6bf8149050238e42f58c2901c20a7c728823106b203bc1b2803f0d050d9664b869306ca0bb47028de50602163c17282e7065e1c0a1b2ca0b03c2100c72083651c951a0e341809b0d3517ae3488e0485330a247288e3905320e3c1ca8e411852017c455429985120a041418d7f1c72052414f8e5104620d641f08c291ca202fc10085eb192e1a4c3bb802f0e8e282c3558409080619bc7278e4b030e1acc14c46938d26325a2f5c09d0bd6060c02d84108eef0bb47028a2f1bc90f86140828905060f846bf47759c7e0e5461047739c0e0bcc63d4771858622023b7c2c514c91db61ac82a109f61d8a3b5c2c513191da6118822f184d1d8e22e8380829305241408d0b050a334428987318e6234123b0c21f0c6a057480f44919a120e545ed42b1808e13b411a803109a20ac20a4c14905120a0c24882811afe2dec44387670a6a17020a4c2891ca205240768c291c720e5401784d32062038450d83e50ace0f2c1298c0d0ade39020a4c289050635fc728809d1c720a040a48753872a2d04614474d86060b9a287cba90436184480f42b18d6e143c158891e8e7f011c276873e8e6b34146858731875e3402397c3951c711c9e2ef821e892333dc1448e0486c312441b041998332273238fc1050279124617984908e2b337c6e3471199c635ac1438dd28e0704140da46eb91420ad444044ff8b2e0b9a00dc0190036005c28b84fe8dc30d540e685248d9b1494313835506990e7e1cf835282cb05940b0802886732bac19c46c983921842285cabd0a16311a1ecc1190cca0f62363c27302ca3f5415446c38a4a040477346c1877a3db2359c42708564164720469b80b6015c0da46939caa31d42068a0a8d230904029870682ab103438f8f2302a91a2e6258c7917a10ff65be82ef16710fee34583fb196e101c64f43fb87f60ff4653468b996a32ea093c2f3024d1a0e07784108a370a8469c41018202146a038c10100e1133e08084ce89930404264430982020c2233bc101196105ce0808172888b04042224659820231ba32ac1011ff919460808f7884cf0404133464b82022ab2321c101144d164608085908b1304042c446358202312230cc1011e6d185e0808ac489ef040427b439f82020e7a16ac10105a9165e08085968c23040480d441182021042301c101204917de0808fe28beb040477845eb82021daa2f2c1010ea50e76080839c8bbf04047a345d382021d8a2e0c1010bd50e0608083808b7f040475e45b982023bca2dbc1011d75161e0808eb88aeb04043604525820219620dac1010369129e0dc8fc11ec1126608085910c21125e080817b1d711256080851b07110e9602982451f4906f625c84b10a4904063638100831b28144e54101831a0402061c6ad0ce2030a080ca93037a2e2c24b8437083e2db408081bd1716190c328841308422d8455b85f10b062d542538d6d07222d6215bc28b1e4d09562b5811c820304040c6c5ef0d6504065a882b715b6063459b825516da0bcc55b8101037a2e2c210905c856f3ca45b484af16aa125424c83a5075e2d7212ac5e30d6506360c682f104aa2d442f38b7e84ab063412a82f116da06f45c586250b0d09560c686b30abe04441688254831b0b4415b818d156e15d412ac5e704a9167e11788c08aeb1acc2afc4e31e510dbe0069002856f2d4455d855f056e0dbc56f455f8bce2d42293c00d043506360de8b8b031a1d82280c4fb1a450ade15b8b7e88cb13ec292436f804a1aca15bc2ef1675095612a8acd15520bbc559425594922d341768af08043008452341fb801a2b3a0dec527037a2e9c1d68b90837b0ecc1d88b8482ef193c7f040c788761c64390817680e300e47b9402589c61402010c93708ca290a009c0130f06004c01080250cca20ca012c7f502a2031c7e640218026008441c8141068e39f2010c55f0026056c4194013804a370412a8013004215d415b8790804301c43bb87db00de1e72009c0251b8209540a081d903a600840098c71017606241a38179037a0dbc038c07103f50dbe0a882931726056a012c02503a60754291836e857f0bcc6364025857e09540a081d9004a074c009859f19d2335c17889d31885167e2cf89d30921167e17782f313a6316a2bac1d903a615d212ac2550abf2d0c0a882bb0f21095612a801b0026157c043835d0bca167a2afc7770b6e157c3f745b78fce3bf42d887e08b5b074c0ea82530bca093a12ac01b03a6075400985e70bc609522cfc1d303aa3b2a2bacbd520262fea2b6cc6b18b60bbc62142b782a20a4c15b8b9286df0dbc129455f82a2197c580454d89c216da28dc05d159114663308f9e8a2b0b142ba4513815214dc13d450d875614cc31641458a9a0b140a2450b9a1a0bc467640b7816e02bc1b8450184923c4a27fc51d039a12d40b544fd980e1a62196c32d069913be2ff86288137026c4f044db9152303457944cf89f6075427085dd1d7a162429a8368894714542518512899313f42804015802a2e82262c0151905130600a851a897700542d644b5802a180a101c015040512ce00a8dd48913))))) (q (q (q (ReplayFast.packedGroup 6 0xca601d8bd304a6096450d831700760ca2259c03b14362294259804103a600ec016828115160d2c1a98eab02ba072405584ad095e1d9c142810101ce12241c544b3807622945e9802d0502094c0fb807909663a7c1a5835302ba021a259c03b14362f4c1298329a0ca126a160c30b060a095a131c5df0c6905261a4810305ce3c5a044c61f0edd021e07780e7036900ee0a48651007602247c68559096600e4043403b829219445f98089052605440168281177a1b147c886bb0c82192406685610aba014c36985d308020b0416f8329002a00ec13180228ca302240a48679011205241408bbd0d8a194435d46799f1a1cd40448ecd0ca302247a58c0d05090b7e1a582df067115be02b821c8967005c25944f199fe33ac1788c44871b0034359416f8916121c2098f488113051c044411b96862652044c28102921b1408d81c906b200b40be80b102de17d4044416f813a0a040a486c5023602c4149815103920d64068802d02fa06d41b8816f200e0aac0668f0f177a0fb424d416f85020524362811b01620274149815103920d64068802d02fa06d41bd82f50d361dc4333809d05020524362811b01620a4c0a881c906b20344016817d036a0dc41bd818902de1a6c38f82c1063240ac1c6854313590e3667e87771911046e3bd814905021b14070829302a200b404e82f50182407c020802b007200fc5da877d0cce171c3bc8651019a0a842b1855d08020b041a4801517820c9454483dd02f22afc278859b0cf20e541c684130ade046c2a18c528efb00b417a828102921b1406883590cce1dc4155831906511dee140835300591de6333861886531584194476b829a10da160c2c10ed511762ac829302a20d64335845d0a491dc62ef821c8df310241fd46bd87f6103473843698c0a0da2259c00d0965052669381488b2328fc3a58a3a8adf05e455f856f1375031e23680c68a3f164421241e992a628120a4c2810a3e07a40a485479e960f520a4c1491f210a1635e82850d690ca614981510aba0b1e00a841a858b12d447742b180822d7a0f4c3d70a3e00b414082b103d20d1411ec6f91e5107a615882810a3e034411e829302a20d64016834904ea0ca40f482c504ae08341508762858b0b1c28f411b858a046c3b843298502147c7558281019a2d4a158c2810a3e0344194823d807a08f41588eaa86530344016828106a607241a5827304ea147c149815106b201040a486a5031e06241948b3d0476082c0148603084a0e8431d854687e7180c1f9476f8c4614922a3c76f0d6a151c1628a768eeb1dd4204840b1c291dd6707840d1c59101e2038c848d6713241c445cd8b9a328c5e58391195117362e68395071e2f222e6cbc70726326a2e5c5cd0b960da22eac667052605442ea86510029147e28f86b30eea094410588aa8a6714cc292477585021acc28f803904822efa28fc25304b21acc1ac802d050222c43ba82a10a3d1dde1768dde8d6703b435947759e963034406449b89360a2435a46f9895e2a62359c6f90d6517862ea85e10a490ca6149815106b209f41b8832903691dc61628bb88d6709641ac802d1f22147e17a849d8bb617b42924491a04209ea158c0cd055500b6016828105623c9a208d007079d0b1e11d82b3a00e0f32158c02d05023c9425786b30ece1274140802d1e4a12bc359876709c608ec12384910566104428f82b1058d1ace140802d1e4a03340208ae5017a0a040168f25019a2b940208141167a08ec1058029050200b479284af019a3e4454c816101a20d64271852d01de06d408286b306751d4e238862c8e8f30446fd83911bf917de32286570afd147e16382b30bee0e5428f41f580062a541ca8b78823f07d408f473186e20fb235ac6b5163630bc1c78c368e5f00c4268856e8d7b2f7c35e87c317e91af61c7839117ed17de3978e50803b00743ba8e308a3f0a146be44919afa0a1472842c798520a145f842b39aee0a1471c42b1858e0acc15844119a4a0a146a4435f813a0d7c13b440f88363f821f0c6690afe03341d485ab08350d96243848b096a103a14cc1f700f206d41bd863483df199c314416f808203440fb80791e1e12b425780cd15ca3e44060827d0d06016c3084149819a3c92016c281053205bc04e802d16822f6a016c28102920a640b7809d005a0d940f78d010822401c1c883e11a0510465a0849083df05241b2900702de0a640f78d01075e3adc68241ef805a0a040a48365200e22c439a816f013a2d0412981ef05820a641498ccd1a2a2f8c01880471a360d3c35e867d058601da1b2c02d0532147c6858d010bee0d942088bda8bef0a640168d010a3e390c248451f85320a040a4816f005a0a843a387310afa13ec6858d010e6a147c05f83af1a0a14dc79c8e990bee3d523a3c73102920a646808d0b1eee19a42a383b3140a29b239ac2c10ee11cc614088b1005b0524068802d05562cd4398402d82de00b41e58eb70e630a6439a4683843a05641bd81b4805b03b414c802d17b6342c68084118722340c1e083af1a0900b614c802d177a090c67b402d81de03b40a480d101c205bc14c835917b6342c68482350ad6265c10584110d0600b46da8d0307821cc2259c01909651c0e21a83a08323069c0d181908d67191c31e85f08d27061c0bf81b482df0a640b746838532311a2f5c3930add) (q (ReplayFast.packedGroup 6 0xa0e335857b0c3208841a581cd033b0be40ce418d866e19ac075857b0c32145c28e85c70442408476e8285031a0e9480b8f8c831b0cdc075866b0442145c2e3851d0af63b741428ee106ae3d940c0c5ef0c96236a075c3370b8e19ac1ab822100ee14e42f283cb1eee15fc43c819b0aaa0d74287841b1dae11543b8876f031a03ac605818117822f541808cee830307b41c68c0281d703c40748dcf092206041a488d7175a0694075418186ae12040c08283086d14e619b866b06ae01dc1e5853910f2066c3658bc1181a1842365c22103da0e3430846c986a61b241a5461198061df229cc3370cd601dc07880e9028e21e433582210a72373c2bf453984424084335857f0336283477286cb1db20d4c1a58aed060618421aec35d00290cde3c08077044214e419b857b0f0e0ad417c8785032e0d642db4787963e3e642db8809032d0cde29c878104420cdc17c83e0866f01dc3bd8f9913aa278c0968073066d1e163c2866513711e164dc89b111a226d40398baa8f0301dc3c04783825a33c23c0cb4311ba2754500812d0cbe30d403989e28eff065c2f18f588efb278c0ad89e68ef73e6446e437386e60d4a3bbc1f70432177e03c85de8ee32d0c4f1476f9dfa2374039896c8ecb116423789168cfb11b433e473f81961d9238ac17d0929119e237846712291ae64d18463123119f623c89188a4f0d540da450f8282005431444a3845a1cfa1f3cf0f03da12b429341498bea1c1a05cc02d0171045e29a852480ef052414083cb0cd601dc3b781171f1a15fc2aa8f2701ce03bc0768357005a0a043288ec519ca1ae438a839309462f0481681d50a1e34bc5d48349002e0f9a251cf991329045e3b7866b050202747bb8a0d0afd01de33583cb029200b4140856701c203b40778f270ede17dc7bb857f0aaa221c59a8be70ca233947628bc10d721c5457d8393130a265425187390e7a19bc33e9059000201dc097802f022e21ec67383b119c11dbe0a482811e4e1dbc2f780828edf0a042bd876e8d733b9c35c84948edf175c33581d715ea1b842db874d8a6a2a621cfc355065e0e7a39acf9913551cc671c8c29072a394238fc4ef09151b4645b857112311b3e4c5857111911a0e6d78bff072a369a33ccdaf17fe08b469440b9817236fa328c02d17dd0cae66d8daf17fe08cc1954635805a2c14598828715a5185e0018a8d072a2cba161cdcd1ba60eb46df4149829200b42918daf058603842b3822105020f2c6d384d10c2e36a46068d290c6a2ffc1ca80310e7d18d61e58ed10d9d185e0168daf01c208841c7872f01da2ffa2f5cc5f05e636ca195ccdb1b5e2ffc6d484d3005e17aa161c3cb005a05247628eb704f736c46d583af1b4d052616182810c2e09ec11d8f65062e148c2fb819b1fc205241a5835302ba07240738887010e395c19541498aa619ac0e984c503363d9414080151dae01045cb88871e4a063c258814884f7074c33585231fc23ddc262840f0aa6139400a827a8c2f0b0c291828117ca172e368840e86d323f448188f108a22422161c2810cd6148c076819b1eee096412980ef062e07dc03c87270d72098a103c8ed14d103ae1818f16819b254c10340b9805a359a041c02d1ac501c62e58310807700e40418070805b00ec2f782c306b20a0401d83690246033401686c50ab2194405c407181d601c21d4c3a914890da61b480cd07ad147e2c4851e8587033416143e7839205f405886170d0508761f38486819b03342f7803a819b1c7c06883590c6a0a0417c803b005a08740e480ab02fa02c433c82ab1eca033233cc4fb0d361a0a10ec71f01a20d6431a8281007600b410e80cd055619e47c840cd819a276210ecf8d1eca156417a84fb203e08742be86188e3f0a0431a8bd305f200ec38f876720b6221c25b84af0afa175c142471f850200ec09180b887bb027c1e4417993760f740bc8b270da726ec1ee839102f11a1e5738f29049d026e01f809a8c6b03b401d802d050218d41ac85210bde3ca412780b90cf30bd404e875f0b6d194617a85b68c6b0da45ca46058542093a24dc6050c121302244ca8907010da6291803a850b0d5429285b906d100ee01d80ed05090f96055848884f314d413c43a99216044c4aa439f836a0cfe08284fe8513182c5eb4283827606d205cc0b91aea0a0c67e40b985123102038c039017201c219cc64301810b7e0b081b5020a0cfa13dc3a90aa619247878eab04ae003400789fb04f60b7a195c34b1e520ce4258874c850b0a1401dc03b05872d0c161431d863a0f7213cc32b04f10b0e1618e3a850b0a140168281073e3ca479380cd1fc10e7e01d8285073e072405580b1005a05f42fb808709360f2c1f2449b84a63a7c0e28fe085830b0427f43e580760a0417c83e50e62126a1cfc39f050200b41428635019a3c3c01d8887203e3b9c40683e4873f0a040168285203e18d40668f29073e0d2231ac57f0cd20d4a1cfc285007600b4140825304b20c5c10f89fb0a060e7a13bc27704f2003c2578eaa86530ca419586b28ba704041c545798d36085a259c0870c8605aa1c4c4b31d5600340088687071112ce25684b114460e22194c00d002e3fe47554285805a0ca40208281172e0a0401684b306521a9401d88a5143601042bc8eab095e1d9c14284ad0ba515e632283550c9a15e22e9cbaf010d) (ReplayFast.packedGroup 6 0x3cac00c84b30916112a035c0eb00d6145c28e814d06b2123c2ac80cf0ec505360758f3d0046014c03580b30a3a07cc07682250bc6175c05a8669028e065c3138f71009615ec29240eb80a601ac33480230afe066c2a9855501da143c163828f01d504d61d78e20812b04240da406b80a602d403585170a3a02541ac8f65019e162c61c813508b903a603c8b1f04522a4204ac053016601ac28e81f301da19ac1e5806b1e7a014c28e8517016a008c11280e902820a4475b857b0bae025475040e980d6147428b8053016a15ec2eb80e9028f2d0c3f340e98cd60a141a640cf80a609c47c6406b80a601ac05a80cf079603a414583f11e1a121c72340e98796033c03580ed00a602cc05680b5004640ac8258eb702de1a540748e008263058404340e992a61ae2067c06b01da039c029828d01de19ac2bf8e571ebe2f9c2aa9039004616e42f8828f079602d407480eb09760f440678139086d03ae5a180ea823b380c6cb8235182103a65a183608197011c276811c80d7008c029866b207215fc7bb85f10aa602d40598ec7069a410c148402380a6008c03585e71b9101ae2f7805300460c6407683cb168619a42bf8555207217dc2f28f770336179c747825309ce0e742f3850f0c4e0d1c22a8f7101d210d41908d1905f20534189813100d6032a098ca19040e2982065c93d1286032c49681471299008e2f78022819b11d423c8a748047008c18c80e701de03b42fb83cb00a602cc05a8b43019a0a2c7c685871fc22cd409884350916391a066c0230632039c07780ed0796014c05980ad016a2d0c1488253181a3ad40cd85f70cd6179c7f08f7704c635742a5851b029605a419780cd16c623e45188a07148628e409683ba80470f2c076831900a60a3c1468f8d01ce03bc05980b51686094c606819b0bee19ac2f38fe1069a098c6ae8131166a05bc1938435066e0a0c0118a47126e11dc2c841b99356090416d81b908f23fd21b0c37920ca2f044d5899912fe246436e85c886bb05841e8407b94da28644ca89410cbe11e403d414d829a28da098c54b1a320be41ae814d00d604c21aeca6d149e250451b865f0e110cde536890114c611dc4a04131927a250c065813112990a0e14188be812b0d9404a81aa8627295452b8a4b1426114452d42f986d22402141c90d11f22bfc4824241925a0ad448c40cd9d6a03344a040cb925a032c4a1414d947228c45038451148103364808a5114c2286451b80cd09261cfa0a3c551026104ee31784ef090904d600d808681e312d42cd40eb83aa2f043f340e9886e121409a83ea812b110c243406380c6309203fc0a504fd01de73886bd1cd20fea035c1130b99018e7268d0704c238f2029c05300ee03ac03580670f9601fc0cb80630af61de203fc07701d601ac0298067118a06fc3348b2512c625b44ad83cb0cca3f444b287210196154438286ff077225a456383971a1e25ac6c385b1121e259c1ec895c80cf148c1f786690bee019a031c0eb00ee018c291874e80c7014c334806b012a0fbc03181f700f2019e81c84c5081e179400a406380d601dc02986690796095c031807f00ce0be204ac07700a601ac07587cb12da0f847cc405380a6148c04a4053828e014a063c0ed04ad019e0cd85f710f21acc775405381d601dc335806703aa014c29184fb1e7a14744b885c7079625942bd896d0c320a1425a8961018e25aa029c06703ee01e40ea866b00d602541e58c0d20723f84262840f0aa612ec21b80531d9204ec0a684db0b1e16640b48f1b04b203c407481b480a735844fd843300a6163478d825880cf090429183cb01d601dc4b2806b12e2197c46281bf12b6258c4b6870512d22bcc033424180d6025412885cb04ad03d6601828280d701dc03580f504860d74334824107963034189833713c50c4e03b806b01ea090c189835d80d603d412182410796303403b866b03820cde43c8c02838307044f143298cd613120e0c74b13cd055e088836080d717bc035831701eb03ac03b874e812b03ac03b88c51d1625c2035c0ed1eca01ac04a831904a6074c33480f506320f2c334807706920d547f088790ee2300c5688389065200340ab8f16812b01ac33480ed0632094c0e9809501eb17dc0cd9039098a1794287409583a60f2c0e4866900ee1dc42fb84c510f20252035c0ed00d603d20abc19f034a0ce207ac0770cd60d4c43c8683031901ae03b806b01da0f2c0758f6500ce094c03b89e30392074c33585f7098a21e434180958e2a300a035c0770cd60cda033c95b0f921f34462895f12e225b44b28963025a197424681c10996032c2a8845108da39fc5ba87210e4625a4571806700d61bfc33a86fd07220df45638fe5029603d44b58397012a0e6c339866d02ae05b40a78fb50c1625820abc157207e0ed42dd85450d410cde43c8f9886273e2c0a18f9885f323544e88c4d13c508961128cd917b208a466242839f32278a112c7c7044a08bc5f4419d801a1a6c2da8b970c5d06364f389e3186224820c0c0ab016200a2075c0eb0af60cdc2e383570302179407585170a3a08840ce8762830303ac28b851d066e171c335857b0c3206340ea828503021d347c64181866e03ac2bd818d0cd6088428b85c70a3a075414283571f4a00640c0418d831a0cdc07583cb0b8e01dc14185ef06262bcc1f687470ee1))) (q (ReplayFast.packedGroup 6 0x11e42ac458988b211bc49a43e9803e043c1f483aa842f3a74318821684c309846e842e185c20d32130cc0519c609846e1456d86aa0b8a196c34d06aa0cb2098c355026106e60dc90648acb398c741838f1cf10cb60da832d0a490e1e51688a683733d2c0dc40d99dc6036406e8386837306e460684ad18e515662318a7a8aa3039c811454d83722f422a2c23504622f72293ca171612299228fcf4b05ae18c222fc45f1cdd0a7e129831720c909be66e8dbd04663002082c1f700f2075c14f820b04de0412287c8bb05cf307407e80ff010d07e64a282e703f1132e62b8c8d192a2f145f68c5088bf396c54b8c2a863b28ac53e4179863a05e2223c36107d90c1e5a18a3a80471a6c183802283733d2c60681b91b760a92199cdad060b35146128e351af62fb472641ab86060c1419981ab0369085e5e8821717ce015c1e443fd8eca1ae21e3c3fd15b90cce0da833308b90cc61bd831485cb0b8c33b82e5012a0f1c2b241f9928a07e2173c45f08ea253a13fc10b088d042608482e6815302a4198827e82e7061c0bf8172892b308c1ca8e44888b149c7004385820206d424a80d7005104fe1c28387096e04fa013c0270eba1eba216c01b00261d4a208c4711dad0e76216844481b7036c158c66b003633cc2bf42638c3a0c2208dc331099503a67b1848281b7036c1ab830f0c2a171c099857b0cd6006c00982630c95036e291801b01d215ec29185d70822147428b801b00260e0428780db02360ac41ce450f9e6a0892208c5230bc619ac00d80130bae365c2bd82630cee143c20888fb0a063a4a287c5230a060892074c0e906b22c7c54880210a1e036a09cc3971dfd018609c806087bb10d428f9008813302641ee430d81520c32158c06f0561150614a81268a73062c7d740db9686220a030c0db00c1101e3ba8c7d080e322a08bcaf5022e2a62299cf991129009e70880271825146e1788ddc826b14cc28d83b3026914ce7098e2b075a3892297cf9912d9146e70783b11c150086010851a8a1f01bc28745279bf60ecc702451b92f22202287c2bb118d140e0208f0089fb0a2424344db875a3732265c5350c1913162a08a668977006c1e7416b89f2174a00bc01702d61a6a227c3b7089d01d60188074892700c401a8bc2892306fc7cd448f8d363e92246c5dd0ba20e042c4854c88ef1dcc67b445d812a0ba222dc02d1b2d114620f848a865f06d4301832e83f307e44a3444386060c9c0da441d81da022a207c11306f9065600d8195019a2cf20aacaaf1666055458e440b830a05f40da43fb9daa0b2c15a88f2820b00a404ac105012903ae62f8da71b6605546c8407780ee0fec20580ea86fb0df461e43ff86ca12ea1f7cf9913150fb67cc8a3682130424082852705c90fae66c8c5d05e636921e5c39707550eee62e8da505e2363a1dac2ed1b21032633180c8874b24e4483437d85960df21cecb4311990e6e33385f08733336462e82ed1b1d0e5e297853287130e2436d433f96e20cfa1c6cefd14750e2621e8c6486fb0ad450443798ef20c621bac5eb19b50da62d7838086cb14d429885e086c3055c2b6430d97760c3219fc72b0a490a1614282cb12210cbe21f83f485d70cbc33d82ea866f3d2c79c863086573b6c4bd431392aa142448c4311879a0f24186c2d71ec62aaa17cc64f0c920b6e2cd844c858f36cc62f840d1b4d0ac65a1898f13561e0c466429786820a5a113c2271b790abe20082aa850b244415a892e844f34ac1138cdc85070e3c39742638cd61b82120c02d0e21051e0df8146847b00b467241af835e0cfa103c28d0479055601a8154840b00b41024203805a3b120f4c341083906e61a0839883370a2c15840d581aa1b1a07dc02d01f505de0fb85de829b140c29241478a9e2a720a1c01b0799049e11686b681bf31746cc8cd9024e3692066c02d028501ee4b382c9112101ae066847312ad014e4a580cd128d008e06f81b480430b24375401b8cd6014c01083cb0046171c1ab85e5003601ac101819b1eee15fc2aa850f11b60d0c1a3807b016602b407380ef051e051c0ea8ba9181a086c00a82990032189c2598321087e1daa0a3c3151782051c1bd407f829e405203dc8110e0d00861018023003619ac03580530ace0f2c0cd8f770afe15542a98021034a04dc09980b5055e05341e840218b8e236c1ab80e1062a30346e78d2f016a0dbc043814b0bce0084147801d168601ea010c14b00420a4403f816902ee0cac0f481b88043052c1a6816903d201ec5b189371316291c0108375140d080e01185c70036014c05980ad0bde05820bbc32b0ed22f6c11a8d0882c30c4445c837a829b16940a0407180e20754186401b8cd6008c1ab85c700a602d407380ad03b202cc1bd80ef036a04241e8801b0afe2cd42a98f77033603b41e584c500d6053414781f30a1e12c4174816f1c8d05360a681091d7e05ac2c0844b083611541808bc118662d0c368897f13320de44c884fd1505006e335857b003614920a6c327065e0a42075c3ff0df239b2035c023062e03b403540cf9172116a035c0230a46014c05980ad11ea0dec1ab82572072021c107831102120f42011c06b004619ac29180671eee01ac01180530a460fbc0bb8d890cd602d4076825704b207dc147828b03ce01e47f0819b098a080c2a98b3513f6358407784bb0b1a) (q (ReplayFast.packedGroup 6 0x94c00d8105079a029c7a583370ac605e2053c0ab003602a43af80a6820b17b42ed831700c6005c07780e700ee094c00d83cd020a3d2c19b82a102f30e7c2cc4105a03e006c4fd80a70153080c12a4063815a02cc05a801701de039c03b82530442038418b85db0bda018c1d08611085610d404a860d02f1018e14880ad016602d40778253003603841e680630c62147c150810509de14942858b0d082e0782031c291016a0a0407780e70152029c59a8d61038a38bc0b780a502d2142c2318062814f039c00d80a70a4902a6073801b0e4a07bc053c3110152154200bc0ef01ce01dc12981d5002e029c02f89dd07420f941a483530c021272053c01700ee094c18b85db0bda029c094849d0ac6050a094c64905ea3e42053c0ef01ce006c053834b0d9216946b084b70aa23bbc77f40a781de0664055819d04ed005e03b801b051a0f347a5829f051a006c1e68f4b00ee094c11083170bb617b400b8129016a0d3414080ef01ce075407080a707a2016c34d832d144a05a459a84470cba086435a8307075e1592053c603012a10940bc40178bda176c18b828d00360f347a580ad016a03bc07381d5068641f413b80190d36084400b80a709ce122423d844d058a10da13bc01b043e27ec39384b70c0e15420ccc349203e0d4c3008726825302d41a6828d090e13f40b48b13010d03ae4de82bd1405032e2ac89510bc901de07583f900ee010411d81d304420384073827701963aac25781290ece2cf406685ca82530fe407086bb0b96006c01681990ce6033425884af01c2132c089812901560bdc349837b168a3abc16d42f7936e3a6472342db88fa3c7c24e4129805a192a065c0eb07f201dc11d822101c2172c0738449051602d413b8077047604a424383f1019504a600d80e1060a2d0c5ce84790639032e0708077051608ec06580e70892079c05a827701de03ac0e9801b062e162c094864f0c92104c16d83cc8253121c24e865d088204a213bc0eb07f201dc020823b04420384392862f167a11542408277018202742e5801b01c200b43398199005a19b213bc28b01d601dc11d83f9044203842e580ad0e4a2cf407080cb0c5e07bc586865d02531cc41d7849481d701dc11d80e701d618bc09480411d5612bc19989b71d320574560827707ee0bda199c0e1018202740358332825318bc073823b0442038405a828b08920ccc09486db0b9504a600d80e10996032c20485270b4e0e9439886130ad6394a075c077047604a41b680410b6a021c75584b101de039c0e9848b090605b4055837b02123d8c560827707ee1a0c07543f78036038401686150ce6066408c84ca86db02d42454129808204a42da8077010e074c33385f70c1904a605a80770cce183203bc12900ee3ca4258828f008208ec0e980e701de19d4212860306a61b241a580ab06e20dec1fb81090d2a0a241b685128ceb01dc147804103a6039c1a986c90bef02ac161c371086d04a603b828f187d01de33a8a8900ee109407380ef086a17b42fb40778cea3ca425884af051e010407780e700362e5c04383f300ee04a42e48bb91dfe00b42a182c287e710bc1f94675831e187c020828f018202745cb8f290962021c1a4837306061d6208dc59702361492339c02d00363472336c4cb02262814492465d803629aa30bcdff14e518560168616874b006c1d2452783fe149c49f460d8e3e1212288c91f0a21164651e853f147d03a678180e8899300b40cc438b89920e2a2a2ca650c1a185229bc04700e9078629b81e088bf2d0c514426f8a8a09ba224c23b05160a92183c45f1a21029e2f685db07921274053844882f301dc2c8828d060e06e40bc45918a1618bc2c8464b96ae249a30bc80b13e50cd657a85db0bda127419a81168c2b22d452f461183aa017c01441e19c7a39340f08d068c1b277c2a18a64889311241e546078bfe0eaa2c4c0d90a3d0556001861702a9095600e89b513ca278c15e8f9883a31624065825503a21a5c26b8e5084ab2fac6138bf1185213b412a40cb819638e22e5cbff1a52011c2c4cda717fe1a5c6d740cb9c6e307c6a080cb1aed105e2e5858880eb01d401884168bef0c8424c45f192ba0b2c4e644479806111a2c4c93b08de291a253c4a71321118e2c48462889740dc79c827d0c0e112a2f5c23d12b902960da80950149118e49b8463148517962318a78856b26a429f89aa843b0ad410e41f3808207ca2a2c5451859177e1d983af1959177610490068adb033429e83590a490ed662f83b519b513fe2b684fe8ba727144d789c911da27022e6cefd139515be7ab856f054d17265a189f089fb13f41a64125807e0492175c67d0b922472114cc270452351a10cc2eb12a6255c230894e829b08645f38f21029901ae029894b00d5172e2368479126d172623789aa856b0b2447d421d90fa0ad444d40f1890e0874078455992a2255229bcc931a0e0bb46f14531918622fa065c2290195067e0d4819e897b08ac56142eb88de1562052c0a505d50abe1a082ae815314dc0544329897a0ca2151c531054516ee009801b101d0b0631f82c0896703bc25945b983aa1db22d2c3550ec1032e2b580ca892f05043bf429983aa0a620cfc19f092d143604f850c8b3711dc3a88e9283c3078461245998a3e3d8c19b42058cc60812151c2a30e25162e04a82e28ab3) (ReplayFast.packedGroup 6 0xd9c0188395076632ec02c8cab1cce091427587390e7a0edc353866f0de20e9c82c8377087a0f6c65b4059877a0812010c09f005e313c10b8acb09c6065c788857d004213e41de854d067e176406d4021805e313c2718197013e006c6608ca7042e2f3c2be8b351e2231ac5658cab07220ecc65d8b0d09ee008430c856e805f329c10b8bcf03b6330400d8acb075e32cc0178395072232fc65584f90452411c5d7805903f639dc2058290805f2b2c635802d1982085c5e7822f075e32cc04f83b319762c3459a88c1005e32fc2be852507f20b3a017cc6b005a085c5e78567018600bc1e08caa842f006c10b8f451955085e11b8c4f194e085c65f856718d600de01b84d3005a08c43868fdf1ccd0916268823504ca3ac47334237883a091c6454217883a0934645402f98aa085c653822d09da00bc38686ad0ce21bda10bc02d18d501462ab82d4809f22ac550804f00a21a4a02dc1f700f239dc02b805b0d25043608683e8837316341f941a98766136a0a3c18b0c5d009612b81b90039002e7a1800300162cb41d98b308017002c0c482170c9a195c32286530d99002e5bb8645042e1934315800b06b206a40128179063a02d423c8b9c804b000c1d983590016009432282170c9a18ac0d4802d01e611b42378147016a0f1c4e741478a6224c40a389588353228c2368386804b002c10b864d0c8a0d640d4862b004a2c84451838708da2dda012c1a90dda03840128237164106a6079828f035108de001807916162de45a78bed1562091c54a4025804a157c5a7400b8cae19142bf800b00f207dc05ec41d0bde036a005c197048a2bd4110801b007e18d4001800b063e1aac05e8005013e08da122c221032e0a0400d800300160c7c3558005048a08de11b801b00f209241d78bb3166214e404e8c771631092603c8ba5173e2ca429c808f013a2c4414a8ae8848b0a7483f8189052108de001801b07660eb45bd8ba503120a7210bc5e3042e1a9411b8b8d169d08de10b8f7f00f207dc2f38256824f01e41ac8383024e0a5458c8b07162e15ac15d88ac824f0d5c1ac889d00f208dc1698a8f16922d1c266856b024d08de1aa8359113e285210bc245046e15a42f18b6515b201e45488b1f042e000a122c41d046f178c2f3823683532bd40d4818906e508de2d08078843b087400d8c3c81430284151423388b211844d54223808a09620d5c597035507be0f788e5122507be089868c80e314d45d78381096a046c038419f80e606fc3318509046e0aca0b9c1fb02e602fa09fc23f08c90026016822f1ae5001e6ca81ef1a6e067c67a80070d5603ec6f54007846637bc122819f19ea37e426c81ef1a6e088c01680051d5a1c2c1a78ded208e0ef46f58d71006e14ac134800700123c343a28439027e12a421383e3085637c2122c1ef1a6e0a546b88293046637bc186828d0a2508ce6fc83af1bd5085e27680fb0d5a19c43558ead09be088c01683950e3a10543aa41ef83de37dc6ca82170ad637e210bcdf9033e33d46ca81ef1bee08c4269802d1bd60c7c3568671075e399c6f783c11bd907be0f78de71b2a08cc10b8ded009237e40cf8cf5045e00b426c8d7301c237ac46083af07660fe46f78df3031e0b3454d84a515c212fc58142178466067c67a8d95045e379c016821712c62f442d98c4b051a0aa2119cde7169608cc6f68de104862f442d98c4b05520bd42e04233872237aa10bc2431bc107be60782450839030e26982330e1e0e4c061419f9bc237ac6fc819f16960ecc14f8df2833f379c0ca8df91696157c1478f35002e37ac1d9875b1be50656123841c83230dbc027800d033e060c2fa4187848e01120bfc1950d51022e33486c480cf02d40bf806701160f5a033c4e503e6019c1eb417f815e0d1c05b839a82d71c947c540dd8b56130205bc63f10d102be05a83d700360f3c05784e3032e07ca057c1ef0aae0d1c02580af0b7e3d62057c1ef0322012c0c3817f015e155c1a381410c0217f458680dd036a0f2405b816a81bb037483a41918aae19a47598347028218bc31684e103e2143427c8191079107be0c58306832f092410b408b81160d1c0a087250aa6155400a408b8cd20d1c0a0808b0afe10b4238818b009609547ac408b80360d1c0a08f8b032e145c04581ef01b6174408f43078cd20d1c0a081970c590c162e78bfc85ef180427942e19dfe04d216dcca50bbe32841d88c9c854732e41518524858b088420e902a857b05a41448b13036906ae0d5810882c73bb481b8162823f07dc03c81d506d103de2c280f7023d0ae65a1892485670b2c1b1412f825e3c1214fc18b0a1d09de00d88d312ba270c4d789cd0572272a031c06306a509562bd85be8497006c679422989f22be210bc23f0496036a102c4bb0799078647382bb10ed074674e8217073a10ca092c229046a08ac5f540458bde08140f081c9062e04f4110801b01c200fc073819f015606242ba808702820494014805d07f2011434d82531d5612c41e68e9b200e0d7c00e81d0840b02d40f0c50f0279067600d82b2833306242874179805a333c4ff415b857a16ea09ec5ef002d041632d869e8153272c5228937040a290a053c05d027901de4e5815b139d018e14682e0802f018c03b8253062e005c2828baf0372277419a8086802f17b42ed831700c6005c07780e700ee)))) (q (q (ReplayFast.packedGroup 6 0x317c066802d00b2323c1c88fe112c5012600181db0012325c1408c5f1d2e0a4411780b7191e0e4446083af07660fe46488c931d6e0f5c586805080630f5c004cc5f001203b45e24009801200c41488c8d188e325c26b828101c208bc05d804881830ebc64840bb8722362a024cc8f075e411c6484031991a038464b80bb192a317c2b58031178a08d40244031800600c420e818718f502ee0018c8d0012325c05683b3075e324c6488b35161a16da018c0310bc6325405d8bc5171a31ea05dcc5f192e15ac1108c8d01c2012614180b7191d00c627281f28013317c00180e1192e05040768bc50012311c64683b3075e324c648809f008216d40438371006232547988c7a806300c464b84d70ad60e546da84a3191e1b04628400981c2325c26c80b7191e01240048391191902de6468c97075e01646484093912e0b02027c003009d01e613682a9054a082c324835d0679012e001818704ad002e12583d6800702ec58f8003032a02da001c04b01762a3400180b70176024c283800b017e14b4079816d02a9000e0498079045a000c0708046809702ec005804b051e2c8205dc0930a0e195c322800b018203cc02580bb032a15fc063828f020607d409341038016012c063828f012602ec0ca80790456000c07080471529031e32b86450126141c005804b017615fc0ca80f300f208ac001864d0ca60d642b684c90a5a03840238a8f150a0bc455240bb8126141c32686570c8a194c06380bb0016040c02540c78016012c0638103851e2d3a063c0930a0e01e40fb8359018e05fa049c09316f217bc5a740c180162a02049c00b0096024c060807903ee0d64147817f032e0d6407ccb4302f1030604985ef163d02ee2bf856c81272cbc016807906aa0d640798b470016054c0258b17051e0a5404989b2808f011c01884d109da0e5428840b78016012a04bc01b119d023e7a58f0680eb16146b6403980820a2c814402b829e2e0a00bc02d111e258a000c075002e13640ed8001075e000c0478011005600fc01c8ca301f202dc73a80c103c61ac43998097016602c4111826f0572231408a80bb12cd025e00083af1c6e00041d78075031e16546c28097011e00ac00b84d9002200fc65180f90182078c35787430d621ccc35586f5016e39d40d083f9017502de00083af016d03e600184d905e60bb473a8e371bd238442c785811bea25bc19283031b0a021c143858f031e076c54d858104be0c6c113826a818300b46de408f80020ebc0478e75016f179c708408f80020ebc03a818b00020ebc00b8075016e040c65182f30b3a000c0ed808f018202fc04e822304de17aa047c001075e005c03a80b71946040c0b382f30b3a000c0ed828103961ac4399808f044609bc4c380bb802e0bcc00083af00ea136405d408f80020ebc05b8ca3002e0a040e586b10e6601d4081816705e6136404780bb882639ac07c85a9087215da047c1cb0d5602ec04786af0e861bd426c81a18a52122c242860f08721524713836a82cf167426c81db0a520fe40b3818b091612143078439087e068414081cb0d561abc37a87430a92159c0d683d301760edc047836a835b000c043842f086d068600180c1017e0274111826f047a231408a82b88317063c71b41038006013e076804e816f00041d78003031601d600083af0df5005e00083af076239bc00083af1a26005c0004035834a06840d6809506063cec1714017875e38dc001818f0d4a0a3c0d9810301da3cbc70880171e69000673283b31d062e8c000803500ea3a1c20f84510c36081402883d680eb391473283b31d06000401a80bf03fa32bc5d1828f1a3e08141eb90390aae02240ef8487082610e407c8e80806b39941d980751d05000673283b31d0607f465780ef01ce00d40008075831e391201acba307f210342018e871d0216340dc832e800303b461d80ef1cca0ecc74181fd174600041c882051cf60f0c03a80351d062e8c03a80b702de39141478350816f01045d181ef1ff602dc147833883df3a0c5d180891c89077e03a848b090a0b3c333808909dd01d620f84510c42186c1678524806b399426b83b31d0607f40768dcb005a32bc61d8d1f045e00d40ef86b10e66006c5d18e8704460bcc46481ef1c3e104c29f85a91d0100066e5802d01da30ec000859f1a3d000665784d7006a0ddc379867f1d06372c0168ba30002388c03a8a35083e061c79a8e4480eb044c15c828f1c8900060768c3b01c214dc03a80011aaa01241108e7b056e1a2a0fecba3053d062e0c582e705b106460c8900e81f30bcc26a8583080a07f407c41b3851e1d6a050c1b30141064600581908583134473342b3837e0aca15dc35505bd035e06b83a280470d5c01142a389c2123214ec64f058109960e483e4844f2e1c113424d8016143a124c01500f9091e2d8807c83c319740f088ae848b092c7f041e18ae2078211bc045063108a68038204842f3bf451b41fb81a207a203dc02d00f5028e581843d097e028c1fa8ad50c0500866538cc100422b2c1d783b3196632ec59a809f08322c345e78059195607ec2db8cbe83f73304653802118d6073e018856b1b6a113c122413f89c604fa061c1f10b6d00be1de8b2a804300846598cc1075e329a010ccc1005e313c00d80210336316429581cf013e32fc2668217179e31ac11a8567194e) (q (ReplayFast.packedGroup 6 0x4a47ad8007097212c4263824a800f04a43178345020a049c1fc80e7016a0724307816d03be001c09e8da51b1e336462e84dd006603da093c12d015602c407381290c5e06d405a81c90146049c161413d805a2dca093c1d303b2049c1b086db105d04b60e480e7014603b405a852d025a075c0ec81270b5a04f418c808307321fd209ec1d903aa179c187412d8252199c096815f02fa1434723412d816202ac16180868253063c24080b1028202ac07382c303f9049e0a8802d02b5047e15683710b1104160c4814681ab14840614093878a02da029c02d01aa06dc08a8053112a06ec23581711ecd014e00d80d50126033402981050d020f640bc41058126014c00d80d507b203a6016811f12d9014e00d80cd00a61a042644093805a024c46e846b1409024e01680e90126041444a801b023f0b2c4ff4105805a06ec096888b00360b2c4eb40e9805a035407481bb025a0f644df40e9805a225400d811507f205b4066808d02f22cf4004869106a60d2409e86010335035601688dd08d600b4439801b11be198428c872d0dd2248a049c8c512da1b544af405d80ba006401f817b030607d2039cb3502cd019600d80250526185a029c02d0be10136133845307a1009600d8025007a23ac510832b024e124201ec053007a02d4026801b02a2050c8038f4b03ee01940398a7314c60b2c0cf4073816a09c4502845503f217fc3338177049101964828f871179014e01e80b5011a0134245805300e60b2c0328c67010324147b5894680e7006c4a48a77186229ca032c05314fe013601e8025133602d448a88cb037e006c4ce866308de3e1424f403d804a01344cd88cb037e006c4ce8663007a3e547cd404d8036009401e804d1f3229ca026c04d00c7071c0df8904809b013400d8025007a3e6c372873700ca018c47f4065804a0194531801b007a3e62032c01b004a00f47cd86e70e521b8c35f804d00e614247e8823903ba28ea031c50904d5013600d802513e6259c46c866305661b9c3948fd113e100f601689f30596259a012c15104da009401e804d01da018c2f385e31ce5018e2f380d10036299447f84910dc61b5c0318a4d025a3a444ef80650036299459e820d1b46047c262406593be29942b0855d002a13146d14063803617742a2403d804a09b40a8803c809b00b42e4403d807a013402286910451013675a801b0b922d0c016894710c2217c4828a731b4a0d6c33186e3086e1b5c38d8a53025a1c24026854b00ca106a026c12d005a2cf40fb8da305f60bfc26a853b209a16142de84aa807b08a4105803d01a2072c06c8337028500f60e480d102ba00f4105804d01aa028c05889b700520254074404d807a082c0e480d1068a03b4055818f0252060415d810304ea0b741d58045026900f601e80ed008a1a1a01ec0d1054a09cc59e864902ba072419d80950102011430280b115ce3aaa01bc5e7046d009605a80ed04da06740a88025009a034429081e9097e090c10582090a020f4401e85b9006d00f6046801b00c600f423b8a3d020a23da026c0d10a4207a410582090a02013404983d100c60a42012c0250446179c12c402584da0674104801b03ce08ec137804d00723ca401281ff1c0909be20d828b1f2106760ce826d943e006c13686151f0e02d4495426d9f32287a135c5430ae5049e37387291fa2287a082c933147e28cc2c88104814700fc093408f841a023a003c4f101460084176800681470bbc15f40038006028a11bc003046d00d6001803480e3000c038426580062a9a111c0030445030e00180c282e7000c0b941878006061a0a4c003029100ee001803a84c7000c15e413d800604f2022c00300890666001819884bf000c1c541ab800606aa12bc0030885074600181d084ab000c12a411b8006046a125c003091108fe00183fe814b000c052414d8006053211ec00305c908ae0018262844f000c1ee4139800604e20fec0030d2507d6001838483df000c24741e380060a8a0efc00308b9076e00183ca812b000c04a41cb800609920dcc00306c906d6001840a8367000c1cb4089800602220d6c00309650686001829c810f000c043419b800617820cbc0030af10656001869a8317000c361417f80061262080c0030201059e001830882ab000c33b415380061962093c0030ca9049600186428207000c30140fb800617d2079c0030b7d031e00185868183000c29240b7800606d2049c0030542133a047ca1d055d02161c98fa280f30b2416588990036280a02dc0030b6d0146001849c809b16bc2d581fa807b03441a08078806f3d2c1024031800613dc0bb8256805f088420e802f024a2f041108f34805f08845e08f350cf100266468031178a00f40048f53188e317c0288c95007a00c45e28c970ad600dc6478505005e030201ecc51192e317c0288c95009a323c01e8c4701f60ebc3558c91000a3ab425e904718ad00f662f8031178a31440288c95009a323c01e805500120212026cc970ad608ac1c7804d01260b0414a873918ae19bc39d83af076e3adc648403180620e5464a80518bde31ea018c031188e325c26b800918be014464a856b07660ebc0cd8c931922315c63d854118a2016c11d81f3095a12bc047821a80a3317c0188c47192e0ebc648809f0a0608fc024cbbb03c100c60188c9718be08bc02483af1922) (ReplayFast.packedGroup 6 0x4fa024c04f17860ebc640805d18ba027c0244051805a08bc02e88c0809f013c028405d8722015e02c8c7e80a3321463e83b3191101361d78c808067135c1bb80038006008463e83af07663204642809f161a01ca001c59d07f231f431d8407075e000c6404017802e006c5a180e8802f022c026807b002e1aa421a80d9083a1b140668205200e147c19b80d70c1600cc0288026809b00b40588665038e128439686e9009a00b44b8901d11890136234802d00f100ee6db8dbe801b13d400d80ef01ce003406680b5016602b4102856300760a640a5804d14523714142404d81de003406680b3040a158c05680e709ea00ec14c801b027e07541e1855b016a2cd42f1864f01da011429084c1009a087c00c805705f2017402f8a8906863b7a02fc0f10269017627a864f0e4a03c47234057834a2894052904a8077003406682050ac613d405680b3016a03bc59a85e30c82193c076801b0076011457388f50d0e033c22687251c8e03c40b7823c8077003406682050786158c05a824d015a02cc07380ef0bc6193c076801b037a3b4c2f780cf03c20df408486d2801b178c00d800d040a158c02e8ed301da17bc11280570075017600685e301da01143438d96801b006c09f85e31986277407784f501da0384102856300ba221c0068221008a33646cd8bfd1b32020c05d400d803604fc10d81ef001a2e5c04d820306ea09da02ec01b027e27742f180ed050202d412685ef1ad2037a02bcd9700ab06641f54043811a0724051401388da268a008c245056217bc10280110af6026428e83290cd6006c009805b0bae12d4047851f0792069c0d1814903de036a019c51d0a2e19ac00d801300b6175c21a81cd096a16240a68fa500ae085404783c88023006c3358011032200cc021818302f6062c324805501b60e8460684310125015633585ef0afd010e02180108067004c2e180a100ba39da008c0110cd6006c21a800b074215fc7f080bc8023006c019801915360f7c7738fe10cd6006405080c10036004c00881590652001c2bf8baf0a3a17bc82a84b501b6043c08d854c806700cc335801b00263b9c05080c107be015429185170a3a3cfc2f79053175e036c0e880710a99015633580331dce15fa019c05f00aa00cc21b40a18c8e02762e2825e811f030425a81da8117001c05f40618ee20d4c3a340438036307201dc21d07dd00ce030820480470a4c0a88400800f0284011808b0076001c00985e700660d14021808f013a0f5422b822a813b10748158b251f161c04041852e811f178c01d404380261b142f183e0806700ec01185e70116001c00980330d8a125c1f040338076008c2f3841d0116001c22d8304804700ec2d880231fc2028404e80430066008c045803b000e004c33385af0b560bdc055861d0bfa07c4047853d015e0c5c0aa83b51112272c07289cc815f004c2fe80dd0b5e07c41288259042222aa055c03b0046059a050c08b0a5a00ea04ec08b007614b401980a1013a00b4120809f035202e2050c023011600ec00380a1040618740798b3f006902860508023011600ec13e85fd02cd0286019866705ed010e02185e70075010e045803b0086008c00380e30026403c12c824f09f6078a019c0230076186c0798f8b006500d60cd8258804700ec01a80230c92001c12a83d28047008c01ac0070026115c01d4023811600ec29680071d1a022c066803b000e008c22a847f0c4a108c3ab888702e63fac2968035076a080c2e940238c9200ec011855d0ba9008e7a6818502fa00ec35280070142094c01181c48143001c7a6817d030a03ec455402384a63a7c0928022811702bc0038f8f006501b66308c63075e31a201dc0330cd200ec003801300da1044238868880db19a40b58a870afd00ee08286670156022c036803b0142031431385fd02460d1454c8082818b063c04540a18bde00ee333800700da022c0c780a101560d140c280c501ee3c9c313802d01920bd4793802d0076194443a83ec81ef01b401680a101563c9c003808b068a06140c780c507de03261b0830107d50316793802d005e2a24313857f0be617fc17a82a701920d841f582d10356031407b89a51352264c2fc898081ef00b427486df0db203dc342887e81ef064c77a897c8193260c4c6819312e502860508a8701150286036802d01160d1405581550afe03242ff85fd01ee00bc05082a71e4e0d844c58983131217e44b940a18c8e09e405082aa81ef02ac0458345000e06140be8a990a8e065a064cafd011501b6055806d000e2d0c058c895059225b2036c08b068a02ac00380b101ee0d8478784af03da003c13e852f06c2048c01783e7164a3d2c2998f990ef627f44f5806d019103de04583451d7e319400380ab01160d141688ebf15ee049c0e1835b0dbe1b647c480f6824f2254446889319323be207bc34513b60b4475f8ef515ee27ba058c0ab13963be437387291fa2272a045c62f08fe1154392825d0156001c793820101ee049c314808b0161049e31e81530bf61804174850b138e222468b895c81ef3c9c3178455005a0dd4163838c81630dd42e640ab868e02bc0b5803387ae001e09385b1024e04a407380ab016203b405a81c90c5e2a24082834502fa06d40198007040e3c9479a8f91095a0a645734033951203b411b81330ef2199c2ff8226800f))) (q (ReplayFast.packedGroup 6 0xfc05680b301da004c22a848709fa05a430581b1012a021c1e88371003e029c0ca8df50d7608dc005802700b5004e00a8005051a0a3c00080b5069a039c07780ed0036002477f82e1001e095c00681d5062a00ec14b80751d3d003e0768036801b000400a80b5000a0d34146800904320a3c07380ef015a02cc14080ed00360dec12b808702620cc40b286110426083c2f7845f04c1002600a816903620a24043801f02c5001600285e7000a005405a800108a21112002c015015a03b400d80051b2e11147028dfb18222a7c5868b3500b203046fe85e9039e380a002c0150166050405680ed046e0dec04380e7016a03bc01f8001001200140068455043210940b4827f1c8d003600a80b3028202b4076823706f6021c0a58045002a039c05a80ef007e002475a8001003628141d48e330dce1a740ba8957123214fc1658db0800b01ac00640018002179c002400d940a00b2003ce490025001600a8067000216c45a1803280032d0c00380ed0036001400b81110752003c00c8045003a08147b7800d07861ad400083130a12262c08988cc803f04dc024401d81da01141bc804f0cce08dc10280d3003a187c21280ef086a05fa00ec20501a6006c7be85c7002a050407780b3015a06ac38183308033003c00b8005000e006c09a82051ede00747be8a9f08f6005431183430c3e02247fd81ad0032027200ec0ed001a0f0c013400f800a013c00b8111000a001c00a80ed05ae0efc0108045046e0de433385c70536076c1de800f003e3dbc113861f05223c0400e4021877e03b47868eff077a12dc25784c31ede030c0134017800a005c02b8002802f001407682370cce013c00b8021004a01f430c83bf1e8601b2012c04f0cce19242fe861f0332089c21282db020e042c08640218c5e3d0c0044017800a03b40278045000e005400d8a29002e0d0c0204017803628a4012895514ba032c53c8f610d321b6438c8fa90876096c7a58a6e800b001c00a80ed003600cc046802d008a199c09d8343002e00840148005004a2912014cbcd0bde08d465e4021804a004a002c007005a0234010801700ca168c00a80ed0066199c09d8343008a006c51482930c1e005414080251216255452e8475005601fc0a786330c6e1a6436c86ff0646096c2958f4b0a9229bc3a0800504d21d2404883b8804b198c165891900ba129a00bc015000e199c09d8343005a023400d8047177229644a38663005500560218015002e01440298029004a011e0038a0f005a12141c4806c804b014c028801b00c627c45dc8047004900a601480538086005c029805788420664317405380a6000c0288015002e006c0038da31b320ea42a183b30cc6272c46e88850571014e0288043002a005c076801b046e199c02785c701ce03bc02b8139000e01b4054815704f6095c1a44051802a3e62021c015002e006c2d880071d6a010c77e806908de2ee401282b9008f150c2a785148087005c00385b10bce00ce0468003005b0184040402980e2005e00b8015802a01ba00bc0171b46006c00b8f1500e6366200bc5ef005a07040148077002e00ec2f38f43187e015c1ba40298036010c0148032802f03b402f8205077a005c07a402d803601e478a802d00ae03b407085e70bde01146ec8237008e014c4c5830100a101e60168f9880eb178c022407387663bf2023cdd7181234c40238dbe80a7014c8174071800e0232021c01b002a010a037c01b01f101863d98115023224da01fc03f018d016e0f083eb042d002e005805a80bf179c022403b92ea06a401d401387ae26a400980611236199402f809680c301847cc89a880bf22144c6404d80360fec20782848027017c003804d00e211b4009865f110610d44ca88cd134201bc3514071968626aa009c05f0026018439a40138026013402f846d00c201c405a896c80e3006c4ca88cd13520ad40af81bf0a2a3c740a286390dc61b944cc868f0e2e1cdc1328573025610d44d080850851018605a801680bf0bac02ec05d00be11d41fe804f1335017e48c805d88aa1d9423385ff048d014e767823504622f8a019c0530065011e1168046809f16c40274053802a19ca021c02d01d501063928fac807b146c70a403985e201d2014cb430c1e005c016901d0dc61a3c014889505fa04bc58789f70e362752014c01b005205e2019c02d16ce237a00ac029002e033459e820d1f220d040768033008a06e400a40338052005c0668b3d041a0d0406a8029000e03b400b80cd00723e42014c029005a2e6a014c03d002e033459e820d1f220d040768029047e0112014c0ed007a005c0668b3d04163e441a0804315ca00cc12c804100a603441a080290206056405b8143023e11f422540538682033407680171f2200cc01c404381da00f400b80cd167a082c01681c9008610d482980608087072401e80ed005a10d40c680d9004d00ce2f480330bae045a01cc03904b100f60688043052600f400b80cd167a082c068834100a6072c21b4053805a038415c811500a6000a02bcf270a5a061a005c00d0015014667382ef1b25008e01182a8809f199c19040138466004c4d3404d8fd626ac239899a809304cc1e840338936016a001cc7d19120134001804f09262f0c643839500661bbc3388c5d06fe015a001c04f1786000c1d78c8118ba014462280490022) (q (ReplayFast.packedGroup 4 0x8dc001802f0eee3eb41a6811c8007003407680050b8e08dc009800b0c9e000400a801b0d9e000c7d6834d000e365a001c015001200640f580050b8e002c007801301da003411b80170016000c02683ba8033004c0f98008802f0014327863f0b8e055427f81af0261004e00a80b5003203b400680450036004c00180171c2200f46cc8e130ad627a200cc0ed000a191c31f800d008a00c4004804b002a079c2c9830b034207ec83d40178012005400680ed008a004c001828f1c0e30446ed8e03072a00e2009c009002a0794007c12101fe03f4043400d800a193c323816680130014327864701da002401a82228013001432786470016059c004400b816a0052004c0050c9e000400a80ed0b8e08dc16280b30d9e166c1a68fad002a02cc2cd819900aa013400140058002005407380ef016a00fc002834d051a002c25784bf0986182401182bb07a2004c0048219001a003c001804d1b3d003e006800b097e03bc0738001002a02d4002834d051a12bc01184c30c120aec1e88013051e03b412c81350bd206ca006c00f0002005405a8005069a0a3407380ef001612fc25780230986182415d83d1002602b4059837b010e0c9c0068160802700041a680ed090e13f40b4826302120404619400b802a0014146828f000202d41a680e701de) (ReplayFast.packedGroup 0 0x883d7000a175c006800b0026001432786470c7e000400a80ed0b8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23258 : (runProg 6 (evenMask 217) (s23258,get4 s23258 0) p23258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h30 h32 h38 h70 h76 h88 h90 h96 h98 h100 h102 h104 h108 h112 h118 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s23258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4284,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,(R Z5414 u112 112),Z935,Z935⟩,⟨Z2144,(R (R Z6796 u88 88) u98 98),Z2144,Z2144⟩,⟨(R u127 Z3154 127),(R (R Z7639 u28 28) u30 30),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z179,(R Z4774 u100 100),Z179,Z179⟩,⟨Z1076,(R Z5915 u98 98),Z1076,Z1076⟩,⟨Z2393,(R Z7110 u28 28),Z2393,Z2393⟩,⟨Z3392,Z7805,Z3392,Z3392⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5017 u76 76) u100 100) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z6282,Z1369,Z1369⟩,⟨(R u113 Z2634 113),(R (R Z7238 u30 30) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3682⟩,⟨⟨Z707,Z5219,Z707,Z707⟩,⟨Z1789,(R Z6534 u98 98),Z1789,Z1789⟩,⟨Z2912,(R Z7443 u30 30),Z2912,Z2912⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4354 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,Z5491,Z970,Z970⟩,⟨(R u108 Z2175 108),(R Z6830 u30 30),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3215,(R Z7663 u28 28),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z232 65),(R Z4803 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,Z6018,Z1168,Z1168⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7133 u98 98),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3460⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5078 u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z6358 u30 30) u88 88),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u124 Z2688 124),(R Z7290 u118 118),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3758⟩,⟨⟨(R u79 Z743 79),(R Z5299 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,Z6616,Z1897,Z1897⟩,⟨Z2984,(R (R Z7509 u28 28) u88 88),Z2984,Z2984⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4468,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,(R (R Z5573 u90 90) u112 112),Z1004,Z1004⟩,⟨Z2329,(R Z6883 u118 118),Z2329,Z2329⟩,⟨(R u127 Z3250 127),(R (R Z7703 u30 30) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R Z4918 u76 76),(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨(R u32 Z1193 32),Z6138,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u113 Z2535 113),(R Z7172 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3517⟩,⟨⟨(R Z586 u28 28),(R (R Z5153 u100 100) u112 112),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1534,Z6418,Z1534,Z1534⟩,⟨Z2768,(R (R Z7343 u30 30) u98 98),Z2768,Z2768⟩,Z3810⟩,⟨⟨(R u15 Z765 15),(R Z5328 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2007 104),Z6735,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7530 u88 88) u98 98),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z4168⟩⟩,⟨⟨⟨Z139,(R Z4659 u112 112),Z139,Z139⟩,⟨Z1032,(R (R Z5764 u100 100) u112 112),Z1032,Z1032⟩,⟨(R u38 Z2356 38),(R (R Z7085 u88 88) u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3272 63),(R Z7740 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z353,(R Z4951 u76 76),Z353,Z353⟩,⟨Z1280,(R Z6194 u98 98),Z1280,Z1280⟩,⟨(R u113 Z2569 113),(R Z7207 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3615⟩,⟨⟨(R u79 Z656 79),Z5196,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 (R (R Z1630 u30 30) u31 31) 32),(R Z6472 u28 28),(R u32 (R (R Z1630 u30 30) u31 31) 32),(R u32 (R (R Z1630 u30 30) u31 31) 32)⟩,⟨(R u127 Z2850 127),(R Z7397 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3874⟩,⟨⟨Z888,(R Z5377 u100 100),Z888,Z888⟩,⟨Z2108,Z6761,Z2108,Z2108⟩,⟨(R u124 Z3110 124),(R Z7577 u28 28),(R u124 Z3110 124),(R u124 Z3110 124)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4298 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z948,(R Z5428 u90 90),Z948,Z948⟩,⟨Z2154,(R (R Z6804 u88 88) u118 118),Z2154,Z2154⟩,⟨(R u127 Z3165 127),(R (R Z7643 u28 28) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4785 u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1089,Z5966,Z1089,Z1089⟩,⟨(R Z2399 u102 102),(R (R Z7116 u28 28) u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3420,Z7839,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5043 u76 76) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R Z6302 u28 28),Z1381,Z1381⟩,⟨Z2666,(R Z7245 u30 30),Z2666,Z2666⟩,Z3688⟩,⟨⟨(R u70 Z714 70),(R Z5230 u90 90),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1814 u100 100),(R Z6554 u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2940 113),Z7458,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4366,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R Z5503 u112 112),Z976,Z976⟩,⟨(R Z2214 u44 44),(R (R Z6837 u30 30) u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3225 u118 118),(R Z7682 u28 28),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4823 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),Z6104,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2515 49),Z7142,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3467⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5088 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1481,(R Z6370 u88 88),Z1481,Z1481⟩,⟨(R u49 Z2706 49),(R (R Z7309 u30 30) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3762⟩,⟨⟨(R u79 Z749 79),(R Z5307 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1920 u102 102),Z6626,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2990,(R (R Z7513 u30 30) u88 88),Z2990,Z2990⟩,(R (R Z4068 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4502,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1011,Z5591,Z1011,Z1011⟩,⟨Z2341,(R Z7043 u98 98),Z2341,Z2341⟩,⟨(R u127 Z3254 127),(R Z7711 u30 30),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4923 u76 76) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 Z1199 32),(R Z6162 u118 118),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u113 Z2540 113),(R Z7178 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3536⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z5175,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6442 u118 118),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2775,(R (R Z7351 u30 30) u118 118),Z2775,Z2775⟩,Z3829⟩,⟨⟨(R u79 Z786 79),(R Z5335 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,Z6739,Z2029,Z2029⟩,⟨(R u127 Z3056 127),(R Z7542 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4189⟩⟩,⟨⟨⟨Z155,Z4692,Z155,Z155⟩,⟨Z1046,(R (R Z5779 u100 100) u112 112),Z1046,Z1046⟩,⟨Z2360,(R (R Z7093 u88 88) u118 118),Z2360,Z2360⟩,⟨(R u127 Z3292 127),(R Z7755 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4958 u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1286 u90 90),Z6218,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2594,(R Z7214 u88 88),Z2594,Z2594⟩,Z3619⟩,⟨⟨(R u79 Z660 79),Z5202,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6488 u28 28) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2860,(R Z7402 u88 88),Z2860,Z2860⟩,Z3881⟩,⟨⟨Z906,Z5390,Z906,Z906⟩,⟨Z2116,(R Z6767 u28 28),Z2116,Z2116⟩,⟨(R u124 (R u108 Z3114 108) 124),(R Z7594 u98 98),(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩,(R Z4240 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4303,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z953,Z5447,Z953,Z953⟩,⟨(R Z2158 u44 44),(R (R Z6818 u28 28) u30 30),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3188,(R (R Z7649 u28 28) u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z206 1),Z4792,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5982 u28 28),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7120 u30 30),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3436⟩,⟨⟨Z459,Z5058,Z459,Z459⟩,⟨Z1390,Z6318,Z1390,Z1390⟩,⟨(R Z2671 u60 60),(R Z7253 u98 98),(R Z2671 u60 60),(R Z2671 u60 60)⟩,Z3708⟩,⟨⟨Z720,(R Z5254 u112 112),Z720,Z720⟩,⟨Z1822,(R (R Z6564 u98 98) u118 118),Z1822,Z1822⟩,⟨(R u113 Z2952 113),(R (R Z7490 u30 30) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4400 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,(R (R Z5517 u90 90) u112 112),Z983,Z983⟩,⟨(R u108 Z2224 108),(R Z6847 u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3229 u118 118),(R (R Z7688 u30 30) u98 98),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4865 u100 100),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1185,Z6118,Z1185,Z1185⟩,⟨(R u113 Z2527 113),(R Z7150 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3493⟩,⟨⟨(R u15 Z531 15),Z5101,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R (R Z6394 u88 88) u118 118),Z1491,Z1491⟩,⟨(R u113 Z2739 113),(R (R Z7318 u88 88) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3767⟩,⟨⟨(R u79 Z753 79),Z5314,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1932 38),Z6690,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u124 Z3003 124),(R (R (R Z7520 u30 30) u88 88) u118 118),(R u124 Z3003 124),(R u124 Z3003 124)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4574 u100 100) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1018 u88 88),(R (R Z5613 u100 100) u112 112),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2345,(R Z7057 u30 30),Z2345,Z2345⟩,⟨(R u127 Z3258 127),(R (R Z7730 u30 30) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4937 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1235,Z6174,Z1235,Z1235⟩,⟨(R u49 Z2544 49),(R Z7191 u30 30),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3553⟩,⟨⟨(R u15 Z622 15),Z5184,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1551 u90 90),(R (R Z6452 u28 28) u30 30),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u63 Z2826 63),(R Z7361 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5342 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6748,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u124 Z3099 124),(R Z7561 u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩,Z4196⟩⟩,⟨⟨⟨Z160,(R Z4720 u112 112),Z160,Z160⟩,⟨Z1053,(R Z5843 u112 112),Z1053,Z1053⟩,⟨Z2364,(R Z7097 u98 98),Z2364,Z2364⟩,⟨Z3320,(R Z7765 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4962 u76 76) u112 112),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1298,Z6232,Z1298,Z1298⟩,⟨(R u49 Z2609 49),Z7218,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3639⟩,⟨⟨(R Z693 u6 6),Z5207,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6498 u30 30),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2880 u40 40),Z7422,(R Z2880 u40 40),(R Z2880 u40 40)⟩,(R Z3974 u76 76)⟩,⟨⟨Z913,(R Z5399 u112 112),Z913,Z913⟩,⟨Z2131,(R Z6782 u30 30),Z2131,Z2131⟩,⟨(R u124 Z3119 124),Z7622,(R u124 Z3119 124),(R u124 Z3119 124)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z965,(R (R Z5469 u100 100) u112 112),Z965,Z965⟩,⟨Z2168,(R Z6825 u28 28),Z2168,Z2168⟩,⟨(R Z3203 u30 30),(R Z7654 u28 28),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4798,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1142,Z5994,Z1142,Z1142⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7127 u30 30),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3451⟩,⟨⟨Z475,(R Z5069 u112 112),Z475,Z475⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6342 u118 118),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2680,Z7262,Z2680,Z2680⟩,Z3733⟩,⟨⟨(R u15 Z731 15),(R Z5288 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1873 38),Z6590,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2958 113),(R (R (R Z7502 u28 28) u88 88) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4046⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4418 u90 90),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z996 u28 28),(R (R Z5562 u90 90) u112 112),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2295,Z6855,Z2295,Z2295⟩,⟨(R u63 Z3241 63),(R (R (R Z7695 u30 30) u98 98) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u70 Z294 70),(R Z4905 u76 76),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1189,(R Z6126 u30 30),Z1189,Z1189⟩,⟨(R u113 Z2531 113),(R Z7168 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3500⟩,⟨⟨(R u79 Z556 79),(R Z5112 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,(R Z6406 u30 30),Z1495,Z1495⟩,⟨(R Z2750 u118 118),(R (R Z7332 u28 28) u30 30),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3793⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5323 u112 112),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z2001 u40 40),(R Z6702 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3018,(R (R Z7525 u88 88) u98 98),Z3018,Z3018⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4588 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1022 u88 88),(R Z5689 u112 112),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u38 Z2350 38),Z7081,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3263 127),(R Z7735 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4945 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1254,(R Z6186 u28 28),Z1254,Z1254⟩,⟨(R u49 Z2548 49),(R (R Z7203 u28 28) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3589⟩,⟨⟨(R u79 Z645 79),Z5191,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6460 u28 28),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2841 127),Z7385,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5351,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,(R Z6752 u28 28),Z2083,Z2083⟩,⟨(R u124 Z3106 124),(R (R Z7566 u88 88) u118 118),(R u124 Z3106 124),(R u124 Z3106 124)⟩,Z4206⟩⟩,⟨⟨⟨Z165,Z4768,Z165,Z165⟩,⟨Z1071,(R Z5863 u112 112),Z1071,Z1071⟩,⟨(R u38 Z2368 38),Z7106,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3351,Z7772,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1357,(R Z6250 u30 30),Z1357,Z1357⟩,⟨(R u113 Z2623 113),(R (R Z7228 u28 28) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3649⟩,⟨⟨(R (R Z697 u6 6) u30 30),(R Z5212 u100 100),(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨Z1765,(R Z6522 u30 30),Z1765,Z1765⟩,⟨(R Z2885 u40 40),(R Z7436 u30 30),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3984⟩,⟨⟨Z922,Z5407,Z922,Z922⟩,⟨Z2136,(R Z6791 u118 118),Z2136,Z2136⟩,⟨(R u63 Z3140 63),(R Z7632 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4286,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,Z5416,Z938,Z938⟩,⟨Z2145,(R Z6797 u88 88),Z2145,Z2145⟩,⟨(R u127 Z3162 127),(R (R Z7640 u28 28) u30 30),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4780 u112 112),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1077,Z5951,Z1077,Z1077⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7112 u28 28),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3395,Z7812,Z3395,Z3395⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5032 u76 76) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z6290,Z1370,Z1370⟩,⟨(R u113 Z2635 113),(R Z7239 u30 30),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3683⟩,⟨⟨(R u70 Z708 70),(R Z5223 u90 90),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1809,(R Z6538 u98 98),Z1809,Z1809⟩,⟨(R u49 Z2920 49),(R Z7444 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4356 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,Z5493,Z971,Z971⟩,⟨Z2181,(R Z6831 u30 30),Z2181,Z2181⟩,⟨Z3219,(R Z7664 u28 28),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z233 65),(R Z4809 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1171,(R Z6022 u118 118),Z1171,Z1171⟩,⟨(R u49 Z2509 49),(R Z7134 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3462⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5081,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z6359 u30 30) u88 88),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u124 Z2691 124),Z7291,(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3759⟩,⟨⟨(R u79 Z744 79),(R Z5303 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,Z6618,Z1912,Z1912⟩,⟨Z2985,(R (R (R Z7510 u28 28) u88 88) u118 118),Z2985,Z2985⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4476 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1005,(R (R Z5577 u90 90) u112 112),Z1005,Z1005⟩,⟨Z2331,(R Z7039 u88 88),Z2331,Z2331⟩,⟨(R u127 Z3251 127),(R Z7708 u30 30),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),(R Z4920 u76 76),(R (R u70 Z299 70) u102 102),(R (R u70 Z299 70) u102 102)⟩,⟨(R u32 Z1196 32),Z6146,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u113 Z2536 113),(R Z7174 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3519⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5168 u112 112),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1535,Z6426,Z1535,Z1535⟩,⟨(R u38 Z2769 38),(R Z7345 u30 30),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3813⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5330 u90 90) u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u104 Z2009 104),(R Z6736 u28 28),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7535 u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4172⟩⟩,⟨⟨⟨Z141,(R Z4660 u112 112),Z141,Z141⟩,⟨Z1037,(R (R Z5770 u100 100) u112 112),Z1037,Z1037⟩,⟨(R u38 Z2357 38),(R Z7087 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7744 u98 98),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R (R Z377 u6 6) u40 40),(R (R Z4952 u76 76) u90 90),(R (R Z377 u6 6) u40 40),(R (R Z377 u6 6) u40 40)⟩,⟨(R Z1282 u90 90),Z6198,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2571 113),(R Z7211 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3616⟩,⟨⟨(R u79 Z657 79),(R Z5198 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),(R Z6478 u28 28),(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨(R u127 Z2852 127),(R (R Z7399 u28 28) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3875⟩,⟨⟨Z889,(R (R Z5378 u100 100) u112 112),Z889,Z889⟩,⟨Z2109,(R Z6762 u118 118),Z2109,Z2109⟩,⟨(R u124 (R u108 Z3111 108) 124),(R Z7584 u30 30),(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4300 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z949,Z5436,Z949,Z949⟩,⟨Z2155,(R Z6805 u88 88),Z2155,Z2155⟩,⟨(R u127 Z3166 127),(R (R Z7644 u28 28) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4786,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u70 Z1108 70),Z5970,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7117 u28 28),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3432,(R Z7852 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5051 u76 76) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R Z6306 u30 30),Z1382,Z1382⟩,⟨(R Z2668 u60 60),(R (R Z7246 u30 30) u118 118),(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3697⟩,⟨⟨(R u70 Z715 70),(R (R Z5231 u90 90) u112 112),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1815 u100 100),(R Z6556 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2943 113),(R Z7459 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4024⟩⟩,⟨⟨⟨Z35,(R (R Z4384 u90 90) u100 100),Z35,Z35⟩,⟨Z977,(R Z5505 u112 112),Z977,Z977⟩,⟨(R u108 Z2217 108),(R Z6844 u98 98),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3226,(R (R Z7683 u28 28) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u70 Z275 70),Z4835,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1180 u88 88),Z6106,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2524 49),Z7144,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩,⟨⟨Z512,Z5095,Z512,Z512⟩,⟨Z1482,(R Z6378 u88 88),Z1482,Z1482⟩,⟨(R u49 Z2707 49),(R (R Z7310 u88 88) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3763⟩,⟨⟨(R u79 Z750 79),(R Z5309 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1922 u102 102),Z6662,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u124 Z2992 124),(R (R Z7514 u30 30) u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4560 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1012,(R Z5594 u112 112),Z1012,Z1012⟩,⟨Z2342,Z7044,Z2342,Z2342⟩,⟨(R u127 Z3255 127),(R (R Z7721 u30 30) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4930 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1200 32),Z6166,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2541,Z7185,Z2541,Z2541⟩,Z3538⟩,⟨⟨Z618,Z5177,Z618,Z618⟩,⟨(R (R Z1548 u90 90) u96 96),Z6446,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2806,(R Z7352 u30 30),Z2806,Z2806⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5336 u90 90) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2066 104),Z6745,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3057 127),(R Z7543 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4190⟩⟩,⟨⟨⟨Z156,(R Z4696 u112 112),Z156,Z156⟩,⟨Z1048,(R (R Z5783 u100 100) u112 112),Z1048,Z1048⟩,⟨Z2361,(R Z7094 u88 88),Z2361,Z2361⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7756 u98 98),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4959 u76 76),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1287,Z6222,Z1287,Z1287⟩,⟨(R u49 Z2597 49),(R Z7215 u28 28),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3620⟩,⟨⟨Z669,Z5203,Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6490 u28 28),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2872,(R Z7407 u88 88),Z2872,Z2872⟩,Z3885⟩,⟨⟨Z909,(R Z5393 u112 112),Z909,Z909⟩,⟨Z2121,(R Z6768 u30 30),Z2121,Z2121⟩,⟨(R u124 Z3115 124),(R Z7596 u98 98),(R u124 Z3115 124),(R u124 Z3115 124)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4310,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,(R Z5450 u112 112),Z960,Z960⟩,⟨(R u108 Z2163 108),(R (R Z6819 u28 28) u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3194,(R (R (R Z7650 u28 28) u98 98) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z211 1),Z4794,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1129,(R Z5984 u28 28),Z1129,Z1129⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7124 u30 30),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3437⟩,⟨⟨Z471,(R Z5059 u90 90),Z471,Z471⟩,⟨Z1392,Z6326,Z1392,Z1392⟩,⟨(R Z2672 u60 60),(R Z7254 u98 98),(R Z2672 u60 60),(R Z2672 u60 60)⟩,Z3710⟩,⟨⟨(R u15 Z726 15),Z5255,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1828,(R Z6566 u98 98),Z1828,Z1828⟩,⟨(R u113 Z2953 113),(R (R Z7499 u88 88) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4406 u90 90) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,(R Z5525 u90 90),Z986,Z986⟩,⟨Z2241,Z6848,Z2241,Z2241⟩,⟨(R u63 Z3232 63),(R (R Z7689 u30 30) u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u70 Z285 70),(R Z4898 u112 112),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1186,Z6120,Z1186,Z1186⟩,⟨(R u113 Z2528 113),Z7151,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3495⟩,⟨⟨(R u79 Z550 79),(R Z5108 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,(R Z6398 u88 88),Z1492,Z1492⟩,⟨(R u113 Z2743 113),(R Z7321 u30 30),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3771⟩,⟨⟨(R u79 Z754 79),Z5315,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1941 38),(R Z6694 u118 118),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u124 Z3005 124),(R (R Z7521 u30 30) u88 88),(R u124 Z3005 124),(R u124 Z3005 124)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4576 u100 100) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1019 u88 88),(R Z5634 u112 112),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2347,(R Z7066 u118 118),Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R Z7731 u30 30),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4938 u76 76) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1236,(R Z6178 u88 88),Z1236,Z1236⟩,⟨(R u49 Z2545 49),Z7193,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3561⟩,⟨⟨(R u15 Z632 15),Z5186,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z6454 u28 28) u98 98),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u127 Z2834 127),Z7367,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5345,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6749,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u124 (R u108 Z3100 108) 124),(R (R Z7562 u88 88) u118 118),(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩,(R Z4200 u90 90)⟩⟩,⟨⟨⟨Z161,(R Z4735 u76 76),Z161,Z161⟩,⟨Z1063,(R Z5847 u112 112),Z1063,Z1063⟩,⟨(R u38 Z2365 38),Z7098,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3323,(R (R Z7766 u98 98) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z406,(R Z4963 u76 76),Z406,Z406⟩,⟨Z1308,Z6242,Z1308,Z1308⟩,⟨(R u49 Z2610 49),Z7224,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3641⟩,⟨⟨(R Z694 u30 30),(R Z5208 u90 90),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6502 u30 30),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2882 u40 40),(R (R Z7423 u28 28) u30 30),(R Z2882 u40 40),(R Z2882 u40 40)⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z914 u90 90),Z5400,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2133,(R Z6783 u98 98),Z2133,Z2133⟩,⟨Z3124,Z7629,Z3124,Z3124⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4322,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z966,(R Z5470 u100 100),Z966,Z966⟩,⟨Z2169,(R Z6826 u28 28),Z2169,Z2169⟩,⟨Z3209,(R Z7657 u28 28),Z3209,Z3209⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4799 u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1153 u31 31),Z5998,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7128 u98 98),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3452⟩,⟨⟨Z478,Z5070,Z478,Z478⟩,⟨Z1447,Z6346,Z1447,Z1447⟩,⟨(R u124 Z2682 124),(R Z7263 u118 118),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3735⟩,⟨⟨(R u15 Z732 15),(R Z5294 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1874 38),(R Z6594 u118 118),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2961,(R (R Z7503 u28 28) u88 88),Z2961,Z2961⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4432 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,(R (R Z5568 u90 90) u112 112),Z998,Z998⟩,⟨Z2319,Z6860,Z2319,Z2319⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7696 u30 30) u98 98),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),(R Z4906 u76 76),(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨(R u32 Z1190 32),(R Z6128 u30 30),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u113 Z2532 113),Z7169,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3501⟩,⟨⟨(R u79 Z557 79),(R Z5114 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,(R Z6408 u30 30),Z1496,Z1496⟩,⟨Z2757,(R (R Z7333 u28 28) u98 98),Z2757,Z2757⟩,Z3794⟩,⟨⟨(R u15 Z762 15),Z5324,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2002 u40 40),Z6706,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3031 63),(R (R Z7527 u88 88) u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4636 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,(R Z5694 u112 112),Z1023,Z1023⟩,⟨Z2351,(R Z7082 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3266 63),(R Z7737 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4947 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1259,(R Z6188 u28 28),Z1259,Z1259⟩,⟨(R u49 Z2549 49),(R (R Z7204 u30 30) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3591⟩,⟨⟨(R u79 Z646 79),Z5193,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R Z6462 u28 28),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32)⟩,⟨(R u127 Z2846 127),Z7387,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3861⟩,⟨⟨Z864,Z5356,Z864,Z864⟩,⟨Z2086,(R Z6753 u30 30),Z2086,Z2086⟩,⟨(R u124 (R u108 Z3107 108) 124),(R (R Z7567 u28 28) u30 30),(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩,(R Z4214 u100 100)⟩⟩,⟨⟨⟨Z166,Z4769,Z166,Z166⟩,⟨Z1072,(R Z5865 u112 112),Z1072,Z1072⟩,⟨Z2380,(R (R Z7107 u28 28) u30 30),Z2380,Z2380⟩,⟨Z3352,Z7773,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4976 u76 76) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z6254 u98 98),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u113 Z2624 113),(R Z7235 u28 28),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3661⟩,⟨⟨(R u70 Z702 70),Z5215,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1770,(R (R Z6526 u30 30) u118 118),Z1770,Z1770⟩,⟨(R u104 Z2891 104),(R Z7440 u30 30),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3986⟩,⟨⟨Z925,(R Z5408 u112 112),Z925,Z925⟩,⟨Z2141,(R Z6793 u88 88),Z2141,Z2141⟩,⟨(R u127 Z3151 127),(R (R (R Z7633 u28 28) u30 30) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4274 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4292,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z939,(R Z5424 u90 90),Z939,Z939⟩,⟨Z2146,(R Z6802 u88 88),Z2146,Z2146⟩,⟨(R u127 Z3163 127),(R (R (R Z7641 u28 28) u30 30) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4781,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1080,Z5958,Z1080,Z1080⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7114 u28 28),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3397,(R Z7813 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5038 u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R Z6294 u88 88),Z1371,Z1371⟩,⟨(R u113 Z2636 113),(R Z7240 u30 30),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3684⟩,⟨⟨(R u70 Z711 70),(R (R Z5225 u90 90) u100 100),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1812 u100 100),(R Z6540 u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2921 49),(R Z7450 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4358,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R Z5495 u112 112),Z973,Z973⟩,⟨(R Z2187 u98 98),(R Z6835 u30 30),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3222,(R (R Z7665 u28 28) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z237 65),Z4810,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),Z6026,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2510 49),(R (R Z7135 u98 98) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3463⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5084 u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1478,(R (R Z6362 u88 88) u98 98),Z1478,Z1478⟩,⟨(R Z2696 u100 100),(R Z7296 u30 30),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3760⟩,⟨⟨(R u79 Z747 79),Z5304,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),(R Z6622 u118 118),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2986 u60 60),(R (R Z7511 u28 28) u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨Z88,Z4494,Z88,Z88⟩,⟨Z1006,(R (R Z5581 u90 90) u112 112),Z1006,Z1006⟩,⟨Z2338,(R Z7041 u28 28),Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R Z7709 u30 30),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z300,(R Z4921 u76 76),Z300,Z300⟩,⟨(R u32 Z1197 32),Z6154,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u113 Z2537 113),(R Z7176 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3521⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z5173,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1536,Z6434,Z1536,Z1536⟩,⟨(R u38 Z2770 38),(R Z7349 u30 30),(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3817⟩,⟨⟨(R u15 Z767 15),(R Z5332 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2010 104),(R Z6737 u30 30),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7536 u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨Z149,(R Z4680 u112 112),Z149,Z149⟩,⟨Z1038,(R Z5771 u100 100),Z1038,Z1038⟩,⟨Z2358,(R Z7089 u88 88),Z2358,Z2358⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7745 u98 98),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4953 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1283 u90 90),Z6202,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2576 113),(R Z7212 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3617⟩,⟨⟨(R u79 Z658 79),Z5200,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1659,(R Z6482 u28 28),Z1659,Z1659⟩,⟨Z2855,(R (R Z7400 u30 30) u88 88),Z2855,Z2855⟩,Z3879⟩,⟨⟨Z902,(R Z5379 u100 100),Z902,Z902⟩,⟨Z2110,Z6763,Z2110,Z2110⟩,⟨(R u124 Z3112 124),(R (R Z7586 u30 30) u118 118),(R u124 Z3112 124),(R u124 Z3112 124)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4301,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z950,(R Z5439 u112 112),Z950,Z950⟩,⟨Z2156,Z6815,Z2156,Z2156⟩,⟨Z3175,(R (R Z7646 u28 28) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4787,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u70 Z1110 70),(R Z5974 u88 88),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7118 u30 30) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3433⟩,⟨⟨(R u65 Z452 65),(R (R Z5053 u76 76) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R Z6310 u98 98),Z1388,Z1388⟩,⟨(R Z2669 u60 60),(R Z7247 u30 30),(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3704⟩,⟨⟨Z716,(R Z5232 u90 90),Z716,Z716⟩,⟨Z1817,(R Z6558 u98 98),Z1817,Z1817⟩,⟨(R u113 Z2946 113),(R Z7486 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4392 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z5507,Z980,Z980⟩,⟨(R u108 Z2218 108),(R Z6845 u98 98),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3227 u118 118),(R Z7684 u28 28),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u70 Z276 70),Z4846,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1181,Z6110,Z1181,Z1181⟩,⟨(R u113 Z2525 113),Z7148,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3489⟩,⟨⟨(R u15 Z518 15),(R Z5098 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1483,(R Z6386 u88 88),Z1483,Z1483⟩,⟨(R u49 Z2719 49),(R Z7311 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3764⟩,⟨⟨(R u79 Z751 79),Z5311,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1929 38),(R Z6666 u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u124 Z2994 124),(R (R Z7518 u30 30) u88 88),(R u124 Z2994 124),(R u124 Z2994 124)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4568 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1016,(R Z5610 u100 100),Z1016,Z1016⟩,⟨Z2343,Z7050,Z2343,Z2343⟩,⟨(R u127 Z3256 127),(R Z7727 u30 30),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4933 u76 76) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 Z1202 32),Z6168,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u49 Z2542 49),(R Z7186 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3539⟩,⟨⟨(R u15 Z620 15),(R Z5179 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6448,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u63 Z2814 63),(R Z7353 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3831⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5337 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R Z6746 u118 118),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,⟨(R u127 Z3062 127),(R (R Z7544 u88 88) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4191⟩⟩,⟨⟨⟨Z158,Z4708,Z158,Z158⟩,⟨Z1051,(R (R Z5785 u100 100) u112 112),Z1051,Z1051⟩,⟨(R u38 Z2362 38),(R Z7095 u28 28),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3317,(R Z7758 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u104 (R u70 Z392 70) 104),(R Z4960 u76 76),(R u104 (R u70 Z392 70) 104),(R u104 (R u70 Z392 70) 104)⟩,⟨Z1296,(R Z6226 u118 118),Z1296,Z1296⟩,⟨(R u49 Z2598 49),(R Z7216 u30 30),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3632⟩,⟨⟨Z671,(R Z5204 u112 112),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6492 u28 28),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2874,(R Z7408 u88 88),Z2874,Z2874⟩,Z3886⟩,⟨⟨(R Z911 u90 90),Z5396,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2125,Z6776,Z2125,Z2125⟩,⟨(R u124 (R u108 Z3116 108) 124),Z7604,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4314 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z963,Z5451,Z963,Z963⟩,⟨(R u108 Z2165 108),(R Z6820 u28 28),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3200 u30 30),(R (R Z7651 u28 28) u98 98),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4795 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1130,(R Z5986 u30 30),Z1130,Z1130⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7125 u30 30),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3439⟩,⟨⟨Z472,Z5066,Z472,Z472⟩,⟨Z1393,Z6334,Z1393,Z1393⟩,⟨(R Z2673 u60 60),(R (R Z7255 u98 98) u118 118),(R Z2673 u60 60),(R Z2673 u60 60)⟩,Z3716⟩,⟨⟨(R u15 Z727 15),(R (R Z5273 u100 100) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1834,Z6570,Z1834,Z1834⟩,⟨(R u113 Z2955 113),(R Z7500 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4408 u90 90) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R (R Z5544 u90 90) u100 100),Z989,Z989⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6853,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u63 Z3233 63),(R (R Z7693 u30 30) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u70 Z287 70),Z4902,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u32 Z1187 32),(R Z6122 u28 28),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u113 Z2529 113),Z7159,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3496⟩,⟨⟨(R u79 Z551 79),(R Z5110 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1493,(R Z6402 u28 28),Z1493,Z1493⟩,⟨(R u113 Z2744 113),Z7329,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3773⟩,⟨⟨(R u79 Z757 79),(R Z5317 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u38 (R Z1950 u6 6) 38) u40 40),(R Z6696 u118 118),(R (R u38 (R Z1950 u6 6) 38) u40 40),(R (R u38 (R Z1950 u6 6) 38) u40 40)⟩,⟨Z3008,(R (R Z7522 u88 88) u98 98),Z3008,Z3008⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4580 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1020,(R (R Z5668 u100 100) u112 112),Z1020,Z1020⟩,⟨Z2348,Z7067,Z2348,Z2348⟩,⟨(R u127 Z3260 127),(R (R Z7732 u30 30) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4942 u76 76) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1247,Z6182,Z1247,Z1247⟩,⟨(R u49 Z2546 49),Z7199,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3572⟩,⟨⟨(R u15 Z634 15),(R Z5187 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6456 u28 28) u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2837 127),Z7374,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5348 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6750 u88 88),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u124 Z3101 124),(R Z7563 u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩,Z4202⟩⟩,⟨⟨⟨Z163,(R (R Z4737 u76 76) u90 90),Z163,Z163⟩,⟨Z1064,(R Z5849 u112 112),Z1064,Z1064⟩,⟨(R u38 Z2366 38),Z7101,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3325,(R Z7767 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z411 1),(R Z4965 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1355,(R Z6246 u28 28),Z1355,Z1355⟩,⟨(R u113 Z2621 113),Z7226,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3642⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z5209,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R u38 Z1723 38),(R Z6510 u30 30),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2883 u40 40),(R (R Z7432 u28 28) u118 118),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3980⟩,⟨⟨(R Z915 u90 90),Z5402,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2134,Z6784,Z2134,Z2134⟩,⟨(R u63 Z3127 63),(R Z7630 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4332 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,(R Z5484 u112 112),Z967,Z967⟩,⟨Z2172,(R Z6828 u28 28),Z2172,Z2172⟩,⟨Z3210,(R (R Z7658 u28 28) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4800,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1154 u31 31),Z6006,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2477 u44 44),(R Z7129 u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3456⟩,⟨⟨Z483,Z5072,Z483,Z483⟩,⟨Z1464,(R Z6350 u88 88),Z1464,Z1464⟩,⟨(R u124 Z2684 124),Z7264,(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3741⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5295,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 Z1875 38),Z6598,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2965,(R (R Z7504 u28 28) u88 88),Z2965,Z2965⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4456 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R Z5569 u90 90),Z999,Z999⟩,⟨Z2326,(R Z6881 u118 118),Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R Z7701 u30 30),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R Z4914 u76 76),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R u32 Z1191 32),(R Z6130 u98 98),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u113 Z2533 113),(R Z7170 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3505⟩,⟨⟨(R Z562 u76 76),(R Z5123 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1497,(R Z6410 u98 98),Z1497,Z1497⟩,⟨(R u38 Z2761 38),(R Z7334 u28 28),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3799⟩,⟨⟨(R u15 Z763 15),Z5326,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2004 104),(R Z6710 u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3036 63),(R (R Z7528 u88 88) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4640,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1025,(R Z5702 u112 112),Z1025,Z1025⟩,⟨Z2352,(R (R Z7083 u28 28) u88 88),Z2352,Z2352⟩,⟨(R u63 Z3267 63),(R Z7738 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4948 u76 76) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1260,(R Z6190 u30 30),Z1260,Z1260⟩,⟨(R u49 Z2550 49),(R (R Z7205 u88 88) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3613⟩,⟨⟨(R u79 Z647 79),(R Z5194 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32),(R Z6464 u28 28),(R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32)⟩,⟨(R u127 Z2847 127),(R Z7395 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3866⟩,⟨⟨Z875,(R Z5374 u100 100),Z875,Z875⟩,⟨Z2099,(R Z6754 u98 98),Z2099,Z2099⟩,⟨(R u124 Z3108 124),(R (R Z7568 u28 28) u98 98),(R u124 Z3108 124),(R u124 Z3108 124)⟩,(R Z4216 u100 100)⟩⟩,⟨⟨⟨Z167,(R Z4770 u90 90),Z167,Z167⟩,⟨Z1074,(R Z5870 u112 112),Z1074,Z1074⟩,⟨Z2381,(R (R Z7108 u28 28) u98 98),Z2381,Z2381⟩,⟨Z3357,(R Z7794 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4987 u76 76) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6270,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u113 Z2632 113),(R (R Z7236 u28 28) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3672⟩,⟨⟨(R u70 Z705 70),Z5217,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1771,(R Z6530 u30 30),Z1771,Z1771⟩,⟨(R u104 Z2902 104),(R Z7441 u30 30),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3988⟩,⟨⟨Z926,Z5411,Z926,Z926⟩,⟨Z2142,(R (R Z6794 u28 28) u88 88),Z2142,Z2142⟩,⟨(R u127 Z3152 127),(R (R Z7634 u28 28) u30 30),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4276 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4294,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z940,(R (R Z5427 u90 90) u112 112),Z940,Z940⟩,⟨Z2153,(R Z6803 u88 88),Z2153,Z2153⟩,⟨(R u127 Z3164 127),(R (R Z7642 u28 28) u30 30),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z190 u100 100),Z4784,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1083,Z5962,Z1083,Z1083⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7115 u28 28),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3418,Z7816,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z447 65),(R Z5039 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,Z6298,Z1375,Z1375⟩,⟨Z2647,(R Z7244 u30 30),Z2647,Z2647⟩,Z3686⟩,⟨⟨(R u70 Z712 70),(R Z5228 u90 90),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1813 u100 100),(R Z6546 u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2932 49),(R (R Z7451 u98 98) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4012 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4360,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,(R Z5499 u112 112),Z974,Z974⟩,⟨Z2189,(R Z6836 u30 30),Z2189,Z2189⟩,⟨(R Z3224 u118 118),(R Z7677 u28 28),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z238 65),Z4812,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),Z6102,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2514 49),(R Z7136 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3465⟩,⟨⟨(R Z510 u90 90),Z5085,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1479,(R Z6366 u88 88),Z1479,Z1479⟩,⟨Z2700,(R (R Z7308 u28 28) u88 88),Z2700,Z2700⟩,Z3761⟩,⟨⟨(R u79 Z748 79),Z5306,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),(R Z6624 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2989 u60 60),(R (R (R Z7512 u30 30) u88 88) u98 98),(R Z2989 u60 60),(R Z2989 u60 60)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4498 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1010,(R (R Z5583 u90 90) u112 112),Z1010,Z1010⟩,⟨Z2339,(R Z7042 u30 30),Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R (R Z7710 u30 30) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4922 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1198,Z6158,Z1198,Z1198⟩,⟨(R u113 Z2538 113),(R Z7177 u30 30),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3525⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z5174 u112 112),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1546,Z6438,Z1546,Z1546⟩,⟨(R u38 Z2773 38),(R Z7350 u30 30),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3823⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5333 u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u104 Z2013 104),(R Z6738 u98 98),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7537 u88 88) u118 118),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,Z4188⟩⟩,⟨⟨⟨Z150,Z4684,Z150,Z150⟩,⟨Z1045,(R Z5773 u100 100),Z1045,Z1045⟩,⟨(R u38 Z2359 38),(R Z7091 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7746 u98 98) u118 118),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u104 (R u70 Z383 70) 104),(R (R Z4956 u76 76) u100 100),(R u104 (R u70 Z383 70) 104),(R u104 (R u70 Z383 70) 104)⟩,⟨(R Z1285 u90 90),Z6210,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z7213 u88 88) u118 118),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3618⟩,⟨⟨(R u79 Z659 79),Z5201,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6486 u28 28) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2859,(R (R Z7401 u88 88) u98 98),Z2859,Z2859⟩,Z3880⟩,⟨⟨Z903,(R Z5381 u100 100),Z903,Z903⟩,⟨Z2115,(R Z6765 u88 88),Z2115,Z2115⟩,⟨(R u124 (R u108 Z3113 108) 124),(R Z7587 u30 30),(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩,(R Z4238 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4302,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z951,Z5440,Z951,Z951⟩,⟨(R Z2157 u44 44),Z6817,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3177,(R (R Z7648 u28 28) u98 98),Z3177,Z3177⟩⟩,⟨⟨Z194,(R Z4789 u100 100),Z194,Z194⟩,⟨(R u70 Z1119 70),Z5978,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7119 u30 30),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3434⟩,⟨⟨Z455,Z5057,Z455,Z455⟩,⟨Z1389,Z6314,Z1389,Z1389⟩,⟨Z2670,(R Z7248 u98 98),Z2670,Z2670⟩,Z3706⟩,⟨⟨(R u70 Z717 70),(R Z5243 u112 112),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1821,(R (R Z6562 u98 98) u118 118),Z1821,Z1821⟩,⟨(R u113 Z2947 113),(R (R Z7489 u28 28) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4394 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z5514 u90 90),Z982,Z982⟩,⟨(R u108 Z2219 108),(R (R Z6846 u98 98) u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3228 u118 118),(R (R Z7685 u28 28) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u70 Z281 70),(R (R Z4864 u100 100) u112 112),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u32 Z1184 32),(R Z6114 u88 88),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u113 Z2526 113),Z7149,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3491⟩,⟨⟨(R u15 Z519 15),Z5099,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R Z6390 u88 88),Z1490,Z1490⟩,⟨(R u113 Z2738 113),(R Z7317 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3765⟩,⟨⟨(R u79 Z752 79),(R Z5313 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1930 38),Z6670,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u124 Z3002 124),(R (R Z7519 u30 30) u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4572 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1017 u88 88),(R Z5611 u100 100),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2344,Z7052,Z2344,Z2344⟩,⟨(R u127 Z3257 127),(R (R Z7728 u30 30) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4934 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1205,Z6170,Z1205,Z1205⟩,⟨(R u49 Z2543 49),(R Z7190 u28 28),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3547⟩,⟨⟨(R u15 Z621 15),(R Z5183 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1550 u96 96),(R (R Z6450 u28 28) u30 30),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u63 Z2815 63),(R Z7359 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3832⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5339 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),Z6747,(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,⟨(R u127 Z3063 127),(R Z7556 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4194⟩⟩,⟨⟨⟨Z159,(R Z4712 u112 112),Z159,Z159⟩,⟨Z1052,(R Z5832 u112 112),Z1052,Z1052⟩,⟨(R u38 Z2363 38),(R Z7096 u30 30),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3318,(R Z7763 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u104 (R u70 Z394 70) 104),(R Z4961 u76 76),(R u104 (R u70 Z394 70) 104),(R u104 (R u70 Z394 70) 104)⟩,⟨Z1297,Z6230,Z1297,Z1297⟩,⟨(R u49 Z2607 49),(R Z7217 u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3633⟩,⟨⟨(R (R Z692 u6 6) u30 30),Z5205,(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6494 u30 30) u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2877,(R Z7412 u30 30),Z2877,Z2877⟩,(R Z3934 u100 100)⟩,⟨⟨(R Z912 u90 90),Z5398,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z2130,(R Z6779 u88 88),Z2130,Z2130⟩,⟨(R u124 (R u108 Z3117 108) 124),Z7611,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4316 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z964,(R Z5466 u100 100),Z964,Z964⟩,⟨(R u108 Z2166 108),(R Z6823 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3201 u30 30),(R Z7652 u28 28),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u1 Z213 1),Z4796,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1141,(R Z5990 u98 98),Z1141,Z1141⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7126 u30 30) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3446⟩,⟨⟨Z473,Z5068,Z473,Z473⟩,⟨(R u124 Z1429 124),Z6338,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u124 Z2678 124),(R Z7256 u98 98),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3719⟩,⟨⟨(R u15 Z728 15),(R Z5274 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,Z6578,Z1871,Z1871⟩,⟨(R u113 Z2956 113),(R (R (R Z7501 u28 28) u30 30) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4412 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z995 u28 28),(R (R (R Z5547 u90 90) u100 100) u112 112),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R Z6854 u118 118),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨(R u63 Z3234 63),(R (R Z7694 u30 30) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u70 Z290 70),(R Z4904 u76 76),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1188,(R Z6124 u28 28),Z1188,Z1188⟩,⟨(R u113 Z2530 113),Z7162,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3498⟩,⟨⟨(R u79 Z555 79),(R (R Z5111 u90 90) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R Z6404 u28 28),Z1494,Z1494⟩,⟨(R u113 Z2745 113),Z7331,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3774⟩,⟨⟨(R u15 Z759 15),Z5320,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1977,Z6698,Z1977,Z1977⟩,⟨(R Z3016 u90 90),(R (R Z7523 u88 88) u98 98),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4586 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1021 u88 88),(R Z5683 u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2349,(R Z7071 u30 30),Z2349,Z2349⟩,⟨(R u127 Z3261 127),(R Z7733 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4944 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1248,Z6184,Z1248,Z1248⟩,⟨(R u49 Z2547 49),(R Z7202 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3575⟩,⟨⟨Z643,(R Z5189 u112 112),Z643,Z643⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6458 u28 28),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2840 127),Z7376,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3849⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5349,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),Z6751,(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,⟨(R u124 (R u108 Z3105 108) 124),(R (R Z7564 u88 88) u118 118),(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩,Z4204⟩⟩,⟨⟨⟨Z164,(R (R Z4741 u76 76) u100 100),Z164,Z164⟩,⟨Z1070,Z5851,Z1070,Z1070⟩,⟨Z2367,Z7104,Z2367,Z2367⟩,⟨Z3327,(R (R Z7768 u98 98) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4972 u76 76) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,(R Z6248 u28 28),Z1356,Z1356⟩,⟨(R u113 Z2622 113),(R (R Z7227 u28 28) u30 30),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3644⟩,⟨⟨(R (R Z696 u6 6) u30 30),Z5210,(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨Z1736,(R Z6518 u30 30),Z1736,Z1736⟩,⟨(R Z2884 u40 40),(R (R Z7434 u30 30) u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3982⟩,⟨⟨Z917,(R Z5404 u112 112),Z917,Z917⟩,⟨Z2135,Z6790,Z2135,Z2135⟩,⟨(R u63 Z3128 63),Z7631,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4350,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R Z5490 u112 112),Z969,Z969⟩,⟨(R u108 Z2174 108),(R (R Z6829 u30 30) u98 98),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3213,(R Z7659 u28 28),Z3213,Z3213⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4801,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1167,Z6014,Z1167,Z1167⟩,⟨(R Z2478 u40 40),(R Z7131 u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3458⟩,⟨⟨Z484,Z5073,Z484,Z484⟩,⟨Z1465,(R (R Z6354 u28 28) u88 88),Z1465,Z1465⟩,⟨Z2686,Z7269,Z2686,Z2686⟩,Z3756⟩,⟨⟨(R u79 Z742 79),Z5297,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1879 38),Z6614,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2972,(R (R Z7508 u28 28) u88 88),Z2972,Z2972⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4466,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1000,(R Z5571 u90 90),Z1000,Z1000⟩,⟨Z2328,Z6882,Z2328,Z2328⟩,⟨(R u127 Z3249 127),(R Z7702 u30 30),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),(R (R Z4917 u76 76) u112 112),(R (R u70 Z297 70) u102 102),(R (R u70 Z297 70) u102 102)⟩,⟨Z1192,Z6134,Z1192,Z1192⟩,⟨(R u113 Z2534 113),Z7171,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3510⟩,⟨⟨Z567,(R Z5150 u100 100),Z567,Z567⟩,⟨Z1499,Z6414,Z1499,Z1499⟩,⟨(R u38 Z2767 38),(R Z7340 u28 28),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3800⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5327 u90 90),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u104 Z2006 104),Z6731,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3037 63),(R (R (R Z7529 u88 88) u98 98) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4657 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,(R Z5761 u100 100),Z1031,Z1031⟩,⟨(R u38 Z2353 38),(R (R Z7084 u30 30) u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7739 u98 98) u118 118),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z349,(R Z4949 u76 76),Z349,Z349⟩,⟨Z1274,(R Z6192 u30 30),Z1274,Z1274⟩,⟨(R u49 Z2551 49),(R Z7206 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3614⟩,⟨⟨(R u79 Z648 79),Z5195,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32),(R Z6470 u28 28),(R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32)⟩,⟨(R u127 Z2849 127),Z7396,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3868⟩,⟨⟨Z887,(R Z5375 u100 100),Z887,Z887⟩,⟨Z2107,Z6755,Z2107,Z2107⟩,⟨(R u124 (R u108 Z3109 108) 124),(R (R Z7576 u28 28) u118 118),(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩,Z4224⟩⟩,⟨⟨⟨Z173,Z4772,Z173,Z173⟩,⟨Z1075,Z5887,Z1075,Z1075⟩,⟨Z2384,(R Z7109 u28 28),Z2384,Z2384⟩,⟨Z3359,Z7795,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5014 u76 76) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z6278,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u113 Z2633 113),(R Z7237 u28 28),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3680⟩,⟨⟨(R u70 Z706 70),(R Z5218 u112 112),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1788,(R Z6532 u30 30),Z1788,Z1788⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7442 u30 30) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3990⟩,⟨⟨Z934,(R Z5412 u112 112),Z934,Z934⟩,⟨Z2143,(R (R Z6795 u30 30) u88 88),Z2143,Z2143⟩,⟨(R u127 Z3153 127),(R (R Z7635 u28 28) u30 30),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4282⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23258 ok23258)
