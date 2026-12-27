import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s26964 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135014318951071772) (lf 90117) (lf 90117)) (node (lf 123156108116112) (lf 963864888726962204) (lf 123156108116112) (lf 123156108116112)) (node (lf 8929206034056095482002) (lf 118760409915460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17181942010) (lf 11408900138) (lf 17181942010) (lf 17181942010))) (node (node (lf 1138699) (lf 981897981551394894) (lf 1138699) (lf 1138699)) (node (lf 11611226252) (lf 9298167911833444024360) (lf 11611226252) (lf 11611226252)) (node (lf 17248821465) (lf 828737101985349640) (lf 17248821465) (lf 17248821465)) (node (lf 3375389) (lf 1044936275868319800) (lf 3375389) (lf 3375389))) (node (node (lf 9731956873) (lf 819749699845537808) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 981880384332185646) (lf 1515577) (lf 1515577)) (node (lf 7449976939) (lf 101164465455116) (lf 7449976939) (lf 7449976939)) (lf 3490121)) (node (node (lf 6107389979) (lf 100067101294616) (lf 6107389979) (lf 6107389979)) (node (lf 127008023109831) (lf 860280996711710732) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727597867093) (lf 101159096746020) (lf 68727597867093) (lf 68727597867093)) (lf 3359103))) (node (node (node (lf 1335435) (lf 100067102187574) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 7896134290838605381660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 134704470204565) (lf 1769663) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056383) (lf 101162317971504) (lf 2056383) (lf 2056383))) (node (node (lf 13624500363) (lf 1008926176385433690) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688745) (lf 1080963977670688822) (lf 62125695688745) (lf 62125695688745)) (node (lf 1892547) (lf 828737105475076104) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 891820485607211076) (lf 3326245) (lf 3326245))) (node (node (lf 14161207443) (lf 8264925050528321617936) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 1080963974181027894) (lf 32439015923739) (lf 32439015923739)) (node (lf 1639378441600868458) (lf 1044912086612508684) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3408215)) (node (node (lf 10477894764999764770828) (lf 1080959575597105176) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1663051) (lf 105013293056020) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 107759387836452) (lf 8121147495) (lf 8121147495)) (lf 756683904920084496))) (node (node (node (lf 10000343173) (lf 131952939393136) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 1080958479844114472) (lf 31338833158153) (lf 31338833158153)) (node (lf 9076798002144061571222) (lf 76974940848136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249050865) (lf 1098989367538040880) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537279629) (lf 837748699420622864) (lf 10537279629) (lf 10537279629)) (node (lf 12550824083) (lf 116559776251988) (lf 12550824083) (lf 12550824083)) (node (lf 7852564549) (lf 972888579313844232) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 972888583474593862) (lf 3162419) (lf 3162419))) (node (node (lf 117108525670533) (lf 8265096187314162008080) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389107741) (lf 8265123242996786741326) (lf 8389107741) (lf 8389107741)) (node (lf 16040911055) (lf 108861583835156) (lf 16040911055) (lf 16040911055)) (lf 3309923)) (node (node (lf 221199) (lf 954876376337989656) (lf 221199) (lf 221199)) (node (lf 1695823) (lf 1564710) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259515496) (lf 16375513124) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107212048367632))) (node (node (node (lf 1122313) (lf 981891933365026870) (lf 1122313) (lf 1122313)) (node (lf 10994736881380318601250) (lf 9297996775047603634216) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1126021967331868826) (lf 891787497707962376) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3375377) (lf 7453367412465659838520) (lf 3375377) (lf 3375377))) (node (node (lf 13892722831) (lf 8855139796094808195088) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 8855256906177794457646) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108016365787996358) (lf 666609713080860684) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3375425) (lf 14497235026) (lf 3375425) (lf 3375425))) (node (node (lf 14429905047) (lf 837755296490422296) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 1135039055815180400) (lf 1614019) (lf 1614019)) (node (lf 7852679219) (lf 107756703236132) (lf 7852679219) (lf 7852679219)) (lf 3277173)) (node (node (lf 1564815) (lf 131949449314328) (lf 1564815) (lf 1564815)) (node (lf 1974417) (lf 860288695843356722) (lf 1974417) (lf 1974417)) (node (lf 16846315707) (lf 12348489766) (lf 16846315707) (lf 16846315707)) (lf 131954482479128)))) (node (node (node (node (lf 155659) (lf 819747502097350696) (lf 155659) (lf 155659)) (node (lf 417827) (lf 1135001674567352348) (lf 417827) (lf 417827)) (node (lf 64327135158293) (lf 107764958199876) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056863) (lf 972878685990748202) (lf 1056863) (lf 1056863))) (node (node (lf 5033287691) (lf 113262784872526) (lf 5033287691) (lf 5033287691)) (node (lf 1433647) (lf 819750801236213806) (lf 1433647) (lf 1433647)) (node (lf 942181) (lf 118756382998536) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 107759387836476) (lf 3522845) (lf 3522845))) (node (node (lf 10805715081) (lf 963864887921655824) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136297) (lf 9298239972726016966702) (lf 66524279136297) (lf 66524279136297)) (node (lf 7449960523) (lf 7305793435686459179020) (lf 7449960523) (lf 7449960523)) (lf 3293515)) (node (node (lf 12550643867) (lf 117659287601176) (lf 12550643867) (lf 12550643867)) (node (lf 963883583311200390) (lf 105012756185100) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13724936101522781798484) (lf 118759604289572) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3506559))) (node (node (node (lf 7158066364012550996100) (lf 113261241720910) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 9298167905236374257692) (lf 26940786663461) (lf 26940786663461)) (node (lf 1098995421161226388) (lf 15570108511) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1958079) (lf 127550328635440) (lf 1958079) (lf 1958079))) (node (node (lf 1206973497100812292) (lf 1080987068958376032) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288670225) (lf 1008908582655885370) (lf 3288670225) (lf 3288670225)) (node (lf 1925283) (lf 74774038937608) (lf 1925283) (lf 1925283)) (node (lf 3260711) (lf 972892981386952772) (lf 3260711) (lf 3260711))) (node (node (lf 7748434236364146507923) (lf 7822239221555506102288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104750433446215706) (lf 8265096210403906191418) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7584211051) (lf 9932406804) (lf 7584211051) (lf 7584211051)) (lf 3391835)) (node (node (lf 86322065875085) (lf 927841584031383576) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328513094792527882) (lf 9932890132) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986798679) (lf 13288128548) (lf 7986798679) (lf 7986798679)) (lf 878297594512916496))) (node (node (node (lf 13221666949) (lf 13087637624) (lf 13221666949) (lf 13221666949)) (node (lf 57728186064937) (lf 6862972514117985091624) (lf 57728186064937) (lf 57728186064937)) (node (lf 14564376788) (lf 7305577260705321746440) (lf 14564376788) (lf 14564376788)) (node (lf 3162371) (lf 14496399408) (lf 3162371) (lf 3162371))) (node (node (lf 11610988677) (lf 981863889643962384) (lf 11610988677) (lf 11610988677)) (node (lf 133602945163411) (lf 117659287879766) (lf 133602945163411) (lf 133602945163411)) (node (lf 15638241477) (lf 945830695786921992) (lf 15638241477) (lf 15638241477)) (node (lf 3309875) (lf 1044953874094161990) (lf 3309875) (lf 3309875))) (node (node (lf 1237015) (lf 8855401004873196158992) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 1008919574282502222) (lf 1564847) (lf 1564847)) (node (lf 1974385) (lf 972892978165727252) (lf 1974385) (lf 1974385)) (lf 3244397)) (node (node (lf 778255) (lf 1080977167783411736) (lf 778255) (lf 778255)) (node (lf 12322920488879339913230) (lf 12819185706) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13872528070710125199416) (lf 93461709930534) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 13087637528))) (node (node (node (lf 1677860873) (lf 107214598504502) (lf 1677860873) (lf 1677860873)) (node (lf 96218878664843) (lf 927833890268758056) (lf 96218878664843) (lf 96218878664843)) (node (lf 778331) (lf 1098953083654012936) (lf 778331) (lf 778331)) (node (lf 3522833) (lf 882806689282687032) (lf 3522833) (lf 3522833))) (node (node (lf 13892706439) (lf 6420223621556246741008) (lf 13892706439) (lf 13892706439)) (node (lf 65424633258007) (lf 837765196256067630) (lf 65424633258007) (lf 65424633258007)) (node (lf 7584161833) (lf 118756651335692) (lf 7584161833) (lf 7584161833)) (node (lf 3506497) (lf 127557442535506) (lf 3506497) (lf 3506497))) (node (node (lf 84626873552489231146975240) (lf 85769960259608) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1613893) (lf 107764958093380) (lf 1613893) (lf 1613893)) (node (lf 16577896691) (lf 7248068644) (lf 16577896691) (lf 16577896691)) (lf 3408249)) (node (node (lf 2214830097) (lf 6420223628153316507676) (lf 2214830097) (lf 2214830097)) (node (lf 63228026200147) (lf 882810542673657912) (lf 63228026200147) (lf 63228026200147)) (node (lf 9298289549712696230074) (lf 118760409694246) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 756694358065217564)))) (node (node (node (node (lf 1204357) (lf 1080956277062172707) (lf 1204357) (lf 1204357)) (node (lf 1315106069458231330) (lf 7600878299267658596380) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 134704738771155) (lf 118760812568650) (lf 134704738771155) (lf 134704738771155)) (node (lf 974959) (lf 11945787440) (lf 974959) (lf 974959))) (node (node (lf 9597722763) (lf 1008922877850550356) (lf 9597722763) (lf 9597722763)) (node (lf 11142328842871013457934) (lf 963865989312331822) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 106994141370981130044981282) (lf 1098953083654111240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 1098993765584617532) (lf 3473695) (lf 3473695))) (node (node (lf 5570224147) (lf 94567664648208) (lf 5570224147) (lf 5570224147)) (node (lf 8120639513) (lf 927841586850152502) (lf 8120639513) (lf 8120639513)) (node (lf 16846250187) (lf 891789699281633292) (lf 16846250187) (lf 16846250187)) (lf 3457359)) (node (node (lf 12550627467) (lf 138550008840216) (lf 12550627467) (lf 12550627467)) (node (lf 4765294601) (lf 12818939916) (lf 4765294601) (lf 4765294601)) (node (lf 16443662549) (lf 1098979471933243428) (lf 16443662549) (lf 16443662549)) (lf 123158389325859))) (node (node (node (lf 4630585349) (lf 117659288232022) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061863) (lf 783720904437121064) (lf 31339370061863) (lf 31339370061863)) (node (lf 12618104422856248672278) (lf 16376127604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658067553) (lf 1044942872669356080) (lf 8658067553) (lf 8658067553))) (node (node (lf 86321394720907) (lf 131954482544752) (lf 86321394720907) (lf 86321394720907)) (node (lf 11216124826914795094032) (lf 954876382243618894) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1876069) (lf 107761266884616) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 118760410021956) (lf 3195179) (lf 3195179))) (node (node (lf 46731190542357) (lf 9297978747454954586128) (lf 46731190542357) (lf 46731190542357)) (node (lf 855786745484361882) (lf 1080966173204283450) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7449927727) (lf 9932505108) (lf 7449927727) (lf 7449927727)) (lf 3408225)) (node (node (lf 87971467575444) (lf 1008906378532012056) (lf 87971467575444) (lf 87971467575444)) (node (lf 15772377291) (lf 12818186276) (lf 15772377291) (lf 15772377291)) (node (lf 16577880247) (lf 118761349333028) (lf 16577880247) (lf 16577880247)) (lf 963859940119330832))) (node (node (node (lf 4764803079) (lf 1008913530592428078) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160329) (lf 8264925063722461151272) (lf 128105521160329) (lf 128105521160329)) (node (lf 12765696389844703002650) (lf 8559955857719852957704) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293443) (lf 16375513136) (lf 3293443) (lf 3293443))) (node (node (lf 3154255887) (lf 1134986279256260624) (lf 3154255887) (lf 3154255887)) (node (lf 16443138197) (lf 1080987067414872160) (lf 16443138197) (lf 16443138197)) (node (lf 7047274567) (lf 118756383490056) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 13288439878) (lf 3506487) (lf 3506487))) (node (node (lf 5838675991) (lf 9298167898639304491024) (lf 5838675991) (lf 5838675991)) (node (lf 1441222253529727008) (lf 1135023662652391508) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 13577380161132323242088) (lf 118757188796436) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3285391)) (node (node (lf 1319055) (lf 116556286296088) (lf 1319055) (lf 1319055)) (node (lf 8781650092016033906830) (lf 107764957872176) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615707) (lf 4026925094) (lf 8389615707) (lf 8389615707)) (lf 107214866432024))) (node (node (node (lf 92918464454791) (lf 981891933633462330) (lf 92918464454791) (lf 92918464454791)) (node (lf 102816082649227) (lf 954855488033030184) (lf 102816082649227) (lf 102816082649227)) (node (lf 1827035) (lf 882780298319020040) (lf 1827035) (lf 1827035)) (node (lf 3293461) (lf 972888582535069752) (lf 3293461) (lf 3293461))) (node (node (lf 26939175854093) (lf 7822176171160722800656) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957911) (lf 927837188803641390) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506789388457) (lf 76973062012940) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227973) (lf 1769580) (lf 3227973) (lf 3227973))) (node (node (lf 10330428900450345598984) (lf 819747494782369816) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1026937276495052932) (lf 105012487553032) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577880275) (lf 11408850980) (lf 16577880275) (lf 16577880275)) (lf 3539321)) (node (node (lf 270361) (lf 8264898035527627112476) (lf 270361) (lf 270361)) (node (lf 120410953392339) (lf 1098983324787834936) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926889492541) (lf 118760543928358) (lf 70926889492541) (lf 70926889492541)) (lf 878301993364799516)))) (node (node (node (node (lf 1204359) (lf 92367030345768) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 7822257242551085383708) (lf 30239724216359) (lf 30239724216359)) (node (lf 134704470319253) (lf 111063493083210) (lf 134704470319253) (lf 134704470319253)) (node (lf 2105583) (lf 909828284765110320) (lf 2105583) (lf 2105583))) (node (node (lf 11476787339) (lf 1008923977362178134) (lf 11476787339) (lf 11476787339)) (node (lf 130854635823274) (lf 1135002775152721966) (lf 130854635823274) (lf 130854635823274)) (node (lf 1876163) (lf 7453313342881852227592) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 127550597431356) (lf 3195173) (lf 3195173))) (node (node (lf 10403094675) (lf 7600842263873569800208) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 8265123229802647207990) (lf 1531963) (lf 1531963)) (node (lf 68727060930667) (lf 1044953870201847820) (lf 68727060930667) (lf 68727060930667)) (lf 3293523)) (node (node (lf 1286173) (lf 954858784151683096) (lf 1286173) (lf 1286173)) (node (lf 180324605132808) (lf 1098983321835044876) (lf 180324605132808) (lf 180324605132808)) (node (lf 16443547861) (lf 891820483057057828) (lf 16443547861) (lf 16443547861)) (lf 89619861536784))) (node (node (node (lf 2483200005) (lf 123156846370912) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 954857690277511208) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311441748119) (lf 630578717843881992) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056889) (lf 1044943972181000240) (lf 1056889) (lf 1056889))) (node (node (lf 11610988683) (lf 756683904919994384) (lf 11610988683) (lf 11610988683)) (node (lf 11289920815357025861650) (lf 113261241368654) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7047258149) (lf 972886380290555912) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 134153572876356) (lf 3359023) (lf 3359023))) (node (node (lf 10537312403) (lf 8043708236831480463376) (lf 10537312403) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 8043744299713359953998) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175194319) (lf 972885281584218132) (lf 16175194319) (lf 16175194319)) (lf 3514795)) (node (node (lf 270359) (lf 1008908577555300376) (lf 270359) (lf 270359)) (node (lf 1663117) (lf 1564708) (lf 1663117) (lf 1663117)) (node (lf 1112522164304265398) (lf 14496399396) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 1008913528579162128))) (node (node (node (lf 13355786375) (lf 1135014320159031342) (lf 13355786375) (lf 13355786375)) (node (lf 127555698237576) (lf 8855256902879259574312) (lf 127555698237576) (lf 127555698237576)) (node (lf 138003407855771) (lf 74770012209160) (lf 138003407855771) (lf 138003407855771)) (node (lf 3244301) (lf 891813885987225656) (lf 3244301) (lf 3244301))) (node (node (lf 5301985295) (lf 6715317483540607893520) (lf 5301985295) (lf 5301985295)) (node (lf 134152768077972) (lf 1135039059036438640) (lf 134152768077972) (lf 134152768077972)) (node (lf 16577798375) (lf 134149546344456) (lf 16577798375) (lf 16577798375)) (node (lf 3506491) (lf 115462277578826) (lf 3506491) (lf 3506491))) (node (node (lf 12282159251) (lf 756690501989793816) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 1008926171352268890) (lf 565315) (lf 565315)) (node (lf 17248952553) (lf 134150351650836) (lf 17248952553) (lf 17248952553)) (lf 3482023)) (node (node (lf 1564827) (lf 1008926169741606936) (lf 1564827) (lf 1564827)) (node (lf 16175079631) (lf 778288) (lf 16175079631) (lf 16175079631)) (node (lf 16980599019) (lf 127550328537126) (lf 16980599019) (lf 16980599019)) (lf 117660831105048))) (node (node (node (lf 756683911430455428) (lf 1135009371618508858) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913990596238000266) (lf 8855419032465845207080) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 193522637217886) (lf 74774038757384) (lf 193522637217886) (lf 193522637217886)) (node (lf 3473689) (lf 1044953873154637880) (lf 3473689) (lf 3473689))) (node (node (lf 10035244966473436872716) (lf 8855193839290336739344) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1107989974287311026) (lf 954858786567913518) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 128108541542568) (lf 1044912086343614476) (lf 128108541542568) (lf 128108541542568)) (node (lf 3342663) (lf 15570141288) (lf 3342663) (lf 3342663))) (node (node (lf 1946378251) (lf 1080956277062172696) (lf 1946378251) (lf 1946378251)) (node (lf 5302181895) (lf 9127583752) (lf 5302181895) (lf 5302181895)) (node (lf 2007157) (lf 14495907876) (lf 2007157) (lf 2007157)) (lf 3391869)) (node (node (lf 794657) (lf 783720903631814684) (lf 794657) (lf 794657)) (node (lf 120410953375891) (lf 12818677820) (lf 120410953375891) (lf 120410953375891)) (node (lf 14020102025499227553852) (lf 127550597431334) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 963877533110681628))))) (node (node (node (node (node (lf 155653) (lf 94569275613224) (lf 155653) (lf 155653)) (node (lf 303139) (lf 1008900885000749084) (lf 303139) (lf 303139)) (node (lf 1744981) (lf 13154902084) (lf 1744981) (lf 1744981)) (node (lf 16980590836) (lf 1044928579018031146) (lf 16980590836) (lf 16980590836))) (node (node (lf 1006739467) (lf 1008919577168183374) (lf 1006739467) (lf 1006739467)) (node (lf 11611226252) (lf 1080956277599633448) (lf 11611226252) (lf 11611226252)) (node (lf 15101272225) (lf 74770817613832) (lf 15101272225) (lf 15101272225)) (node (lf 3391773) (lf 909834881834975292) (lf 3391773) (lf 3391773))) (node (node (lf 88520417976457) (lf 837764098355052560) (lf 88520417976457) (lf 88520417976457)) (node (lf 3825655849) (lf 8855446057362144362542) (lf 3825655849) (lf 3825655849)) (node (lf 8255283307) (lf 8560117989505461846028) (lf 8255283307) (lf 8255283307)) (lf 3539273)) (node (node (lf 85232590957988797898440714) (lf 102266124582936) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 118211393151111) (lf 105012756086796) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528306045013) (lf 882806686598234148) (lf 66528306045013) (lf 66528306045013)) (lf 3383707))) (node (node (node (lf 1597579) (lf 107214598930486) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 9298086840443081441308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1098997070630109380) (lf 1769567) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023663) (lf 107756703416368) (lf 2023663) (lf 2023663))) (node (node (lf 7453250302387237781643) (lf 1080983770423492698) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719377) (lf 100067101835318) (lf 3288719377) (lf 3288719377)) (node (lf 1892515) (lf 118756383096840) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 9002902928456405270596) (lf 3162407) (lf 3162407))) (node (node (lf 12013756563) (lf 8855220860888101011472) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949035) (lf 9298239977124063477814) (lf 67623924949035) (lf 67623924949035)) (node (lf 1639378441399517284) (lf 1098955282677858316) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424599)) (node (node (lf 10478020867438799962132) (lf 95665565057048) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 58829979639883) (lf 882810540257738772) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147479) (lf 1098986069003108388) (lf 8121147479) (lf 8121147479)) (lf 756694357259911184))) (node (node (node (lf 13221568645) (lf 131952938975299) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 94569275260968) (lf 57728185999397) (lf 57728185999397)) (node (lf 9076798002144061472918) (lf 9002641686692668473352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249050849) (lf 14093533232) (lf 17249050849) (lf 17249050849))) (node (node (lf 11611021453) (lf 927820693310210064) (lf 11611021453) (lf 11611021453)) (node (lf 16308986035) (lf 1135023665873649748) (lf 16308986035) (lf 16308986035)) (node (lf 7852564517) (lf 111059801817096) (lf 7852564517) (lf 7852564517)) (node (lf 3195187) (lf 972892981521170502) (lf 3195187) (lf 3195187))) (node (node (lf 14295474325) (lf 8855391997673941401616) (lf 14295474325) (lf 14295474325)) (node (lf 1423205656064114716) (lf 8855419053356566134862) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16040911023) (lf 8560181044298291658772) (lf 16040911023) (lf 16040911023)) (lf 3342691)) (node (node (lf 778267) (lf 963883575726948376) (lf 778267) (lf 778267)) (node (lf 61028197556295) (lf 778278) (lf 61028197556295) (lf 61028197556295)) (node (lf 13872528070710259515448) (lf 127550597431332) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1135014318145765392))) (node (node (node (lf 13745036271623) (lf 1008913531129298998) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736874783047434250) (lf 8043708250025619996712) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1126021967331803290) (lf 118756382900232) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3440913) (lf 972885284000137272) (lf 3440913) (lf 3440913))) (node (node (lf 11745222795) (lf 702640714760290320) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 819750797746552878) (lf 31339772698647) (lf 31339772698647)) (node (lf 1908841) (lf 972858892767887372) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 1044953874899468370) (lf 3408193) (lf 3408193))) (node (node (lf 963870385950048390) (lf 927827290380009496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 105012756471820) (lf 1630403) (lf 1630403)) (node (lf 7986896947) (lf 14495825956) (lf 7986896947) (lf 7986896947)) (lf 3309941)) (node (node (lf 8191210140627507527822) (lf 1135039055815114776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131956429406352) (lf 882810542271004722) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846250203) (lf 491558) (lf 16846250203) (lf 16846250203)) (lf 10939727896)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837761900606865448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 7600842270470639566876) (lf 1400995) (lf 1400995)) (node (lf 64327135043605) (lf 107759388057668) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007735) (lf 111062083518506) (lf 1007735) (lf 1007735))) (node (node (lf 2885902347) (lf 1135020368882270286) (lf 2885902347) (lf 2885902347)) (node (lf 26941189349415) (lf 837765199745728558) (lf 26941189349415) (lf 26941189349415)) (node (lf 827427) (lf 9127198728) (lf 827427) (lf 827427)) (node (lf 3359007) (lf 1098986069003108412) (lf 3359007) (lf 3359007))) (node (node (lf 720655664502898824) (lf 981879286431170576) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136281) (lf 1135002771931463726) (lf 66524279136281) (lf 66524279136281)) (node (lf 7181262891) (lf 972885281047347212) (lf 7181262891) (lf 7181262891)) (lf 3342667)) (node (node (lf 14698127515) (lf 123156845821976) (lf 14698127515) (lf 14698127515)) (node (lf 1035941177349128326) (lf 882782499154460684) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13724936103172250566740) (lf 12348489764) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3539327))) (node (node (node (lf 872488965) (lf 113262785298510) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 1080949680529866780) (lf 31338833174565) (lf 31338833174565)) (node (lf 1098997070629994644) (lf 1564780) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 9445859000902036996286) (lf 891820483057057840) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1206980094371930122) (lf 123158389522528) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 7583703081) (lf 1080966176693944378) (lf 7583703081) (lf 7583703081)) (node (lf 1990851) (lf 7305793433487435923464) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 115461874925636) (lf 3309863) (lf 3309863))) (node (node (lf 1220629) (lf 7896026197850478526480) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 954865383637680186) (lf 102816351084699) (lf 102816351084699)) (node (lf 7584211023) (lf 81367081992212) (lf 7584211023) (lf 7584211023)) (lf 3490139)) (node (node (lf 88521223348365) (lf 954863182198259736) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328519691862294538) (lf 105013293449236) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986798647) (lf 108858899480612) (lf 7986798647) (lf 7986798647)) (lf 819744752043212816))) (node (node (node (lf 882786900221427845) (lf 138550009159804) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57727649128457) (lf 7600842277067709333544) (lf 57727649128457) (lf 57727649128457)) (node (lf 15034163414) (lf 7748299118475156291592) (lf 15034163414) (lf 15034163414)) (node (lf 3219847) (lf 134154915053616) (lf 3219847) (lf 3219847))) (node (node (lf 11611119757) (lf 1008885487810838544) (lf 11611119757) (lf 11611119757)) (node (lf 8929061901273685835922) (lf 1135024765385277526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443547845) (lf 9002956938666584981512) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 118760544239686) (lf 3326259) (lf 3326259))) (node (node (lf 1677910035) (lf 963849493148254224) (lf 1677910035) (lf 1677910035)) (node (lf 4094107697) (lf 1135020364117508174) (lf 4094107697) (lf 4094107697)) (node (lf 62129856946281) (lf 115458653700116) (lf 62129856946281) (lf 62129856946281)) (lf 3260781)) (node (node (lf 10551960966120767406094) (lf 113257751363608) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 13893198023) (lf 105015708942384) (lf 13893198023) (lf 13893198023)) (node (lf 2056315) (lf 93462515236902) (lf 2056315) (lf 2056315)) (lf 100059182293016))) (node (node (node (lf 2751602697) (lf 1135014320695902262) (lf 2751602697) (lf 2751602697)) (node (lf 129204361732267) (lf 9298086847040151207976) (lf 129204361732267) (lf 129204361732267)) (node (lf 778327) (lf 74770012225544) (lf 778327) (lf 778327)) (node (lf 3178773) (lf 972886383511781432) (lf 3178773) (lf 3178773))) (node (node (lf 13892968591) (lf 6715371526736136437776) (lf 13892968591) (lf 13892968591)) (node (lf 11437233557518980268054) (lf 7822347324439237607470) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 8121032745) (lf 9395535884) (lf 8121032745) (lf 8121032745)) (node (lf 3522881) (lf 14093746258) (lf 3522881) (lf 3522881))) (node (node (lf 10330320810210796666888) (lf 1134992876326060056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 6778691653) (lf 127556167467103) (lf 6778691653) (lf 6778691653)) (node (lf 16846332147) (lf 134148203528228) (lf 16846332147) (lf 16846332147)) (lf 3424633)) (node (node (lf 270365) (lf 6862945485923151052828) (lf 270365) (lf 270365)) (node (lf 102158438020456222141603906) (lf 891817741928415288) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2072701) (lf 13153894438) (lf 2072701) (lf 2072701)) (lf 94568940011548)))) (node (node (node (node (lf 1335429) (lf 1080956280485314600) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 8855256896282189807644) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119311307530389) (lf 13557555274) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093889000144529899614) (lf 1044932977064558640) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10403029131) (lf 1080980471888609364) (lf 10403029131) (lf 10403029131)) (node (lf 11142328842871013425166) (lf 1008901985586118702) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1892581) (lf 972875385174114312) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 1769532) (lf 3490079) (lf 3490079))) (node (node (lf 3422773267) (lf 1135001673762045968) (lf 3422773267) (lf 3422773267)) (node (lf 66524279021593) (lf 9298086854736732602422) (lf 66524279021593) (lf 66524279021593)) (node (lf 16846250155) (lf 9002902897670079692812) (lf 16846250155) (lf 16846250155)) (lf 3490127)) (node (node (lf 14698111115) (lf 819750793317302296) (lf 14698111115) (lf 14698111115)) (node (lf 7047012361) (lf 9396019212) (lf 7047012361) (lf 7047012361)) (node (lf 139104664461525) (lf 14496006180) (lf 139104664461525) (lf 139104664461525)) (lf 13087211555))) (node (node (node (lf 1409392645) (lf 117660831809622) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 819749701456150568) (lf 26940786663433) (lf 26940786663433)) (node (lf 12618104422856248573974) (lf 16375513183) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056893) (lf 1098986069003108400) (lf 1056893) (lf 1056893))) (node (node (lf 9731940491) (lf 1135039060579942512) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 981897980007891022) (lf 1466419) (lf 1466419)) (node (lf 7315726437) (lf 882780301003620360) (lf 7315726437) (lf 7315726437)) (node (lf 3244331) (lf 1098997069488488516) (lf 3244331) (lf 3244331))) (node (node (lf 10182728842672787832836) (lf 8855274904083629555728) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126004372998078634) (lf 9298239979323086733370) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7449731119) (lf 101165002326036) (lf 7449731119) (lf 7449731119)) (lf 3440993)) (node (node (lf 87971467575436) (lf 1080963973643681816) (lf 87971467575436) (lf 87971467575436)) (node (lf 14698504331) (lf 12818284580) (lf 14698504331) (lf 14698504331)) (node (lf 16577781975) (lf 14093533220) (lf 16577781975) (lf 16577781975)) (lf 963877532305375248))) (node (node (node (lf 4765048839) (lf 1080971124630487086) (lf 4765048839) (lf 4765048839)) (node (lf 12349415560) (lf 8855220874082240544808) (lf 12349415560) (lf 12349415560)) (node (lf 12765696389844702937114) (lf 666607518889443336) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3318163) (lf 1099005860212703280) (lf 3318163) (lf 3318163))) (node (node (lf 5301739535) (lf 6198808649475800924176) (lf 5301739535) (lf 5301739535)) (node (lf 16443187349) (lf 123156846018656) (lf 16443187349) (lf 16443187349)) (node (lf 7047274535) (lf 1098997065461956616) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 134153707094086) (lf 3522871) (lf 3522871))) (node (node (lf 3691175955) (lf 1080943083460100112) (lf 3691175955) (lf 3691175955)) (node (lf 1441222253529661472) (lf 8265123247394833252438) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 13577380161132323242032) (lf 1098997066267262996) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3375473)) (node (node (lf 1564833) (lf 1080981565829988376) (lf 1564833) (lf 1564833)) (node (lf 1843407) (lf 108864469516336) (lf 1843407) (lf 1843407)) (node (lf 8389615675) (lf 107756703318054) (lf 8389615675) (lf 8389615675)) (lf 113262784528408))) (node (node (node (lf 92918464454789) (lf 1008913531397734458) (lf 92918464454789) (lf 92918464454789)) (node (lf 6862972516324592599178) (lf 9298113868637915480104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1827031) (lf 118756382916616) (lf 1827031) (lf 1827031)) (node (lf 3375385) (lf 111063023042616) (lf 3375385) (lf 3375385))) (node (node (lf 26939175837705) (lf 7895963147455695224848) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802102669491) (lf 7896161322331974303790) (lf 135802102669491) (lf 135802102669491)) (node (lf 131957033582820) (lf 882782497342357516) (lf 131957033582820) (lf 131957033582820)) (node (lf 3293509) (lf 16376332404) (lf 3293509) (lf 3293509))) (node (node (lf 10330428900450345582600) (lf 837761893560287256) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1630279) (lf 105012487651336) (lf 1630279) (lf 1630279)) (node (lf 16846315731) (lf 101158828245028) (lf 16846315731) (lf 16846315731)) (lf 3187075)) (node (node (lf 6509830169) (lf 8855193845887406506012) (lf 6509830169) (lf 6509830169)) (node (lf 133605092925651) (lf 107764957872188) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727329366077) (lf 108858899480614) (lf 68727329366077) (lf 68727329366077)) (lf 837759151358033948)))) (node (node (node (node (lf 1335431) (lf 1134999476013858856) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 8264979100320919928860) (lf 56628540203047) (lf 56628540203047)) (node (lf 134704738771141) (lf 14094426194) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105535) (lf 118759604289584) (lf 2105535) (lf 2105535))) (node (node (lf 13624270987) (lf 1080981571400237142) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 837769597792239670) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1876131) (lf 972878683709046792) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 7453376426261984362564) (lf 3227941) (lf 3227941))) (node (node (lf 12013707411) (lf 7822203192758487072784) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 981884782378696758) (lf 33539064487979) (lf 33539064487979)) (node (lf 68727060930661) (lf 118756651925516) (lf 68727060930661) (lf 68727060930661)) (lf 3342675)) (node (node (lf 33537051025429) (lf 963865983540641816) (lf 33537051025429) (lf 33537051025429)) (node (lf 1477237857080344584) (lf 860280997248581652) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1135041812513980628) (lf 118760409694244) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 79169333690384))) (node (node (node (lf 4630683653) (lf 123156845822019) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061861) (lf 963864889532268584) (lf 31339370061861) (lf 31339370061861)) (node (lf 135804250415303) (lf 6789032397843495747592) (lf 135804250415303) (lf 135804250415303)) (node (lf 8657969249) (lf 1098987168514752560) (lf 8657969249) (lf 8657969249))) (node (node (lf 86321394720901) (lf 94567663861776) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550856883) (lf 1135020367338766414) (lf 12550856883) (lf 12550856883)) (node (lf 7852630117) (lf 108860778528776) (lf 7852630117) (lf 7852630117)) (node (lf 3506479) (lf 1044942872938086468) (lf 3506479) (lf 3506479))) (node (node (lf 117108525670547) (lf 8265069165716397735952) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124061) (lf 8265105228598277226574) (lf 4094124061) (lf 4094124061)) (node (lf 16175194287) (lf 107762072190996) (lf 16175194287) (lf 16175194287)) (lf 3539297)) (node (node (lf 270351) (lf 1080966172666970136) (lf 270351) (lf 270351)) (node (lf 13624713357) (lf 778276) (lf 13624713357) (lf 13624713357)) (node (lf 66528440393833) (lf 134154915053604) (lf 66528440393833) (lf 66528440393833)) (lf 1080953530431176720))) (node (node (node (lf 13355835527) (lf 927848737836482614) (lf 13355835527) (lf 13355835527)) (node (lf 127555698237576) (lf 819747499211669544) (lf 127555698237576) (lf 127555698237576)) (node (lf 138003407790235) (lf 828737101985251336) (lf 138003407790235) (lf 138003407790235)) (node (lf 3260685) (lf 118759604322360) (lf 3260685) (lf 3260685))) (node (node (lf 9731956875) (lf 6862891436130552741904) (lf 9731956875) (lf 9731956875)) (node (lf 16376021140) (lf 138550008840312) (lf 16376021140) (lf 16376021140)) (node (lf 15638257863) (lf 1044909887589253128) (lf 15638257863) (lf 15638257863)) (node (lf 3522875) (lf 14497169482) (lf 3522875) (lf 3522875))) (node (node (lf 14429642899) (lf 94568469200920) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 1135026961187274842) (lf 581699) (lf 581699)) (node (lf 140753663541480) (lf 3221536804) (lf 140753663541480) (lf 140753663541480)) (lf 3506545)) (node (node (lf 1826971) (lf 119854821228568) (lf 1826971) (lf 1826971)) (node (lf 15101190289) (lf 1826864) (lf 15101190289) (lf 15101190289)) (node (lf 16980599003) (lf 134148203610150) (lf 16980599003) (lf 16980599003)) (lf 119859854393368))) (node (node (node (lf 92368171745412) (lf 1135014320964337722) (lf 92368171745412) (lf 92368171745412)) (node (lf 8633913991695749628042) (lf 981877085797302312) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1585337444088922144) (lf 765686706665242632) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3490073) (lf 118759604715576) (lf 3490073) (lf 3490073))) (node (node (lf 10035244966473436872712) (lf 756683910288834576) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 9076653869361651925142) (lf 8265105211006091182126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131957033582760) (lf 1098955282677366796) (lf 131957033582760) (lf 131957033582760)) (node (lf 3375433) (lf 134155988795496) (lf 3375433) (lf 3375433))) (node (node (lf 3959660571) (lf 92367030124568) (lf 3959660571) (lf 3959660571)) (node (lf 47834057990151) (lf 1098983321566609416) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727597867123) (lf 393252) (lf 68727597867123) (lf 68727597867123)) (lf 3416479)) (node (node (lf 10805813393) (lf 819749700650844188) (lf 10805813393) (lf 10805813393)) (node (lf 8929206034056162730178) (lf 134153237332028) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140754468946164) (lf 134148204101670) (lf 140754468946164) (lf 140754468946164)) (lf 1008913529384468508))))) (node (node (node (node (node (lf 286725) (lf 94569274826792) (lf 286725) (lf 286725)) (node (lf 319523) (lf 1080958479038808092) (lf 319523) (lf 319523)) (node (lf 64327135158341) (lf 13154115652) (lf 64327135158341) (lf 64327135158341)) (node (lf 17181942004) (lf 801734196187250730) (lf 17181942004) (lf 17181942004))) (node (node (lf 2885787659) (lf 1008919579315667022) (lf 2885787659) (lf 2885787659)) (node (lf 11611226252) (lf 9298239969427482083368) (lf 11611226252) (lf 11611226252)) (node (lf 1153045214564909216) (lf 882780298319101960) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3473693) (lf 118760409694268) (lf 3473693) (lf 3473693))) (node (node (lf 9731940489) (lf 927836090902626320) (lf 9731940489) (lf 9731940489)) (node (lf 3825655833) (lf 1008901982096457774) (lf 3825655833) (lf 3825655833)) (node (lf 7315742795) (lf 828739304498331660) (lf 7315742795) (lf 7315742795)) (lf 3162443)) (node (node (lf 10537361555) (lf 113261241024536) (lf 10537361555) (lf 10537361555)) (node (lf 127008023044231) (lf 860285394758287372) (lf 127008023044231) (lf 127008023044231)) (node (lf 13724936103172250681428) (lf 891813885987192868) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3441023))) (node (node (node (lf 1335443) (lf 102266125443130) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 954848890963263516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972894631594852500) (lf 1827032) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023615) (lf 14496006192) (lf 2023615) (lf 2023615))) (node (node (lf 1155085) (lf 119859854639194) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 1135007173199233078) (lf 7583703087) (lf 7583703087)) (node (lf 1990891) (lf 9127297032) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 972888583340376132) (lf 3211559) (lf 3211559))) (node (node (lf 14161240211) (lf 783705508053106704) (lf 14161240211) (lf 14161240211)) (node (lf 11584825526706189451290) (lf 1135007169977974838) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1639378441600868452) (lf 81367081975828) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3490135)) (node (node (lf 10478020867438799962124) (lf 1135002771930857496) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12175328519692063694914) (lf 891817739512496148) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8121147447) (lf 909835981346619428) (lf 8121147447) (lf 8121147447)) (lf 94568939913232))) (node (node (node (lf 10000375941) (lf 131954482970736) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 1135001675372658728) (lf 57727112224777) (lf 57727112224777)) (node (lf 9076798001593970114710) (lf 666607514057605128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248952545) (lf 1769520) (lf 17248952545) (lf 17248952545))) (node (node (lf 95118293049477) (lf 954842291477086224) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816619585683) (lf 1008923975818674262) (lf 102816619585683) (lf 102816619585683)) (node (lf 6778560549) (lf 972892977360420872) (lf 6778560549) (lf 6778560549)) (node (lf 3227955) (lf 115462009143366) (lf 3227955) (lf 3227955))) (node (node (lf 14295408773) (lf 9298113855443775946768) (lf 14295408773) (lf 14295408773)) (node (lf 1564859) (lf 981897976518230094) (lf 1564859) (lf 1564859)) (node (lf 16040714415) (lf 891794097328144404) (lf 16040714415) (lf 16040714415)) (lf 3211625)) (node (node (lf 188431) (lf 981897974504865816) (lf 188431) (lf 188431)) (node (lf 12322920488879339946054) (lf 1826854) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13872496543863466164280) (lf 1099005860212703268) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 107212852920344))) (node (node (node (lf 13745036271621) (lf 1080963977066709046) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994736881380117200906) (lf 8265069178910537269288) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9224371956382669815962) (lf 9127100424) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457297) (lf 107764488110136) (lf 3457297) (lf 3457297))) (node (node (lf 13892706443) (lf 9297861653864642740240) (lf 13892706443) (lf 13892706443)) (node (lf 30239992635415) (lf 7600896323561772761134) (lf 30239992635415) (lf 30239992635415)) (node (lf 8121098345) (lf 81373255860236) (lf 8121098345) (lf 8121098345)) (node (lf 3440961) (lf 118761349546066) (lf 3440961) (lf 3440961))) (node (node (lf 31337759301641) (lf 1008892084880637976) (lf 31337759301641) (lf 31337759301641)) (node (lf 1663171) (lf 12818571312) (lf 1663171) (lf 1663171)) (node (lf 8255332403) (lf 311332) (lf 8255332403) (lf 8255332403)) (lf 3252619)) (node (node (lf 1318945) (lf 138546787581976) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 12819251250) (lf 1728595) (lf 1728595)) (node (lf 16846250171) (lf 127550328635430) (lf 16846250171) (lf 16846250171)) (lf 13087211544)))) (node (node (node (node (lf 1106053) (lf 927833893154439208) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 8855220867485170778140) (lf 1466531) (lf 1466531)) (node (lf 1531287650685190164) (lf 1098986074036666436) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1007727) (lf 97860561813552) (lf 1007727) (lf 1007727))) (node (node (lf 5033385995) (lf 963886881576763476) (lf 5033385995) (lf 5033385995)) (node (lf 25841409253391) (lf 927837192293302318) (lf 25841409253391) (lf 25841409253391)) (node (lf 876647) (lf 1044909887320358920) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 118760543928380) (lf 3408159) (lf 3408159))) (node (node (lf 3422724115) (lf 1008900884195442704) (lf 3422724115) (lf 3422724115)) (node (lf 3825541145) (lf 7822347328837284118582) (lf 3825541145) (lf 3825541145)) (node (lf 16040943819) (lf 882782500026875916) (lf 16040943819) (lf 16040943819)) (lf 3359055)) (node (node (lf 12550627475) (lf 131952938975256) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575395639430) (lf 909832137485139980) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104664576213) (lf 1044936275599491108) (lf 139104664576213) (lf 139104664576213)) (lf 13086515224))) (node (node (node (lf 1409359877) (lf 116559776604244) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 9298239962830412316700) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 884831) (lf 1761367) (lf 1761367)) (node (lf 8658067577) (lf 118760409694256) (lf 8658067577) (lf 8658067577))) (node (node (lf 1206980094170578948) (lf 1135030264486920288) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62125695639569) (lf 102266125090874) (lf 62125695639569) (lf 62125695639569)) (node (lf 1990819) (lf 7748515291257270468616) (lf 1990819) (lf 1990819)) (node (lf 3424553) (lf 14497120324) (lf 3424553) (lf 3424553))) (node (node (lf 15944596496403) (lf 8855256889685120040976) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260109995) (lf 9298113878533520130106) (lf 138001260109995) (lf 138001260109995)) (node (lf 7584210991) (lf 882786895388868628) (lf 7584210991) (lf 7584210991)) (lf 3318163)) (node (node (lf 720662262378037388) (lf 963870381587218456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14698537163) (lf 1098983322371915796) (lf 14698537163) (lf 14698537163)) (node (lf 7986667575) (lf 118760812396580) (lf 7986667575) (lf 7986667575)) (lf 927848735286345744))) (node (node (node (lf 1105927) (lf 954870335063883822) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 7822203205952626606120) (lf 57728185999369) (lf 57728185999369)) (node (lf 15034163412) (lf 972858892499451912) (lf 15034163412) (lf 15034163412)) (node (lf 3227907) (lf 15570108464) (lf 3227907) (lf 3227907))) (node (node (lf 6346382602072256233604) (lf 1080943082922508304) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416606357) (lf 1008926174841929818) (lf 12416606357) (lf 12416606357)) (node (lf 134155989721284) (lf 14496628744) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359031) (lf 1098997069622706246) (lf 3359031) (lf 3359031))) (node (node (lf 1677910023) (lf 8855446040869469945872) (lf 1677910023) (lf 1677910023)) (node (lf 4094042145) (lf 9298167936022699835476) (lf 4094042145) (lf 4094042145)) (node (lf 62129722695729) (lf 14496727060) (lf 62129722695729) (lf 62129722695729)) (lf 3309933)) (node (node (lf 1319067) (lf 1135020364117164056) (lf 1319067) (lf 1319067)) (node (lf 16040714439) (lf 12818284592) (lf 16040714439) (lf 16040714439)) (node (lf 8389615731) (lf 97859890708518) (lf 8389615731) (lf 8389615731)) (lf 100060054863896))) (node (node (node (lf 2751668233) (lf 927848738104918074) (lf 2751668233) (lf 2751668233)) (node (lf 102815948431499) (lf 8265096200508301541416) (lf 102815948431499) (lf 102815948431499)) (node (lf 778319) (lf 828737101985267720) (lf 778319) (lf 778319)) (node (lf 3227925) (lf 108863999754296) (lf 3227925) (lf 3227925))) (node (node (lf 7600842263877932630150) (lf 6862945479326081286160) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512781245968695318) (lf 8265069182209072152622) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 108807751488355205487820840) (lf 882782497342275596) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3547567) (lf 134154512400466) (lf 3547567) (lf 3547567))) (node (node (lf 10330428900450345598996) (lf 94569274605592) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11953940565910645915652) (lf 860264503768612872) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443662547) (lf 93461709930532) (lf 16443662547) (lf 16443662547)) (lf 3449251)) (node (node (lf 6509830173) (lf 7600815248872875294748) (lf 6509830173) (lf 6509830173)) (node (lf 102158438002440724053245970) (lf 945860937456959544) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727732084845) (lf 107759387836454) (lf 68727732084845) (lf 68727732084845)) (lf 107213927710748)))) (node (node (node (node (lf 1597573) (lf 92367030124579) (lf 1597573) (lf 1597573)) (node (lf 10773348921001831055364) (lf 819740902141902876) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 134704470319301) (lf 13556768842) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105595) (lf 101159096746032) (lf 2105595) (lf 2105595))) (node (node (lf 11476770955) (lf 1135023667417153620) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 1080959579624177710) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925349) (lf 828737102253850632) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 127557845188668) (lf 3522847) (lf 3522847))) (node (node (lf 5570453523) (lf 6715398548333900709904) (lf 5570453523) (lf 5570453523)) (node (lf 12416639145) (lf 954863184614424630) (lf 12416639145) (lf 12416639145)) (node (lf 15772246187) (lf 111060070252556) (lf 15772246187) (lf 15772246187)) (lf 3539279)) (node (node (lf 14698373275) (lf 837765192095219736) (lf 14698373275) (lf 14698373275)) (node (lf 7046995977) (lf 14966423564) (lf 7046995977) (lf 7046995977)) (node (lf 16980549861) (lf 491556) (lf 16980549861) (lf 16980549861)) (lf 138551552344099))) (node (node (node (lf 2483134469) (lf 119858311487578) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 837764099965665320) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311441748167) (lf 5460866824533992112136) (lf 119311441748167) (lf 119311441748167)) (node (lf 8658034801) (lf 118760543928368) (lf 8658034801) (lf 8658034801))) (node (node (lf 95118293049483) (lf 138551552344184) (lf 95118293049483) (lf 95118293049483)) (node (lf 11289668611578869858322) (lf 1008919577772163150) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7852597349) (lf 9002893888271801679880) (lf 7852597349) (lf 7852597349)) (node (lf 3260715) (lf 127556503011396) (lf 3260715) (lf 3260715))) (node (node (lf 10182981044251920580612) (lf 9297996761853464100880) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126004372998078618) (lf 1135009369001230394) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16175194347) (lf 1098959680723976212) (lf 16175194347) (lf 16175194347)) (lf 3473761)) (node (node (lf 86321998758028) (lf 100063611633688) (lf 86321998758028) (lf 86321998758028)) (node (lf 8634058124478159274122) (lf 107758515421220) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781943) (lf 1769508) (lf 16577781943) (lf 16577781943)) (lf 981891930814890000))) (node (node (node (lf 9597689991) (lf 95668451344430) (lf 9597689991) (lf 9597689991)) (node (lf 15570763945) (lf 783718702192640040) (lf 15570763945) (lf 15570763945)) (node (lf 138003407855819) (lf 9002677715489687502856) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293449) (lf 134148204101680) (lf 3293449) (lf 3293449))) (node (node (lf 5301723147) (lf 774704907478597648) (lf 5301723147) (lf 5301723147)) (node (lf 12349489300) (lf 1135030262943416416) (lf 12349489300) (lf 12349489300)) (node (lf 6912794663) (lf 127552476479496) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 1044943972449714246) (lf 3359035) (lf 3359035))) (node (node (lf 5838659591) (lf 9298239956233342550032) (lf 5838659591) (lf 5838659591)) (node (lf 1441222253261226016) (lf 1080981566367072342) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 13577380161132323209264) (lf 127553281785876) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3441009)) (node (node (lf 1269911) (lf 117655797940248) (lf 1269911) (lf 1269911)) (node (lf 1974479) (lf 115461539381296) (lf 1974479) (lf 1974479)) (node (lf 8255135803) (lf 14495907878) (lf 8255135803) (lf 8255135803)) (lf 116561319460888))) (node (node (node (lf 756683911430455428) (lf 1080971125435793466) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913991695816810658) (lf 8855401018067335692328) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1827023) (lf 9127116808) (lf 1827023) (lf 1827023)) (node (lf 3408153) (lf 115461069619256) (lf 3408153) (lf 3408153))) (node (node (lf 10035172900632860393480) (lf 8043537100045640073232) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968418967) (lf 8265096203806836424750) (lf 135801968418967) (lf 135801968418967)) (node (lf 1080992019110461608) (lf 118756651433996) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3342661) (lf 1099005866923688040) (lf 3342661) (lf 3342661))) (node (node (lf 1269787) (lf 927833887449874456) (lf 1269787) (lf 1269787)) (node (lf 5839118407) (lf 860288693024784392) (lf 5839118407) (lf 5839118407)) (node (lf 16309182643) (lf 4026925092) (lf 16309182643) (lf 16309182643)) (lf 3219847)) (node (node (lf 270353) (lf 756690507358601244) (lf 270353) (lf 270353)) (node (lf 133605361361107) (lf 1564732) (lf 133605361361107) (lf 133605361361107)) (node (lf 14020102025499227619436) (lf 13556596774) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 927848736091652124)))) (node (node (node (node (lf 1597575) (lf 95669055676462) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 8855274910680699322396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311307415701) (lf 14093639762) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056439) (lf 12348489776) (lf 2056439) (lf 2056439))) (node (node (lf 11476885643) (lf 117660831383638) (lf 11476885643) (lf 11476885643)) (node (lf 130854635823246) (lf 954863188104085558) (lf 130854635823246) (lf 130854635823246)) (node (lf 1925351) (lf 101164197019656) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 972886384317087812) (lf 3260709) (lf 3260709))) (node (node (lf 14161191059) (lf 7895990169053459496976) (lf 14161191059) (lf 14161191059)) (node (lf 67624059232307) (lf 8855446061760190873654) (lf 67624059232307) (lf 67624059232307)) (node (lf 13429788193594314408036) (lf 1098997065730392076) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391829)) (node (node (lf 33537319477269) (lf 981880382318559256) (lf 33537319477269) (lf 33537319477269)) (node (lf 180326886850568) (lf 105013292957716) (lf 180326886850568) (lf 180326886850568)) (node (lf 2023543) (lf 13153894436) (lf 2023543) (lf 2023543)) (lf 107212047581200))) (node (node (node (lf 4630814725) (lf 123158389948512) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 981879288041783336) (lf 26940786647049) (lf 26940786647049)) (node (lf 9076798002144061571270) (lf 7231754255613330292744) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056881) (lf 118760812396592) (lf 1056881) (lf 1056881))) (node (node (lf 9731940485) (lf 783705503086870544) (lf 9731940485) (lf 9731940485)) (node (lf 12282388627) (lf 1008922876307046484) (lf 12282388627) (lf 12282388627)) (node (lf 7315693637) (lf 891787500258377736) (lf 7315693637) (lf 7315693637)) (node (lf 3178801) (lf 9003056050843736145988) (lf 3178801) (lf 3178801))) (node (node (lf 14295408787) (lf 927820696129224720) (lf 14295408787) (lf 14295408787)) (node (lf 8389107771) (lf 8855401038958056620110) (lf 8389107771) (lf 8389107771)) (node (lf 16040943823) (lf 8560172037099036901396) (lf 16040943823) (lf 16040943823)) (lf 3162467)) (node (node (lf 778273) (lf 102262634922008) (lf 778273) (lf 778273)) (node (lf 1613965) (lf 1826852) (lf 1613965) (lf 1613965)) (node (lf 66528440295481) (lf 15570108452) (lf 66528440295481) (lf 66528440295481)) (lf 1080971122617221136))) (node (node (node (lf 13355901063) (lf 954870335600754742) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 8855274917277769089064) (lf 1400875) (lf 1400875)) (node (lf 1126021967331868874) (lf 74770817515528) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293453) (lf 12348522552) (lf 3293453) (lf 3293453))) (node (node (lf 9731956871) (lf 7600761199080276983824) (lf 9731956871) (lf 9731956871)) (node (lf 16376070292) (lf 7822239238048180518958) (lf 16376070292) (lf 16376070292)) (node (lf 16040911047) (lf 9003056017858387312648) (lf 16040911047) (lf 16040911047)) (node (lf 3277117) (lf 118760812675146) (lf 3277117) (lf 3277117))) (node (node (lf 12282159239) (lf 783712100156669976) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 1080987063925211232) (lf 614467) (lf 614467)) (node (lf 1990771) (lf 101158828163108) (lf 1990771) (lf 1990771)) (lf 3539313)) (node (node (lf 1237135) (lf 1080987063388209176) (lf 1237135) (lf 1237135)) (node (lf 1974497) (lf 127556167467056) (lf 1974497) (lf 1974497)) (node (lf 16980598971) (lf 97860561813542) (lf 16980598971) (lf 16980598971)) (lf 123158389325848))) (node (node (node (lf 92368641532038) (lf 954876383787122766) (lf 92368641532038) (lf 92368641532038)) (node (lf 11611226252) (lf 8855446054063609479208) (lf 11611226252) (lf 11611226252)) (node (lf 1585337444088922144) (lf 972870987127537672) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3522841) (lf 12348915768) (lf 3522841) (lf 3522841))) (node (node (lf 10035244966473436856328) (lf 9297915697060171284496) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1107989974287310998) (lf 8855401021365870575662) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 131957033566376) (lf 7231952416195958210572) (lf 131957033566376) (lf 131957033566376)) (node (lf 3424585) (lf 16375513196) (lf 3424585) (lf 3424585))) (node (node (lf 6107144219) (lf 1134999473395925016) (lf 6107144219) (lf 6107144219)) (node (lf 56630687883271) (lf 860268902083624972) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528306159701) (lf 127550328537124) (lf 66528306159701) (lf 66528306159701)) (lf 3441021)) (node (node (lf 15100813469) (lf 927836091707932700) (lf 15100813469) (lf 15100813469)) (node (lf 8929188018558074372242) (lf 909834883244310596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140754468946164) (lf 93462515286058) (lf 140754468946164) (lf 140754468946164)) (lf 107212853674012))))) (node (node (node (node (node (lf 90119) (lf 783718705078321192) (lf 90119) (lf 90119)) (node (lf 352291) (lf 94568469954588) (lf 352291) (lf 352291)) (node (lf 46734814781461) (lf 14966882372) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056887) (lf 828755793951522858) (lf 1056887) (lf 1056887))) (node (node (lf 5033271307) (lf 1080977173353726030) (lf 5033271307) (lf 5033271307)) (node (lf 1417356) (lf 1134999473396580392) (lf 1417356) (lf 1417356)) (node (lf 876645) (lf 891787497708060680) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 13153894460) (lf 3490077) (lf 3490077))) (node (node (lf 10805715085) (lf 954857688666898448) (lf 10805715085) (lf 10805715085)) (node (lf 8120639543) (lf 1080959576134516782) (lf 8120639543) (lf 8120639543)) (node (lf 7315742763) (lf 118756651532300) (lf 7315742763) (lf 7315742763)) (lf 3244363)) (node (node (lf 10537361547) (lf 116559775957016) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575865442498) (lf 860288693293219852) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13724918087124272316500) (lf 909828284765110308) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3473791))) (node (node (node (lf 1597587) (lf 107214867365946) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 9298113862040845713436) (lf 1384489) (lf 1384489)) (node (lf 9002984002601856041108) (lf 14496399455) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1958111) (lf 491568) (lf 1958111) (lf 1958111))) (node (node (lf 15944059559941) (lf 1135026965952036954) (lf 15944059559941) (lf 15944059559941)) (node (lf 62125695688721) (lf 927843789363068986) (lf 62125695688721) (lf 62125695688721)) (node (lf 1925315) (lf 1044909887320457224) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 111063828348996) (lf 3227943) (lf 3227943))) (node (node (lf 14161436819) (lf 9297942718657935556624) (lf 14161436819) (lf 14161436819)) (node (lf 11585104750433446281242) (lf 9298086856935755857978) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1957999) (lf 118757188206612) (lf 1957999) (lf 1957999)) (lf 3359067)) (node (node (lf 10478020867438799912972) (lf 837769590141796376) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12175256455500754599946) (lf 945860935041040404) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986896951) (lf 118760543928356) (lf 7986896951) (lf 7986896951)) (lf 107213927612432))) (node (node (node (lf 13221601413) (lf 11544060024) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061833) (lf 6715398561528040243240) (lf 31339370061833) (lf 31339370061833)) (node (lf 123709622509781) (lf 7231790284410349322248) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304157569248) (lf 127557845188656) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 10537246853) (lf 963849490866044944) (lf 10537246853) (lf 10537246853)) (node (lf 133603213631667) (lf 1080981569856733270) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443580645) (lf 115457848393736) (lf 16443580645) (lf 16443580645)) (node (lf 3277107) (lf 14497136710) (lf 3277107) (lf 3277107))) (node (node (lf 954848892909928580) (lf 8265105194513416765456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564855) (lf 8855446074954330406990) (lf 1564855) (lf 1564855)) (node (lf 8855513644349823500462) (lf 111060607123476) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178861)) (node (node (lf 778263) (lf 1008919572671741976) (lf 778263) (lf 778263)) (node (lf 12322920488879339945998) (lf 882810541734133802) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13872528070710259417144) (lf 134148204101668) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 11544059928))) (node (node (node (lf 1677795333) (lf 1080971125167358006) (lf 1677795333) (lf 1677795333)) (node (lf 102816082665643) (lf 8855364989270316662824) (lf 102816082665643) (lf 102816082665643)) (node (lf 794719) (lf 1044909887320260616) (lf 794719) (lf 794719)) (node (lf 3490065) (lf 8560172056890246201400) (lf 3490065) (lf 3490065))) (node (node (lf 11745222791) (lf 774711504548462608) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258023) (lf 8855274920576303972398) (lf 65424633258023) (lf 65424633258023)) (node (lf 66528037642281) (lf 76969035464716) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473729) (lf 1098997070428012626) (lf 3473729) (lf 3473729))) (node (node (lf 31337759285257) (lf 1080949679992307736) (lf 31337759285257) (lf 31337759285257)) (node (lf 1728707) (lf 105015709261880) (lf 1728707) (lf 1728707)) (node (lf 7718199347) (lf 127550328455204) (lf 7718199347) (lf 7718199347)) (lf 3375481)) (node (node (lf 2214830105) (lf 774711505353768988) (lf 2214830105) (lf 2214830105)) (node (lf 50033618231379) (lf 101161445589048) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846119099) (lf 909834881834975270) (lf 16846119099) (lf 16846119099)) (lf 138551552344088)))) (node (node (node (node (lf 1138821) (lf 963862690173468712) (lf 1138821) (lf 1138821)) (node (lf 1315073083908046852) (lf 783712105122873372) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 119311307530437) (lf 13288333382) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007711) (lf 882803388063301680) (lf 1007711) (lf 1007711))) (node (node (lf 5033517067) (lf 981901280086278228) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810471) (lf 954858790057574446) (lf 61026049810471) (lf 61026049810471)) (node (lf 942187) (lf 74774038839304) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 13288128572) (lf 3440927) (lf 3440927))) (node (node (lf 5570207763) (lf 1080958478233501712) (lf 5570207763) (lf 5570207763)) (node (lf 8120639529) (lf 8265069186607118663734) (lf 8120639529) (lf 8120639529)) (node (lf 16040943787) (lf 972886380558991372) (lf 16040943787) (lf 16040943787)) (lf 3440975)) (node (node (lf 14698111123) (lf 11543707672) (lf 14698111123) (lf 14698111123)) (node (lf 7047012421) (lf 945860934504169484) (lf 7047012421) (lf 7047012421)) (node (lf 16980549875) (lf 101162317971492) (lf 16980549875) (lf 16980549875)) (lf 116561319460899))) (node (node (node (lf 2483101701) (lf 116561320181844) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 1134992876326813724) (lf 57727112241189) (lf 57727112241189)) (node (lf 12617996332616565440534) (lf 1826924) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8658067569) (lf 13153894448) (lf 8658067569) (lf 8658067569))) (node (node (lf 1206980094371930116) (lf 131952335061104) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7583703057) (lf 1135009372222488634) (lf 7583703057) (lf 7583703057)) (node (lf 8929278100447367282850) (lf 972885280778911752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 1044953873959944260) (lf 3162411) (lf 3162411))) (node (node (lf 15944596496389) (lf 819734305072136208) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001260044443) (lf 9298167921729048674362) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449927759) (lf 118757188304916) (lf 7449927759) (lf 7449927759)) (lf 3375457)) (node (node (lf 720662262378037388) (lf 981884780365135896) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15772278987) (lf 105014769303588) (lf 15772278987) (lf 15772278987)) (node (lf 16577880279) (lf 13556596772) (lf 16577880279) (lf 16577880279)) (lf 954870333050617872))) (node (node (node (lf 2617319431) (lf 1008901984982138926) (lf 2617319431) (lf 2617319431)) (node (lf 89464347790445215167578120) (lf 7895990182247599030312) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1794139) (lf 81372987424776) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 884784) (lf 3285391) (lf 3285391))) (node (node (lf 1171471) (lf 79172890460176) (lf 1171471) (lf 1171471)) (node (lf 16443187379) (lf 1080983768879988826) (lf 16443187379) (lf 16443187379)) (node (lf 1892455) (lf 1044953869933412360) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 127556637229126) (lf 3424567) (lf 3424567))) (node (node (lf 3691192343) (lf 1008885489422041104) (lf 3691192343) (lf 3691192343)) (node (lf 1441222253529727024) (lf 9298239993616737894484) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 70926084186161) (lf 1044953870738718740) (lf 70926084186161) (lf 70926084186161)) (lf 3342701)) (node (node (lf 1319063) (lf 1080980466318344216) (lf 1319063) (lf 1319063)) (node (lf 13893165199) (lf 6375833648) (lf 13893165199) (lf 13893165199)) (node (lf 8389615723) (lf 101158828245030) (lf 8389615723) (lf 8389615723)) (lf 107214597963800))) (node (node (node (lf 79790579942186610048679940) (lf 954870335869190202) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167038635) (lf 8855392010868080934952) (lf 129205167038635) (lf 129205167038635)) (node (lf 1843423) (lf 74770817531912) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 891813888537444408) (lf 3277077) (lf 3277077))) (node (node (lf 1187857) (lf 7600815242275805528080) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968597014) (lf 8855364992568851546158) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 132506789404841) (lf 9395552268) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178821) (lf 15571026024) (lf 3178821) (lf 3178821))) (node (node (lf 10330428896601853558792) (lf 783718697226534936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 15369674949) (lf 860268901815189512) (lf 15369674949) (lf 15369674949)) (node (lf 16443662515) (lf 118758664650788) (lf 16443662515) (lf 16443662515)) (lf 3506553)) (node (node (lf 2214797329) (lf 7822176177757792567324) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020455122562727954) (lf 1044940129259290680) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727732019261) (lf 1098986069003108390) (lf 68727732019261) (lf 68727732019261)) (lf 819744752848519196)))) (node (node (node (node (lf 1138823) (lf 92369916461096) (lf 1138823) (lf 1138823)) (node (lf 1315106069256880132) (lf 7600896313666168111132) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 117112149942421) (lf 14966931530) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105591) (lf 882806686598234160) (lf 2105591) (lf 2105591))) (node (node (lf 13624254603) (lf 981902379597906006) (lf 13624254603) (lf 13624254603)) (node (lf 104465350082702) (lf 95669055324206) (lf 104465350082702) (lf 104465350082702)) (node (lf 1990885) (lf 7231952413996934955016) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 15570108476) (lf 3178789) (lf 3178789))) (node (node (lf 10134659219) (lf 6862972500923845558288) (lf 10134659219) (lf 10134659219)) (node (lf 12416630952) (lf 9298113876334496874550) (lf 12416630952) (lf 12416630952)) (node (lf 1126030764498567338) (lf 14496661516) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3162451)) (node (node (lf 8043618171440365453450) (lf 927837185984806936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 180326886850628) (lf 105012756578316) (lf 180326886850628) (lf 180326886850628)) (node (lf 16980549845) (lf 127550328635428) (lf 16980549845) (lf 16980549845)) (lf 79167186206736))) (node (node (node (lf 4630618117) (lf 123156845821987) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 927836092513239080) (lf 31338833174537) (lf 31338833174537)) (node (lf 135804250415315) (lf 630578717038575624) (lf 135804250415315) (lf 135804250415315)) (node (lf 8658034785) (lf 13288128560) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537246859) (lf 702640708586242064) (lf 10537246859) (lf 10537246859)) (node (lf 11289920813158002606098) (lf 1080977171810222158) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7047258181) (lf 7453376393276635529224) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 13154222148) (lf 3309867) (lf 3309867))) (node (node (lf 10182981046450943836164) (lf 7896134284241535614992) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1126004372998013082) (lf 7896161339924160348238) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16175194343) (lf 7305793440084505690132) (lf 16175194343) (lf 16175194343)) (lf 3490145)) (node (node (lf 87971467526284) (lf 1135007169977434136) (lf 87971467526284) (lf 87971467526284)) (node (lf 1663173) (lf 111063492804644) (lf 1663173) (lf 1663173)) (node (lf 16577650871) (lf 127557845188644) (lf 16577650871) (lf 16577650871)) (lf 1008895936393117712))) (node (node (node (lf 10134560903) (lf 107214061633582) (lf 10134560903) (lf 10134560903)) (node (lf 15570641032) (lf 9297942731852075089960) (lf 15570641032) (lf 15570641032)) (node (lf 120410684874907) (lf 74769341120520) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 882806686598266936) (lf 3178765) (lf 3178765))) (node (node (lf 5301723143) (lf 6420169578360718196752) (lf 5301723143) (lf 5301723143)) (node (lf 16376070322) (lf 131952939040880) (lf 16376070322) (lf 16376070322)) (node (lf 16040927463) (lf 9127690248) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 9003056051943247773766) (lf 3391803) (lf 3391803))) (node (node (lf 5838921751) (lf 1134986279257047056) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 1135024762164019286) (lf 1597507) (lf 1597507)) (node (lf 16175194345) (lf 9932996628) (lf 16175194345) (lf 16175194345)) (lf 3457393)) (node (node (lf 1269903) (lf 1135024762163740696) (lf 1269903) (lf 1269903)) (node (lf 1695889) (lf 1564720) (lf 1695889) (lf 1695889)) (node (lf 16980599027) (lf 393254) (lf 16980599027) (lf 16980599027)) (lf 117658683621400))) (node (node (node (lf 79174032212100) (lf 107214866939962) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633859947400709554314) (lf 9298122875837170237480) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1843297) (lf 1044909887320277000) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 14497022008) (lf 3424537) (lf 3424537))) (node (node (lf 10035244958226898321416) (lf 8264898028930557345808) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 855785096552530070) (lf 8855392014166615818286) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1080992019110461608) (lf 9395634188) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3227975) (lf 134154915053676) (lf 3227975) (lf 3227975))) (node (node (lf 1946378259) (lf 1008898681950502936) (lf 1946378259) (lf 1946378259)) (node (lf 6912860231) (lf 945860934235734024) (lf 6912860231) (lf 6912860231)) (node (lf 9224480056519836713138) (lf 107756703318052) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375485)) (node (node (lf 6509830161) (lf 9297915703657241051164) (lf 6509830161) (lf 6509830161)) (node (lf 133605361377491) (lf 778300) (lf 133605361377491) (lf 133605361377491)) (node (lf 14020102025499227619388) (lf 127557845188646) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 954870333855924252)))) (node (node (node (node (lf 1204363) (lf 107214062059566) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 837755300651417628) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 134704738771093) (lf 1098993770618060882) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056431) (lf 1044936275599491120) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 1135024766928781398) (lf 13624369291) (lf 13624369291)) (node (lf 3288719401) (lf 1008906383632629814) (lf 3288719401) (lf 3288719401)) (node (lf 1990887) (lf 8560117987306438590472) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 108864805060676) (lf 3309861) (lf 3309861))) (node (node (lf 12013723795) (lf 8043564121643404345360) (lf 12013723795) (lf 12013723795)) (node (lf 67624059232283) (lf 1008906380142968886) (lf 67624059232283) (lf 67624059232283)) (node (lf 1639371844329750628) (lf 127552744914956) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3359063)) (node (node (lf 33537050976269) (lf 1008901980485435416) (lf 33537050976269) (lf 33537050976269)) (node (lf 180326886834184) (lf 860288693830090772) (lf 180326886834184) (lf 180326886834184)) (node (lf 8121147507) (lf 1044942872669356068) (lf 8121147507) (lf 8121147507)) (lf 878287698908119056))) (node (node (node (lf 9463472261) (lf 131952938975267) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 1008900885806055464) (lf 57727649128485) (lf 57727649128485)) (node (lf 8191327264458147414166) (lf 972854494452875272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056865) (lf 13556596784) (lf 1056865) (lf 1056865))) (node (node (lf 95118293082253) (lf 819734300642705424) (lf 95118293082253) (lf 95118293082253)) (node (lf 16308953267) (lf 1080980470345105492) (lf 16308953267) (lf 16308953267)) (node (lf 7315693605) (lf 9002902895471056437256) (lf 7315693605) (lf 7315693605)) (node (lf 3211569) (lf 1098986069003436100) (lf 3211569) (lf 3211569))) (node (node (lf 10537312389) (lf 9298086833846011674640) (lf 10537312389) (lf 10537312389)) (node (lf 68723570860061) (lf 9298122896727891165262) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943791) (lf 972886381095862292) (lf 16040943791) (lf 16040943791)) (lf 3228003)) (node (node (lf 221207) (lf 1135009369000722456) (lf 221207) (lf 221207)) (node (lf 13557596300) (lf 12818677796) (lf 13557596300) (lf 13557596300)) (node (lf 66528306077753) (lf 884772) (lf 66528306077753) (lf 66528306077753)) (lf 89619862323216))) (node (node (node (lf 891795199122014343) (lf 981884785264377910) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 10994520702000933650442) (lf 837761897721184296) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 999919527894007962) (lf 882780298319003656) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326221) (lf 101162318004280) (lf 3326221) (lf 3326221))) (node (node (lf 11745239183) (lf 8264843985735028801552) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 8264961095818015064110) (lf 1499191) (lf 1499191)) (node (lf 16577781959) (lf 1098953083654602760) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 134153975529546) (lf 3350935) (lf 3350935))) (node (node (lf 14429642887) (lf 819740897712504856) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 1135030259722158176) (lf 680003) (lf 680003)) (node (lf 7852679251) (lf 4026843172) (lf 7852679251) (lf 7852679251)) (lf 3178869)) (node (node (lf 1564823) (lf 123153356161048) (lf 1564823) (lf 1564823)) (node (lf 1843345) (lf 134153237332016) (lf 1843345) (lf 1843345)) (node (lf 16846315739) (lf 101159096746022) (lf 16846315739) (lf 16846315739)) (lf 131952334995480))) (node (node (node (lf 92368641532036) (lf 963883583041880142) (lf 92368641532036) (lf 92368641532036)) (node (lf 1417386) (lf 1008898683561574440) (lf 1417386) (lf 1417386)) (node (lf 1585337444088922144) (lf 801715503818473480) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3277083) (lf 134152767569976) (lf 3277083) (lf 3277083))) (node (node (lf 9731956877) (lf 783720902826508304) (lf 9731956877) (lf 9731956877)) (node (lf 1107989974220161174) (lf 963865985822670894) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925227) (lf 972878683977482252) (lf 1925227) (lf 1925227)) (node (lf 3457353) (lf 1099005860212736104) (lf 3457353) (lf 3457353))) (node (node (lf 3959644179) (lf 95669054717976) (lf 3959644179) (lf 3959644179)) (node (lf 98531217821735768159698950) (lf 105012755988492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727597867109) (lf 134148203610148) (lf 68727597867109) (lf 68727597867109)) (lf 3539325)) (node (node (lf 15100813457) (lf 954857689472204828) (lf 15100813457) (lf 15100813457)) (node (lf 8929206032956583854226) (lf 945863686705791044) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140754468946164) (lf 882798990016774186) (lf 140754468946164) (lf 140754468946164)) (lf 1134996726765027356))))))
set_option maxRecDepth 524288 in
private def p26964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184a3a0c7890c251cf63c286128d2b1e0430944918e7a1242349c74309211a463a0849083971a4c0e5468f8d22072a345c695039519fe34781ca8ca31a2c0e541838cfe060a005c65100151936326800a8c931924005445188d21142218c46b086110be235842e886711ac21943c588da0f121e4c46d07910e9e1ae83a687570d741d543a586ba0e921f7c35f07dd11e623384789f5707e47dd4471868a3eaa1b8c36106e101fe238807e9f4b082c7d24f97868a3e5a7cfc3671f3d3f2e0fb847c9ed318fc7b44cc78a16331a7bec5751ef93cc61ac8f309f9312fc79c4fc783fa12127a8c0591ea13db62388f6c9e3b0d2478e4f1589923c5214cc34905310f4623a83d084e7082c1394277841609da13ac20b04e91176238845c876b0d941da42f9868e0be217ec34705f90bfe1a382fe87f70d9c1fd4339868a0ce2199c34506650cc61a2833084f3082c13c440186ce10021c6c363071911162398444888711cc221444188e6110217bc34705ed0bee1a382fa85970834165427b841609ea1c5c36307150e1e1b1838687130d8c1c443ff86ce0ffa21ec473087910fe239843e88cb11c4232446188e2118222fc47108bd118e23884629f370d9c7cd4f8b84163e2a796c4731e593cee1a38f3a9f8b05b47e1c7330cef1db433b468d8d1a072a356c76d0d591c9639c87248d9f1db43674fc18a76156a7dfc26706611d8e33887629f7b039c07180289f77119c31f847a9f7334c4713819f19ed3aa631f81311dda3dd47d94d499a9210242028d389a9335242058ea89f6f176c2ff4fb58692037c78e4fb383d60cec7d8c17b03453aae2048eaa8e4318dc2358fad07ce1c9c39487830ef61cbc390847b037210c2344c6ed0d113ebe0fc8fa69f5b06042ea83e708a13eae2ee833288ff119c23f437180860dc27d4c5370a6a12ba7d0c7330ed71db43b54eed88ce07b423d4971861e0c441838970989f3294627819f18813a466ac8eb9080e3bb252dca5b1f413a2e7d18a069a6b34d474884071d153e9e233863f08f63dac1a94fa586ca14542574fa386762ab219ac3450669296e186830514b53e864da830312f53e7e08e83fe9f3b0b2c014827103220cda7cdc47108e60fea7ccc26706650ade10482b69657101c6574a25944a0cec59543fd86ce04741fe4f978bba0cd27cac36707f9195639686549f270d8c26d838a9f2303441494337868a0cda7c7c3450bba0cda7c6c18903653e2e28a80a104f10a761a4829c9f130a64797c5430a7e12ba764c207010a0992757cec91d5e0e4c74e4ec9872a0e447644f29806e1cfa663c207011e099239fc4bd06d91bce39686f28d73043c01c84091e5e3ca409a46718e5a19c2359ccc719b210146584665893a127c2f445a7892a125c2f4415383ee18ec233852d01a20c6439787350f061d6434586b90f0219943ab8f87052603e407d85530aaa0974269804f010a00ac28384b304ca1adc359872d0eca194439f86a70016124411181530b4e072c30981750b960cda7c3c52d054e03441484f858c660d4223ec4670c7611f27c1c4bb005e085a363c4bb0d8d3e0635786968d831dcc3604ebf9f02130c25f8ebe9f03368425d8da29ac308f41198d609eff35dc1168dd29efb049c20042c980523c3416482fa9ef711cc0ad8029030a078a7bcc7830d713dde233847d03423dd639886838ef61a0a7b9c5d90bae12ba7b8c5db0c013dbe0be8452854314b415085549edb177c1fa84609ed71ba439bc7390e6d3da60fc83549ecf011430280289ecb17540c083269ec70d142f285350c5512162378484836f11c41a285e70c5506d60da81cd036d3d362488f4d0a45085625c82149ec3041403c4f559eaa326a7afc5dd0c553d7632085fa9eb7121c7acc7490d353d5e38f87830ce53d561ca8e629ea708fc1094f518932124c1c54f4f89223d363a387730e79084610182109e73080c79c4f4b8a0a147a7a4c5070a3d3d1e2f984869e8b03340d481ab03c53d0e1c78e629e831a8c3a34f3f8a461bc637887498eca1d2279ec5f30b113cee2db816105f5085e10182168e0b1c143b986ee9e7300d410b4f37802e003c03b4f35802e003c799c10500ed3cc6260803b08160db209bc409021e04da797c4c3042d3cb62db816108813cae0f681cb08f61a2c3c1872e9e531a74337c7510cdd3c9e38287730cad3c960a885a31e4705c4790c5c71e3f19ec39c876e9e3b14ec14e4525829e169417785c70a431b343c1876680ff176c230407d80fe003403e44878a4a121c2904f1b8a0a148a302c119022e078a14dc3490535180e30186150c091d1630985550f021e0c3a946c38ee61c12002c00500061b0a357c7730d5d1b1e2f985228c97192c3a246c38636158415c464f8c9e1b1a352c6a50eea1b0a78cc7050ee61d1a384c7750d490a5e1a482968ca7194c3844f178d4a1dd43584f15883a3c4a351c7730d453c4e1b083708d8b1b143b286b29e231cd4787c7590cc9056e0ad815f00513c360ae815900513c2e06882a301f53c26038807300513c1e0e781d503653c160e881d703653c0e1c783951971084e101821299c3186c30a818906691ea63d4885305461ef261bc2a5055e245a3d4c2a5055e1ea261ac2a5055e2492016c02d186a00ac0178ce0986b00b46228035186900b60168033007230da780c1f906a1) (q (ReplayFast.packedGroup 6 0x38c2871c2b30af20b6a870c2411af9327e64f90e11b1a08f470f50e1849609146b94c9f9902327c11f8c5a8da707cc23f8f430da61cea86fcf0d00520af417d50dd88221112342c7570d093d9e04a820b1ecd436e0f6817d1fc73f8c23f50d98616433a7a1c30b029e16941774eef9d8e3ab41c78eee9d2b3a34742838f1d2939ae73c8f431cd5435e0b08444a1ab17447bb50d383e605c2868c5a30b85433e0a790c48243049409081e2a19b13a41ce50cb808601ea864c1430359431e0d98f8d030e09e2862c637204f07cc81350c3868a06240f150c183120cda85fc06920bd423e0ab908e8daf1b5c3714fe983f23fa227ec1fd1f1913ee27d849309f942f6073829c8d1f1a3c07c501b83ee406c07d50bb807e033285cc3f1088142de0278222a127151484950b5852e42ce0ee82fea16301a40b850af8ba217e2856c67b0da142ae0208076a153056417b50a7852e09c478642c5858a3ef2852c7110e69428e0658f8ca143032c0d6509f83e63dba84ec16108853dbe23f8f6f0bed426e06980d115e1426620084289eef18c47bb50979f7a0a7284ac36706ca117a849c0eb053942460c481b0a11f16b4176502ba0561c3a846c689034919fe33b867ea1171a242fb5087808a0332134c2690535194e14c82970c46421a268c3c9078e134432983aaa1130a74843c1dd05f93e660758f988cbf197c37a508584ca013c35bc00b0d6d420e2a283e2a103018483fc4e304b141f63108600a0f7010479e8028a0f33dbc23f4de3994a378c1168d94a0ef19dc37283549ff7176c7fd4fd99fb2068282cc1ed0262416477650758d060692839c4211e2541c608d8334a0df1c8c399506d82620682835c353034a41a634386e8a0cf034c07c500b8c3e402a832c71f0e5e11fa831c185030e3c227bdc0bb1ef540de0bd9036a0c306140c38028a06f0cfc81b505f829e05c282ec18b03651a3e787868ea0b711fc82ccfc302e5415e30b861d0c01415632f874ea0a7190c2ee8600a0a316bc315504f8a660f1a826c533052140ee374873708fd1a460c4903a8ca7194c348504b81960a0a824c05900ed411e289827a9f1f099c80581d71f1d41160bd833b0349410e1a0863306a5410637e839ca07f07a44b88531867e14c281ec0d1054603e2156c4f10ab50a8639a87571e1e1cbc7bc82ad01a214b41508f91047203ea0a9c2a702a540ee133900b2073187c19b50378ba60ca281ac4cb1e2540ce1a985f920631d44371502f89c63f02816c6ff0e6940ae39184329f9b01a407d45539f9a154a814c1f700d2409e23f8fc302e140960308256a0470a5c14e853f04f1408633b8662a03f1a8437a501d80d203f480dcf1108fd40661a88fd702e1405e78682fca02b03641e450138bce1192808c13102d916ae1ba85ad02ae10ca298c5d302f618c40f684670e5e1cc436a86830ea20ca419381a3034a17e42fb8789010a141c2b0810d0a3e1d1c35786c10922098c15b85ab0a621a527d3c2af1f4d403e06983c907261552806c3531fd603e23bfc52d054a1dfa805c26705351dfe7f78fdb0aa51a26344877ea01306042ea8328a00f0604229500584ba0a02801c15102e140060c584629fff14ac1e34ffd8ba2114a7fdc3ad08c53fe625f8fc91fef3d642914fe583da3f927fac1950bce118a7f9c13103453fc6194825d05353fbe0f58fed8c7a0d4a7f5c6670dd13fa631f83529fcf164c2fd4fe59f963f8e7ba81a49fc3131c27c4fdf8eae15527eec5db08c53f6e375875c9fb31a0c33a4fd78cf61ba27eac37507393f4e0be85d11fa30f9c2284fcf8a5615527e6c47f1f7f1cdc3ad4fad9e1603ea7cec70d0cc13e662a2829a9f13132426d84f89eff17442284f7788fe17e47b7c7510e613d8678880fa9ea708e46be4f458de61a4279ec05500ae078a795c1cb0e813c2e334875c9ac3174439c4a5b81a603ea4b8c63108fd1e2e29d82988db71b6c39d47898bee12ec2fc4153868a054a3c3c20d1f391e160228f4485930d1c164478388ce3caa390c5a30e411e061a48f888ef707b47bb47799ac23dfa23dc63708f51dd62618f3c8a4b0c2c2924773868a3efa3b6c4691f591d961a48f988eb325c452d46b984061ae239fc3590e7d1ce62348f6e8e5b130c10b421584060852395c03f1ec10ad625c8f528413082415a420f8406083a130c20704c10996103826484c7081c13146ed83ea3c2a111c2050445087e102821e84430814110421d840a0872112c20504490ea61ae83a884bf081c12f42b984120ae21b6c35906d90fb61af83ec86ff0d6c1bf43eb86be0faa229c46908a50f1e23683c68d171bb434546eb8dda1baa36dc6ed0db51b4e37686d28cfb1bb433e46698dda19a20e5c73903951a1e39c86868e271ce438947018e721caa333c7390ccd1b7e39c87008cf71ce433d46a18dbe1a8232fc6df0cbd1b2e36f86ca80171cb4005465d8e5a197238cc72d0e311d5e3ac87568e231d6438846ff8eb21bfa391c76d0e451bf63b686fc8ea31dec3bc47298ef61ca238ec77b0e391b5e3bd86d68d2b1e0c34a46518f061942393c7830e4d1c7e3c1871e8e1b1e0c38646d58f061b52366c7830d99060e3a881828ec31d443b046dd8ea21b72383c7650e0d19663b286588d7f1dd435f44918ee61242324c7730c911c5e3b987168c271e1c30947438f16) (ReplayFast.packedGroup 6 0x1a62099cbb91806147409945658c720d445b685c28a3b100c89d42618d821a5a12fcff7042508260f5906a833b131401e8216826704cc5fa4183a27e1d02099c1331721059e040827a82672ee4044825f174600e45f18b6905aa0b6c0b38c09097e085c34b869f0d3a1a6c35786c10ce21d2409986f1178d04ce36e8301021a2f0418d8507033a0ae4104826104ca17c42f7856305ca0a2c147828d01161d0409981cb03ce060a0b3cba30bd6302401c8b69097e085c34b869d0d361abc36086dd0e9206740b38bc6833b04345e0831b0a0e098413282b90686082428e828f051a022c2b185650c7a06741728f2a84bf0b5416d8be5007a131410b869b0e921a5c36086af22762d9412f8b9b17fe2eac27f8495094a2dda12fc31b16d6098412f848f16eb002415c4b6b96ea2f020c1c31b03e218cc1aa86e90dc2072c34a8113011617440c14b65807a131410b869b0e921a7436e869f0ce21a5c36086af06022f041a2810d16f60c6c10482b905ca123c2ae826104ca0a2c146808b18562d942cd84c716fa17c409981f106aa1b943748677039605c41ca8b6a82670d040994b7d868604c44df4b7b807a131410b869b0e922f245ff84ff092a12946158b778a4617ac2cd4b7585162e725b6c6eb0ee11d2e3b0874a96cf00fc89a46cb85721b2c3494aaf86822aba5b2c5eb0a452d8e08e81468de32ffc24a84a50b350d7e283852282cf2ffc27f852281132ee404484c5180502266018ba50112059c896835f080e306a1afc35f0de21dd601e8b7a8de32f845e045bf86da1bc428f435f868e0c5c01e835e87df08b4109435f844e2dea0b3d12d174e059c5cf82cf175a10145ce803d178208a45bd4167a25a2e9c01e8bc10456084c34f86f302ce2eb410ac40506d9059e1a283470ade0b2c008801906020d1c3ac807704a502265d2808902ce2df41808347020a2db20b3cbc1011208ac0778c03007a44b4109869f0caa059c10a835f080e04145bb435f978200f45f4421597120d2c5c14089980600f45d28215225a0d7c1f78b63171e2df45c38089059e2e621f7c03d225a0fbc08285bf0eea084c34f86f31e611dd6167803d225a307c2038b7a8b7f00f45f78b6717da2dd40448bf10722131c5f584db0b7d0226044821287df0fbc5cf445384a244c21f7d12d174e0b3c5d6855f080a00f45d582130d3a1d843ba8ba086bf2f041148b9d178208a41af8bdf059e2f2a1afcbc1045200f4896821717aa2d94044c55f0812043c1af8bc1040a1a5c34f869d0e2e19c43b083ed07de04dc09a85870b12168c0a885d102fa079c31685c71e4a1dbc027870103961924044845282cf013c0b3806e97a3097413f4ba5859a2e945e84be1845208ac5e54ba5859a0b4489682b3174a2fcc5f04993860e0c444c94bf3807a2fcc3964be197c22fec1a58bde97ff0d141a4914897d308ac5bd4ba59862101460d4b7b97e6084a5b6c2530eb116fe12984f8842b44b45e0822f17d200f45b682d122ae157416682150d3a1d842df8ba5072a2ddc5bd914f080a161a2dfcb8f173216fc5c34ba589c609545b745bf880a16fc2c34b6f820a01f25b6cbe916da2df45d2839516dd2e9601f838f226a2e925b6cbe9007a2f0411782150d3e1bcc79884e3068a0d1c5ff8b990ade0e541658b6d00220064167825500f52ffe01e8bc1045e08548968bff22ba307c0088019059e30341ca8b76981b138c082825500f12ffe34f86f3080e0db25f9d1370d3d2fa65e0822f04221a7434c87610c9630248a68c091782134c11784ed17d230341678bd097d344b45ff85bf0abe2fa41668bf3174610243ba5167842245167ac851e97a70e3c5e94f33807e3cca001c31b00052e365c09145171945962b68f94a2c7131c20d8f12a2b714148ad516191760c144804be197e20b445f04bd197d22f441a58bf2a2bf129413d515d868a0d1c89682cb0ade307a8adc5490a3d45661518a30a2af0d141a3915582360b2a8a9c1052155454678f816ca29f2dec2df8b74a29b15345e8514b84f609fa8a4c09504f5451e04280a8a28b0d141a491438a2a028413d51418d2e084289fc46d01b2072a89ec307117d44ee01e84c506da1bd43508216a27341a40d15133810e44ca056c087015944de379836ca26b016479951338d3e19740565131868e0c5a897c56d0b3544b61a283472257049c2ba82ca9e2b012478a5129841e1b1689180a88007000400182650d8a0ae2890c34506924482893c30515451d8e2f98ad8856f15840868763056e1b2436086710ebe04d418885868ec70c1c18281350ec6161a892c08501593b262838ec8a247196434d511580924452890c09504e5447e21a83fca23b10d488dc4db071944662b3811507d9445e265841b06e144562659072a2271d8434e511180923c4a887c4cb06e144362648370a21715b47cf51099e2243a2883c5d30d2942860e881d72141441636686e0a01b18f40fa82af2019440e1058298a203174c2fc426980523ef413450ff8072083a87ec5a30b8143ee29682a70aa9413e06c904ea1f3185c311855aa1ef01a465750f5818243ce0fd81b2a1e306542f384609edf18c47b740db81b603740144feb9fd60d52877c17b0ba60c9a876c5b505fd43ae31f90e8a0cf07dc83350e983ee11fa873c5ad02ae0bba872c1510b4610c271cce390722))) (q (q (ReplayFast.packedGroup 6 0xd445b685c69e0716945cf4cdd999e3c0c6574cbf997e33741c78cb4858b0b140ee90a6858b18a4313862303c60b1417f5201862a2a828ffc5a5029e3caa8fecdb7046a358a8fdc63723f307cc23f40d7801a035a8fbc0bd005147d60a790269e2f3c5c11051f38e061bac1a881eb000147c6473806d117547be0308307130a260417e814902c226242d18aaca083410438751ed854a25fa882cc631b360e446d34aad86ea3f54219871f0df50c9629386231ad2479488283050a8a46cc1ce8aa31572097437d82f90daa1c3415982bb07922ab40e08324a20b188c8f283050a8a2a8c55c82fd06ea05845644f439e8644141a851eb86222b028f4c3071301479e1ef844ca3cb0a9454b51e3a3c628da816d02d08fd46de31a91b6a3c70dd451d51e183e236428efc1f113194776155896ca3b70aac51951d9812a0a5a8ebc1fb03fe280a8eacfc508fd474e1ba8432a3a30abc45d51cf854a0aac51851cd9466290c185896ca38b0abc48351ab89d62902070c0e103ba042a81dcfab10f33dac43c4d918c7e40ec43c4d818556290a682cca101e634126b4c2af122131a61538a968f0f007c0664763854a0abc47f434d855e244a055c6191ad236fc055861f069a1e1c1a58d8d098e17f43b18d908f0f46ac6c0434d8c3202ac30f86230a9e36548e284c70bfa1e1c157834b069a244c56d91c918d2472e604847ea393168c2d28acb154a471e0b082fc8f0f131c3c351c59b2a02ac1a58d8c9ad719745c740ab9ad602aa070c495092618a48d0810b01c2037c2a34d6b898e36f25f8c403089902ae30f86190bfa36540558ad90f0f17cc6e040ab8c3e18642fe8d950f0e37042f980ab15b502be2d285c68157153c1578913069a0c041ef8ad5062a11fc55287330b4a2fc2000c0af000202aa634c3df15a91e1e8e28ad9231a17cc5208499092e18a430f862706820aa414f8a05121e2a540c481fb01be078c19a8d6b05e2047c1668233035a31a405d8f3d0f0d47168df85f309f637128e1c2cd03593d167a28f30a38301647c951bf855629128dec2af0556239a8ddcfa108fd46e60fd80c1021546de2d285510b8e46d63b58754a367037c14b51b192260cf448151af8e6a1d5c2a851ad95060c444bc51ab95ae46a6188898ca34f39a41ca8ca0a34b291419e8a34a3470a944fc51a1839a075c085519f83f606b28cec151204d466e02c838aa3332afc56c91958b022b5a6b4cd6909c636546df854d04ae0f348ca51978c3e463456c82cf066a0d040c48a04a32b187c30c860115b217cc6e08da909960e3c6ce516787ae151a7a8c03717413a0e2828e82879b0f347a84d69a32608d46b4854d22cd464e52084e5148546460fd810aa31f29141a089e6a31b2b6419e8aaaa317187c30c8b68a2cf13ac56b4be3897e459a130c56704c11c665f1871884d3440c13451899e5e0a7282dc1f320b540760f7901c859312ac1644b9f8c5a2e7a84fc631213d42fe0f790be8eff18f43bf5187806a084a8c2c03904252e6e1a28b9aa30700dc1b65181897a3c6a81ec1f520793e9e0fb8fa688f7119c23d511f82ba0bf23ecc5b70fb12dee11c8b7a8e1300f438450ef867e43ba885c413223d410e0f59042a0bb07f482e4f2983da25c2780c3591e5121e631f8f008fff106488547f38fe621e419d87fe8fe70cf41a087f2a2ff0a7c4014249993e08ec1248c66a2fb02142838262a13b16dc84e517b89ae136431551798b4a0bb28bbc267174945d623f90a5079145ce1f8818b08c145c6250849909e545be02e8388a2db07540e781aea2d714341da516989ba0e2a870c05b03c50936123824d21c103760fd80dd03c545766fd8eff22af134c110514f859a06c25b9cbc1045a08a45b940e188ea03840f150d783e205b23ecd0d702c2104422147d78fae1f64257514d83d607d40f888b6a01f14ac06986e90dce199c3898757201e03ea29ec53d095d44de069852b079115be2b7859aa26b025413c51318c32187c2fd4ff182ea075c7f8512d82fa42da889c1ed034542de0f681a4a08b07ac822506b81a6035432b80a8a0cb0c1c18289dea09b18dc86850338c6e07cc83290e49fbf1c7c3b34be388222f8a2c3c4090b0d3efe88982129f37025413b42b5806a0ad27bec11505713d7e269804f0472088279cc1f90c7e30c61aa8c1f9ed63eaa60dc0111e25303625c8f388e7b17043b5873c98133e842e347058e0a1cfa5fdc4cb083644425fac4a508012fce05085150769035e00b80cc81ab035406b864897e31dac2e34bed855e2fb25f7c0d920992fb631e852b03ea2fae5f483548cb33efc2aa464d8cb219325f4cfdf0dcd2f9681885f697c715b47cd4be186ce3df25e3c05907112eb63218fc69757168c0a8863906220d5437286770e461dac0b88ba788660e4c2e34ba58bce065419b4ba38c6617448194ba18a0a16fe25e85be973f119c2c0847b1f42170a5cdc6411ebd1c6609084111f2919be02982208cb719bc32d46c98e321b225ccc6a11f912e462ed845c971f021c0544b87831611925bec04f04410ea6043850507512dee26990b696ef0f6c1c5451d8a3a084a5b5c61d0c2e2da62ca85fc96cb16dc86b4709806a00bc61e426d84da06441984261822a0ae41308216821b00e418d810d04ca1ad4357864f0d2e0ae424482168de308a4109451d8e12) (ReplayFast.packedGroup 6 0x188c1c8873f0806153c36fc403089a3b1a349c195031a0ffa2cfc257044e335c24a91b3226a1514144810701fe138c293863d0aa21d5437e83df096200bc109869f0de61a5c35184c909c6167c6f6866f072d167e24b84b1092618a4313862307220db42018ed10a9f3e4c1c3801900ba078c0ca844d07fe1102292c51d0cdd140e31b84fd82e20b7e78f85c2843f02ac0598d81043e0b7c2a283f9921e0f161518a94843f12542498547051202ac0598d8105be089c25885270c46243c55b846d01a60f1427184c709922b5c8988ad90c5a087c030825103ea0fe427e91870d361d2428f85050a060f1c38886130b4a168c55091c7158d13f603080d319de03d4330870d078e0f24282866f1e82147a1fcc2270a4e0fe401a82130d2e1a7c35186f31bf619bc1ce83c90e1a1bea1fccd0d1a46160489d421f95ae18b426484c709c6034c2368289044e12c4293870904261a5c34f869b0d461bcc3a481f504a60c041fc851f091a141428183c70e1e1c54388876b0dd6184c8df8f850b4a1cfc2f9821f1bdd0fe638482130d3e1bcc34b86a30c5a034c6fd866f07921c3c3b591bf227632cc0798d0c878b02ac0598d8105be243c55b80d3044e12c429383c507c6095c0308255060226340f783f9230e1a6c3a484870a3e17ac28283c70e2a1bac7c28341231a13f450243f983de034c113852701ea198438683c7079b14145f143c585be2adc24a84930a8e0a2411384b104ae466c12a83cd006a084c34b86a3078a0fe476a43c58602243c1138527131a14941e284cb00860dbc8988077157e2b64026919522b91496069838f1be60f24269821f0e1e19dc85f43cd879a132c1b78d23226246621e2cea1078a3aea232ccab0cde31c21fcc66f1bf10f169088dec86f300f410942df8ec615148a0846d05be089c10184b10926149c8cd83f90a9e153429284c7099235a41bc91870d420f141bb8cf106b61464349857b0b9a167c39e43c58a9a1d8c2a291410a4e01841ce86fb0e1a0f141df43798ec615148a082890dbe0de41bb846519dd1b7e6848d13226242dc89d452587f2124c16f87630a8a466c11384b104aa1b7c8c386970d4615343b1854522820a2411385251d9d1b7e2a68d1e8a4b310c29243f989260b7c3b185452336018411384b10a4e1b7c27184c7099235a431a85510eaa1bf41ce83f90ec615148a08289147a00d4109869f0de6310c6fd8cf1a2620d3251eccf11886344236fc2df00c228f41b486de99b3006403b46df8a4e35a431a84e50aa20e7c36f875a947b124c16f87630a8a466c8a08289044e12c41e6803504261a5c3518a3d1daa37e4621c37906ee088251ec4e51ad10f361e68d21242e343216fca3d0962089c12b84c90e12084c34f86f30d2e1a8c6b484c722620d34129852505be310c780858119b13c067808cb0a37f16042e44c43988630f42c0873e947b095c6b484b1044e132438482130d3e1bcc34b86a3098e44c41a682531bf60b7c65991bf19bd0b7e3b18289009e087416f8a3c9bf737b46fd91bf8b020db28a0c2af12090f161d083c4a24718dc8ba50b78b020d326c0c0b31b02448c48782a3152a42dc8a05123a24636028bac1f708fe3c4407a466f89aa19ba8a0c03f0c52189c03b8f3700aa015c12a8785098e0b72891c7630a8a189c1f1803f00ee3cdc02a80572176408c0fe90c29b0302cc6c0890f05462a5412990b7921e15140fa898d0602243c55b80d3014a01a407a86630cee42fc9004d818166094c0598257098e0c5451ecd6923a2139431a8301146a16940a785c70ede1d9c33d86cd05da0acc86b812b05b514966b484e50c6a0c548e88525146b0abc480487983d60d047c240b3815602cc11e823b237a0aac1ef887915a11ca639486e290f3263431f8623204e47840a4814f154202f48c6837b85760bfa059d1bd0166201406f8a4110f228d41bd834b00c20f7c51f863b23ba416c09581b4946b46f452083df147e25b48f083111b0121e61ef8a3f03f218ec08581cf03f625b423f872f0daa279c51a918b10f128d63118301060a476c17d918b05660aec52290ef146920168e78a4088cb08841fcc6a322810dee8c5918e85d700d41629146800300d400082c5a246084a0d3c17d211a42ba0bcccd11d620e4476541039bda0e446f940b3a37a0f7c05980bd8c3e186430040b3815602cc11e8229047646f41558ad1053e2a5431f81f915b2029424c861f018228141a083510dca1ba43678687208a42dc55581bf02ea0cd405e82b305d631bc5508103058902ce8de80ab14820f7c8c591cf0a8a28dc51f81f90c7a20140528203093212c430f8527148a03044f3918f1e52069c397873100721c343418213225a42dc34b8a3d038205d40bb817922ea0f1c32483a1009a0dec2328a3b07f202cc8fb487993ce46fc8c788791e5106e62238fc682e717243b7867b02df05cc0dc816ea42f0e3c6884f75837e068a0d3cf291eea069a90ac40b227546f68de8a410552243a909c38b01ce0a5a8d3c18d1e11340e31c901899fb30ec681839519f9315e4bc830514b108c6123823118ad3a068d38e80a03307c480c521180a6455a907c36f0999483602b8444a41718dc8e5520998ae08d4633520787be29f2902cc630466358a901cb6d06a13c862d28f21217d476607191d89e8718e40f88f42a14f)) (q (ReplayFast.packedGroup 6 0x8fc8fe45c982b6110a11fc23f0b91181e218908f07ca0acc2bb45c9845237da2e2c5c90c0e17128f0c7a70f4a12ba124c249048e327a8ced19d147d46568ca8910a2a3454448651db867a174c8ebc5810bed472604c8276a36f0364688c1571a211a262fb8689034544060a89018a0f341e488051af86224782688c3750b5a3442791c44b1e4611328cec29f152546660a7919898ef08fc1148c76a33318c481351978682340a8aed19b04ad40ae2078444951b0d04501404d951a0f840264f2387e22d926b3c24b046608f46b34a8d809a0f74546890d151a22ec026853b0a723c8c2788a8d0c7e07e4293890511fe0364037891108fe113418887330e5e39dc3b5870d062a0f248158900a13f07cc5cf85810c16427a5b4c31123c20cf41a08a8b13f2062419a82b305761c545444a8da32e013429d861f0c322a345b4915ca32f013429d919585462a5a546c04d1e4614ec8a881f722b214e423d87330e7619dc39186eb05462a341888f850dfe42fc19e8a9115122a2c8b5c3151da1459e0348ceea2bb0a8c54c5159854625fa8a8c2a3152542de8a885c2a05743641c980ae9eaf007c00c80ec9e833f147dd4f23809a14ec780cf011e460a7c47f4f2391ce3c0615491589dab0aec4764ed185763cea763c16105fd3abe0ab84309d3747648114dfb9542436456b4df995a60c2c54f4df3a04a43626f6c1f303de23da6f5c6371505379e5698ac90c7646726c0c4e5236d348e15d82da81030c340f88ad10c7e02040df814f02a22a845638b65213a0f94568847f0e5e1c9c56b844d09d60fc48e58acf0c161142690cf0f01e9344e0e684609a2340ac1e44d0d87ce10c2684c311060a2c82678c151010133be0a886ff1eae05c2671c3df15a1337656c8a0519af0d0481d40b383e602ca659c307015d313e0a7830b072e02ba621cd391a7e0e3c6a74c3d862a095251ec30104a91bfe0a886fe900b075417f4715829e45e2384c2b322f11c0e27281f901651bfe1ba86fb8b4610ca36fc14f02d9195627280b28b330acc16d454f838a0f22246d03b153d11967578cdc87f31d8c1fc436f900a473c14f8a94864b25fc152898c843f18140b1421d8c52189c31182ff0656078a070c5a50616171a059c63b235e11fa055c5990999020631f902680df1664907404d80de126c059804d00c226340408ad70c7207c4128830101562a842d2814f203205c433d918b0ede2b648cb85c3232a13341b78abe8157126c0598315010301bc56b806f0936087c05980ef044e02ac25880810936087c037804d00c2263410e80e115a1087631c83110c46409c86c814905fa2a82037c04d093602cc037821f01560f7c2498623064a15148cd863d054a0c0410e898f131613940fc91cb0b4a0c544c0421d8c7a0944180806103e2087456984e5062a2a7c1cdc5a5029e3c8a1cbcf1f02e108760f8863d0602089c258905b03fe11fc01c8149029e053439982130dfa1a5c351821d072e139418a8aa2872f0e7c6fb8369089a112c86e84cc864b0a9403091ed23ca2a4c86c8315151107fe31d902680df126c0598255009a01bc24d83df043d07962f98e7e81c3125424983db0a8d01be26384e300c2187c30c85270c4618f40378ad3131607c418880e11a0605c433c867b0bfa1d5c3b78ad50aa217cc2e440e18292053c17e8a9e80df18f427180610c4601bc070898f204e05240a782fd154503860fc863d0c3e18642938623239611fc6c887330e6a1dac3ab85fd0b9215442f991c880df138c030834b00de0c944c7406f89c6188c18891ed0a8a47ba026cc43009a126c0598ad701c22b4412b84e303f201ba070c04d0936087c07780b3044e02ac24a84b109260f6c2a3808185120ac435f8699042101be31b830123961694900404d9886126c10f80b3015601bc36f854f01c207ec0ff82570a8a0a2418080ef044e12c424984e3098e132438482130d2e1a7c34d86a30cba1bcc3a4863d01020dcc1c5800d009a00640f28c3d196631c465a839b044247cc24686c683cb084c34f86f306da100c0a38c41189e0002040c08106da1192040c403089a1bec65c406f9886126c05980ab043e1b7c2a780e103fe07ec0f284b1044e00bc10980ef0c7a46842a2869f0caa0c04249861f0c3202041b9838b04ae0034026801909c6131c0378715072e1c0c37f86eb0e6a0d4423f91d70bfa0d0456a4715805e084c34f86f306da100c22681470e2a00040988d4c8e2b34747988ce28103151414484b1044e00bc109869f0de6197434b86a304ae132438a8cd7015202045c78cef147a19bc6f34cef8c3e45ac2308e9f0cde37a4676c44d07e2112a66bcced0cde342238ac36d0806113438a4c438936094c0594a3d9d362e3c684471587223b1a36fc4950926126c8b3821e8b3f0a94549437f89aa0dfa2a7c0ab0166087c12b82270b3e153c1ef86de8df719bc63946df892a46cc89a810701fe13246588545051213242638497096218a4313803d04261a5c34f86a30de61cfc2018c750cde1b7c7c9801900ba078c0ca83ff0d65153e059821f044e02ac258802f04261a5c34f86a30caa1bcc1ef8495236644d42a28289020e03fc26484c709c60c0407786290c4e153c6f5804f0cde08740378e9f029e3e4c02e81e306560b6c095839721ae19f4381454f8a8a125c24986290c4e) (ReplayFast.packedGroup 6 0x243c188819b12020b1e0f9847b1f423f0a0cdc8ff0a72241406c83110f4a1e9c7d4861f0c32188c81d819b11aa0b1c81991b083370c440cd81490ca90b66040919507e60d0c8a882d9224e409a16cc08107e60c44311860701020fcc8a881f302e20f1423d87330d9e18dc026861f0546207c5b48a991f52195415f858f02920b6409591d487e7456445d4343860202048a88f0102e201347ba890f0f4e1e947d48315120216948408907029e07cc23d83430e662424367870907e5066e31b81f308ce11ec81d91d50e5e066c328508183e6187c30c8b9f122640ce2c785fa9eeb02048a883011eea409e15181f308f61ccc33b90bf15113dd604083151e010b1e29a861f0312430419a820b04ee0b1c7ba4fc38c6e420219bc5350c3e0cd419b820d058609dc7bac0231f512a4615d82fa8d532afc550814f1f8905c6040817123d9163630f90c1152206b229ec58d0bf50c760f98b9e82e302048f28171224e0bb429e85a50c6a020430f861903e60c74354847b0e661dac2e18f5f8af217fa18ec1f30102187c23d87330d9e0a945b442ed854a2a220b8c17105da0c726a7c18910870aec19a42ed82860bb406081b482e30bb41ef80812346479418e859f062202040b886a90d7b165c8984607841a0be20b8c0810a920dbc18a846703ce18d4176861f0a4e188c23f87330e5e19dc36a88431e760bec35e814903aa073c0ee85a302e2441c030860702160ce4548c50f1f35210e15982bb21de181a41fcfa10b891b767ba816c863b0c7404082ed0dba020435e82ef23ca18d40f9847f0e661dac419c31120651b761ef859e8da71ddc2fb46bd854a2a4227ac4d709e91aa61528a988a7b14f42cf4607854a2a2a29ec3df05d90f1e26b84f2863b188c8e38081062a473a177c2a5151d0bb60408762811b150429e4081809a0a240408227063a023407782b10d7a1a8c29d8ce30a76263429d8ad70c6e21044228f2f03e60bb45638fc315420c2c17742ed83e614ec56b86370a8a14fc2a182890c460f1c550814f0616169481382ed0da50f1e2799226868707e41a142ed9ebe472a046c53b063a0134040808d05da26321a1c63f060e0bbe23f86070e650bb629d8ad70a760bb4568890f0a8a2adc42088451e5e0c441778ac7063f07bc8b342ef8a8a150c311844724390bb629d890f03de21044228f2f0c462b5c31b847b0e660bb4563883315420c2c30342ed8a8a14ec55b890f01a6149c0f78ad708f61cbc38683c906e621048fb8d4e811b14ec18e890f011a2afa16fca0506822b62089c62d0b02170a046c53b063a263429d831d15ae07bc2a2853b063a2adc069846d009a21044228f2f108620fc04082270512149c311806905be3f0c550830b0b4a053c85f86730cf21b3438686511e1e0bbc17683c9078e023407a866f00a6044c35586a900161b7405386391a061a5418f83429f8714ec42088451e5e37ee311883285bf18b42c0883315420c2c2d282df217d36067e1816a9a9f01a46fd4d3f9a7234fc1c88c4c946b0c1455245fd9aa215346a745ab9e3e435a18ec5ab07be47446b4863509ca15148a0846d009a150c29f91e10102149c3118833224e28d4841814f0b4a3604057876f0ece1dc433d86cd0d2a1bac85f917912120acc0f883f306a2471418e85ef0bfa240c1a688d5237306247cb5083a41e1bfa2fec5a5029e0c440f8863d0c3e186409890d70cee19ec372876f06a2170c1a085790bfa0d32419c315243d181e3b586070e0715e486845ab810201342d5898b15a6139429d854309e618f42a2853f0c4607c41888703244e4894562882b80c23c92381c31103e218f454f814f1bce1dbc33d902502e116ae31d80810a7614fc2a18545009a188c0fc847d0e661bf43b585ab0e06379c4c7470389e626049129227130a263c030898909ca3f522d5c1f908fa1ccc3b58723210647bc06f863b0a7e150c2a2804d10561c0c89388332076053c81380611bce2ae490b91b90b56281c5648fc515820fce30f862307e616442bb521781be0b0c90b91b29bcf13946594703809a15142a1853f0a7613cc0408623244a489c0308703147a379a381c1f908fa1ccc3b5863b0c3e186429384e50e060c448d78f250b8a15e42f985fd159520ce0fc847d0e661dac30f86190a4e449c551848d09ca1c0c2e285790be64882415c82b23ba12bc37f84e519660d9c1b1883316ca208a913d22502c2466c17f921116c9489618a8258a44701140a346a58d4a0ae2910c5fd1549487e15f82f8a3c30abc8f0521d87e6486e220843d02be0e2a90cc36706c610f2893c311224d485e74591352321484610683670aea12ba840d0d9210202ba3e4c7c70f9212ba8eec847109212ba415c829105612ba416c82d105e12ba32ac2bf05f5020629d804d237a195429d898d23de211479783df0a762904186806d15a218fc8138149029e2a8490880808cab14ec8de83df0556477429d8a3f0caa290a908c53f0a861514311838b23660bfc00b82c704f119560f8847d0e661dac30f86190a4e46ac1888655235e17142f992108c0f16b40ab861f0c461c8c3678606a42315e42fe8a449f8b07cc0988fc51dd940ce0a8903321a210248ea520f8b461c7c3b385c6a3fb12fc10951f796ca0d9c1f98f2ea3e70fcc22650838a76420a8d5c4e5235547be10591b2847f)))) (q (q (q (ReplayFast.packedGroup 6 0x110c6c8919d11ba0364328892b02a2055c45f492b918e37cc495518d8d7a095a690c63708fe431439a81c51a41140e28191418d7a0952281c04d0196140a509c7510be9140e18a914116461af44718a13060244fc2819167855e46c28a0c31516461af44718a13060244fc5af85038b4a053c0f991310af2095c0308502942744fc8a08315060211dc6f982af1425450618a913f1be62d7a471cb2322ce238c5918c350a72029484d81f300d203d4787873521d5238e5918c350d7a095402687c10f7e409c06588e2a04f187c562918b1f51238e18088e319ae255a7bac6370b46472a4a4c2a511ad24b609383fe92531a542f685c08a6b07c41888535054a24b48c688e08d7b155c35e47a98b4a0c1c7e146bd809a1af42718b230c461ea461a913f12523dd4188893f855e0a8c31c8f2115c124a602684d709e6377c59187a9127e1af427186231eea30d489f804d23160c4473b8949088e0c446fd80cb0a6a24a4152834111c1252661a913f062218e48a089490ede054433d90d702560b721bfc05306fd24fe2ab8b230d7a188c49f804d0f523dd27f3c03f00ed3dd630380b90192405a49fc6bd1646409c2268fe7186a44fc49f8b2321ba44fc61a80a5234e3dd27f3c44b09ae13c429c82531e6e00fc8cd8077003a006c16c4f7589ae138c591804d186a43747ba84f296bf2d7c4964f758c3e18640658fe71ee9409e35e8b230aae409a89ed1bf062244f28dfc8cf060a24ba813cc35227e39dc49fd0271a1124c60fb920a8d7b155c35e49298c7207c48198fc30dca16943b58929237e24c246ec8dd068224fa8cec8d70682249a7bad19d1ee946c61518ae096bf0a9448a46bd809a032c271825116be2c8c1808315227e0a8c35e51a78c6e01a481481c522e946766fd82a519ae23826fdc927054a255235ecb23186a37ec1578ae1141a2c2431c8069029e406229ac8d7122a3dd429a86bd0262246a5afcb23186a0c0418a8dfb1eea0a9449688e112aa2d7c8c64f759246235c48a89271eea46362d283411f8545668c689499292247286ed15921b94636151918ca2b30abc8ac518d855e2bf286ed0dd129925261528948a2cf459c467517985462c128b3c2a3134545661518b02986b456461a82a3160d456661a8952a27f44fc15782a5117945062e380af0b4624aa89fc8cd0546268286ec2a51241251e08e84228b9f25444a385cf11bd3df62b08f7c8a7b187c30c853ca16f04e40d65019868240624afc30712bd269e18389a6a16b0c1c3e750a7806a47f2852c30510d10b660ad82d884db0aec136509f8312470c19a50838322469a591c04d16460a1a840c44d1ced40b6816839c9a7300f401c8d3890ab22bc1528854a06718e41a84b2786762c9a591c0c30099284e5918a1319ae2c72813c2a513253f0e31c90a69eeb0a940f881eb12b93d0e18389b29c0f143c13d4dfba3160f1c12b4ddf898e0f1a66ec4c9078d2e9e0fd80bf02152da626e838696bf07ac0f88967054a2572562c58f1eb90b2688f82c88b9348642e442d98c46111416c83671f512aa601e8ba0904f1134225862305b2209c222840f099a3ea2549c20b0501151e314861f0c4e18648bd83c7092a151a548c63316bd164e2c99130951f377c1458e06920b3ae477d838f1da521162728cd51d9e0e4475a483d812602440f1483b808e033241bc05b0715153e2d183750a9e10ca416c2bb1f2e075417d4827a1ba112a40fc01f028d1b2e18586ca8fdb0c442e7470f86220d0a36ec14905fd1b2e31681e7026216040cd42d985b21112163c30b058d10be105820d21690e661ba8151202a1c3c33b86fd0e4605ac1cc8407085d1aa61ba847f214a405232ac521015d15de1fb8576878b2a24151890082e308f4639408183d60d047c28b6d0225013602683dd02e202041e245cf82a2168c0f8863906823e1480c86e50e461dac5d3433783ce0cdc1a8458d951e0a8c48343c5878a15761ef890e8a6b07c431c861f0c323d7c0cd4343826207c41a08f85066f1b9437486770d0e1b7210dd1690889066e0a785a5216d01360b8819b009a0f844c6404d833605c402683e115ad01360cd8171009a0f84568404d833601341f0817101022104422836f018243d40c381851e124682026c21b009a0cdc893855d0d7a18dc30f8619206614dc29a882d0686053c7e287ed0fd63ea22aec63702e2281435e86a8866f020402686231eea0cdc35e861f0c32241481985370a6a20b47d487ed1d52209a19bc3110c46020431b817106de281418a83370d7a2afa19bcea91f8a2aac0a48a90843705c4040804d0a4e188c2c68ad1107220f48ce8ad50a7218e418881f11f522ad4236821b066e2aa419e83510dc2441c2d285a3153e2b1418a81610ca9086e236855d03e20c4431c8ad5152620dc41d852714060d041a886e50dd21b84367876b1bf62a7c0a785a51e8645e489f91070d2a086c0bb85cf0d9615fc2e1458d8622207c0cd817101022da40fd81430b1a0f8466e458d831216327bac81d0c0e0c548bf4cdd95b22aac19e91ae96d3066c0b883e119b90cde0c48336903f05c440f83e10335241629a861f05760cdc1998823832209da40fc1f30c3e2b6455f831119ae427c5cf8a05231a16946a78aa08687208c4108fa885b347cc221419b82e202040268f0122a246541f9834305b2) (ReplayFast.packedGroup 6 0xe920bfc087074d022e357808b04ca05fc32443ab8a0a0eaa378c4c50de141be23e906f086534661a08fa69a1f342c687838f1a313e067c08216847f08fc8df52578a763c74928d251053115ce24e849509f115c62b985710c5549562d7862b0ae61112929c4051b6549460718278a49f136c41b8f1ca49b15ac2b4862a8beb17442fa524b827204fc7de4fc386823f0a8f0c63d23c13c2e31e86ed1e1643ea924c355038a1b9433b90b0a48f07d41829077217d3fae0fa8feaa48b168c2e35243971e3c9c1d44feb9fd603ea920c2af1b2148fe0a885a30c720d5437286770e461dac86b90e50812170a37dc1510df542c60f790b09faf3f5c6c8523d8c6a43a439987350ed61d5c2e0923b8c22155291ac3111ed1391e09f80c70369294e6448e47072a38b233cd23514a60a8c47c46278cf2189a91cd17b09e548de12984faa46b0abc15288e896d30a742a28b68a12f440c84b523391f60abc541523186ca0d841df522f83ea0d4a8dac4e50a5a46d487e522783ea18f4913522d83ea489e8078352936318d44d847558a5618d427285550eaa1d6c3919226a4573fac07c52298e4a489e389854ea443127c279521f920e0abc55f4d979b2e38b290ec49f106d48667178e51081634c28dad1b50aa92f76717839519152f4e5e98bdca42f38bc72184071a6142de0e881d7017e467c85b813f01b53f3e1558fcea41f187c906c6150ab548262cb8602a03318d480c51fd819606d28fbd14904fd47b60528282a3d318e48f0c1f9186147560958fb2a39f13bc2788f72a39708f485349eb867a27aa516c33d1459332e2628cca958b175c562471586161c5280ac5332029471e2ed9000a0d716dc8e34083810641aa8e2c05924193cbe01d8ba09b0307cc6c042c385863cba865c0592195470e02c9168a37f35e4723822f1ba946c61ef8ebaa33b187c3118445232f07542305179813e115c0cb4e29a2f238a28c6c29f05562bda8bccd75045e37428b3ce4d1c6e0e3c717515d861e277a653c0df0215092e70d8e790496326a63bcc77194d3d567aa8e78a2830aec2385129859e0bfa893c131066d444e4b683111485333e6678c73045e318a860ca33147e25b486c8a42a16b053c7a0c1ed02623d027a9c1eb13e1387e70f8e17072a320277fd03b147d3b5e1ca83911dad2eae0f88baa9d77165c2264d67841609fa63bcd6718ee482272aca4d054a29ba6e2c4c11b89392e0188ba098d709046354b5f85ba2d7c16b4de5898639526e1c4b91dfd332e25e84b71b8532b625c84bf098a3aea62ac41316c5312e6568c471896101462a4cad995a102c2038cca995b32d42048cac9bb30bf43ac4d979c96102c6974ca79b2e32346538c589b2f365c7a98d5a9b2f09141168dd8848732341218c58994f09141178c6a98df157c2c44c5d9b2e329c62e822f18dd365e6f28d970472357a6f2c22d048a3792852cc891baa08b46bc506d94ba0cec4f9506596ca112a71cce31227635f2715c2ff062d321e7158c8d190e0e3c6424e2b9c720e4c1ca8e2aa06f462c2c78fa89353322471683911c6924b618389a88aeb15d44964fef810a44a274cc039188d3a2625e8ebe995332a474c83951d112fa631e8be91fdd40ae89391e9131d2856226902b0895066e185819a92bf257c50a48dd8c7223741aa4b23964628124afc31112bd406623e84e50cb126c6272855489bb188c26e921b16d1253e832894f062226c27edc44d1be524fe690893e9a97352c2028d3a9f8705f48894df39c8e38d41c78e2c9b2318f41aa4d21862242d25b6c1f102d52d7e08d81468aa718ec2a94b3583ce41b2597cfdb1fd92c8e19d8aaa963f0c5417e4afb862a471a411c47110463e5a514c1f903e207ac4b24a1b94520cf41a08a1a94532cbc19d8a28955b099c86042c384ce0b0c2384a2f8ba205f42284a15942a0c144b44a1f83e207ac4b4495184ce09fa36dcf290db640da4a7d065163d25060618286927f42943f2492b92560cf41a08a1e925728bc19d8b3491c70abc47148df8b023dba46ecb6d0b890e5e0a8839721a1236e78382fc909f050c0da482780d213942d1815115591ede23585a31e551af60e7848485b30b64143804c8a6b16941858fc309c6053c18590251a05140e8b38b5e85b30134065850305b214d435e804d07ba45e406480b90a7214dc31182a3109e267c4288aed06220c7c57d815b22ba209c2e442d9817a14d41ee82d88b9f0cf41a088da85b3013429a85390a6e140c35e8b23129e232c46f87b70f722544188870f128202e4064806f22ba0b642e74535809a032c05e85348cf30abc46e4535964630d435e86790a69238e1518b088cf3029489f825506020c5433c48dd85462bda33cd167029e07bc49f8069217e139433c8f0f01ea03445069197161114d65918c350d7a14d412a462792860a9448d4535a27e0c545af814f060237ec31c825700c2189c27285348c4f406447045038d7a140c29c8627125607dc4718637014a11fc39a8f0f11ba018412d48dd83ee03d446e80d301a20c444cb492b814a238c28185390c4e0c040fb863708fe1cd478788dd00c2463246ec1f701ea348406980d1132d189e8a0804d01960c0418a918d03f2238c31b847f0e5e11dc59182010a0614e429b84670d7a18a431386231fce466c00e801b00ae3cf4413902702ea)) (q (ReplayFast.packedGroup 6 0xd841b18464879b0d841b18499094213e423242b99b2608f4651421586c60d842328ee706ca441410a8391047a0f34760421586c20d8c88284c5240a08546498367198a04542b3836519820d8c65c82031dce129c1ab817118e6084c02986970c921a8c360808f010e19bc15c8c7d187e0a2418c9148842b0d841b191051be20e441b38361042a0b3c1668c4b2275085601e84c506ce37c41c88cc51dce326c11d82130d3e1bcc59582d1042a334a595c03d098a3b9c6f88391193608ec109869f0de60d9c6628361189a2cac1b64df186c60d848828ee706c632e46f8823306ca3b041b08465079b45c42a483cd1d954b1e15d82f905ee187438e5205806200f46314ee786c20d8c4d44171a40a08a40b84857a556215a6a9c45d114d35266a48eb31aa6101c77352c596ca2272961c86b16ca227a960c0c304f93ed636d873104ba1a0c14180a51f694afe3ed90130fa14af61b18367029e054495dc86325732d9444c52b78c6e11e2767c3631d9d209e459888b116a1f9c413889ea56b0d841b38143084921ee459887b1116229c45a87e710d614ac31a818108da034c2ea81ef23fd4ace3f88b650ff114c62988f28a563099c14152af828610a2956c36506ce2e42955c54506c60d9407583d09dd3007400a80769d8b07540e781b09a830d8c1b38ee9071e3b142038d409dd33ba42038d54a5533b8475684051de54a9e06583bea54b062c84a482f905e1fda872c7d51fa70d8c1b3814f02a22232417d231019620ba446c85d16ca223236bc6d71ec91b4e2e88fd30c5a160439386d29fbf168c18890e51fbe170a516d11314593fc619e85d31fe14a8e15488d491bf0cf446f52a180b245a6849916905394a7e315845525314a766c68e67a276399a395c72b00f94a6e1ea91c0a53315c41ff472ba52e01643958286a52f0f841b75041a0824052816c63b09ca40b294ac4eb20594a3e04f83b486df4a3c1b75293829e0c2c869529199ae234a403c7a30546201a947d1bd251b01349404ccb8556332a945ca5f067a2a1a6d0c2a912a92cce6d08978945b28fc4f38cd7148928765168a1d06822cca516c33b145948ce47082a31419368615488cc999722e41578978995b15b41ff44b3995a332c6d084b31b3d254e91982ab0552254a6b4cd6915ad250e4a182a914dd3bde6a8840b1ded4a2614f82a912354a1e155829f0552248a2b7c56f05a94a1629d82d8a5070c1c4754b75850e025413f426586362dd4132528181be0a72866c47d0e661bf4866527f83ee11ea93ec6411f8147c6026855a9d8f47c4035806912d91afe2db8ec68d63190c24242b18d621afc158522d893e417e24b84f2a0a30f2c1c54fb582f60cfc0d24ac5860a417a4efc2ab055e23f24edc28b22f906ee0dd89e1055e26f64678941131d11ce23990508377263c0dd897b1f6a0aa446742ad893e125c27c41bb83761f943f189bd0c823f04277827f04d62b1415641bb93ca276c4ef898f245a25a41a0927d1e521cc434191ed037548b64c7918b81960a1a50fc3f121e1276e1ef88cf055e0f744f042ad855a12ba4dec53b13c2276c4ef83df119e0abc05e89e5137a25a4821853b13c2287c31e8545201e272a4dec545139614ec4f089db13be02f44f2898f0c7a187c55689bd067a0f7c46782af24590b0e8c582c293b714ec4f0863b03f211fc39d898f0dd602f44f289db0a76278430f8fed20860cf44b48aad137944b6052828693b7276c05e89e493b714ec4f089db009a44b44b491b324fb097413386db137944b6026853b13c20abc4679045817e0a1a4edc2af119d06ee822912d137a45dc4ed40fd9a12278207bc0f7037603f291dc6350dca1b9c3b587570b8f48ec2e3527b829e1a2a5b8cbc116e208cc5d8471d83aa0cd2206c47f081a1c7439842098c6605f4104527981a6403215fc5b1057e0bfa6e7c22b045a3202635cc6b1b9d49de153852d0cb318ec32c8fcaa0ef05bc0f89076a4eb12e4108523f83e248fa32dc29f0cb549ce2958d10a48b187419a421f843e078a8dbc4a3093613ca6e2c4b71b89456e18689e09d873b0c74e5121893a12542794fbf84160a6a78bc2bd05ed16ae31c81510b564912772d061035930be25f9145214d30966b5869e982f44841a28c079f160efa5edc3cb23812f166a88eb1080e3b925dec1f103ea232a5cac533236d196e18182191b9d11be2378bbc88eb196c09a446f88de11d41de8c0688eb309489d446f88de2f6c1148bc488df3c5c603846f076e305a237c46f097e30ba237cb95006a084c34f869b0cba1d24043846f08ea02a407783e322b630ba78bcb95006a1314109869f0de60db4612c46f080611346124c6f89863efc6374ec39d9a101476142639e2e098a938c1ed1edd49be7e58f6b248149b60c5926b83fa06c2934c06902d5499e0f68fe2882b136c1c341938ada10542cd418f8326063a846d08d0bed26be1888307135d40c62fb903120654996818835281030c1c0405263832a179c19a508b8682422a930c49b095a166a845d08b1fe5486e263859a831f063c01443f7a4ba0fdc92f84ae87ef0fdc2d7921aa4bf0ec422e4f2186163c82809c1952025148607085210e2949762ef85e3095d207e007881ea4b713642d784aea4b3010482451bf808e3c4a1d3c019028d05fe236846902fd0e9623684690a0a) (ReplayFast.packedGroup 6 0x184c06984e50e221d5c767873d1ffe15441bb85830afa0e8c7a647d78f720f7c3dc87b3004600741b083630fae21f41ee888722e213944228eb5215635023ebc3d30f711f4e18881f124811f4631c8311224d1f063d9802306c60d9c3e047b58f661f4445186350f720d8c1b383df07a61ed48b8888109ca3b3c1ba889716ca218479087da8fa30f743dc47cf8c4611123e2c3e71d5d1f062d185a511191ef615283071ed11ee6011844d01511ece05487b30f6f008c22647b387ba45c43f2801d06c200541b183df0f8201dc0348cb119760e3c66a4023a412008a3d6c0bd25010c26275830912611e460fd80bf194d1aa631a91b48cd70d8c1b385a31be1129e1b283670d2a441c2e88cb8894312ac24c84a709420d8c1b385a30b4a1f5c5b287ce8bf307dc7b0421585760b52078c5330d5103561878cd6810704d463e84e50e79008e04180d51156008c3fd80f11152050c456862d06c20d9c95a84290af2070645581350fba4af41b1836707c21ee422581ef00d22d9427e830b10c503c62a480f0826b0d8c1b385a30b4a4aea078c08301aa008c3fd8143115231f445688ab0c5a0d841b1836709ca4ad49528429089622842bc8b6508d2174439e85a510c503561ef8023003a005403b8215088e19ac06a87c50f3e1fe409a83d30fe9035600e801500ee085422380d507ba07041b08367028617e421480f10f2207bc1e987ac8f230f4c3e9466b803a005403b8215088e035401183dd03820d841b387e50ffa1f040a181ef01e210a20e0c62f0c5a22c2078c5f906c60d9493581d701e2149c1e888870fa61eb443f888909ca01a41888f2481e34a9407887910bf215e433587b303821cf43db84e50f791ede06887b72556221c3e9887f055e2eaa3dbc4e510a51ece3e0888901a2215a335d2a501e249ac0ba87910cd606d405281c10fca22743e0815100d219443c9c66101e9070600e801500ee45c42d181c08f2311ac234889681e3172c2e985d110e2353c07887b511462294430866d89ca3c82335c5f903fa06c40ba8f2b07a61f4c0a8887e8bf3007400a807722e20d841b181c106ea17e433580690f7a21143e0466b86c20d8c3f288450fc117e61b18cba83830d841b1889d108a226a09ac06903de0c44677412d87ba22ca011c083004622b406ac3df0f860f741e980a9088e209a011c08300461f7445585f90f72035442883d7110a0364299813481ab17e43dc862d03ce4af43c8835706c60d941b392ab110a0d04188837d08da1b9437486e10cee1a1c38090d7025a04bc1f088a918fa04d40e080d50cae19ac450901308ba21cc84a861d220e075422285a3113119ae6b08b8f034917e695e8341062201a4681437d862221e209ac62d03ce4af41b1836506ce04d4450909508ba05d40ea861d0b9611143db8898826b18b40f392bd06c60d9c23485d102fa072c8ff874110c6168c95c402381520d841b28023077e029422380c307ba0f4c1a0813506fa17e43f687e124f21e722fcc7c124f222c21bec7b324f2226a09ac7d310fe1fb444440238332008c00a923107be0332078c36506ce4afa041c135116a1fc4424808301e1055619f8fb081e318c40f6847f0e621a0c1b0836506ce335c18888a5202621dc8ea8428810718c40f6847f0e761bac39887510e5e1c9c1ab85d102fa35840aa812d025e0d0466b90431fc617e4188879306fa020c07892428b430d8c1b3885b16ca21fa1bec1ed08fe1cec233836306ce1e0c93d8151258a21a20aac63103da11fc39886831f8504d645a87f10c6207b423f87310d061cbc3938849080605543ed85d102fa35842288fc30fca0d0431881ed1fc600cc043813482ab0d841b2836720261f44214833f02f604ac0d141358f1a18c40f6847f0e621d440cc8357021e067c09a8ec10bf21e24335866d0af6141438b84910c921d241f685a102aa0df48378f4a8fe321241b083670fe24abc3e247f190920d841b387f1255e1ff23f8c7f10cee1ccc8fd47f190920d841b183670fe22d9418892af08ee1fe40a890d300c2112c10a47f1927e07cc1b08367085204ac0a1816d029e1fc245ac7e71dc622d40f9884908ee0d841b18367084610a409591fb0e6619dc0b6830b20ca21aa771c36306ce05440a792c2909315e442487e7116a47ec399876b06223b2e31b836306ce170c8268df18b4a4b0a424c5790c6221247658ee30f8a37c418885c30ede1cdc23c4ee386ca0d9c1a08cd71d820c442e585d108ba1f6a765c36506ce1ff41a08ec10b96174422e88a49be30d8c1b385a30b4a4aca0c1c533030521266f88849025647f2424c12b0956126425384a10f9221240da80a501821e9c18891a69427284c3984df1880602a420f8df09d8349c47b781f30f8937c61b08d3b227634a2662c2ab1e7121c62e985d110e133061ba9014997322848098872992718f4152855498fb14ac296888525562142639c0d30f5d313689c922e989707ac0be81a2987f174431985f683b7076c3154379898a0de2595c36106c60d9c761838f1dc6101477a477580ee0852150c4c50ee902a610a836106ca36d47568edb007a0a8407781051a2e021c054865d0d3e0672150cee90429054e1508152879b00bc61f4215879a089c1b08215195e0d94752849909422cac27985491b3600bc7588505187f12fc8a282129657))) (q (q (ReplayFast.packedGroup 6 0x40040ee80cf0c32149c25680251f8e19ac1ff821b0cfe032c782467984160a5c1dc8f04804f18448818623085e082c14b81d103ae033c30f86190f16424c8f784ad004a006c24d80210952004c33c86d9076a11842428f95086a0ee41db8a93078e013401346d98c2247bc881909304161e2c14b80cf03a2188c21786790936004c78983bf0c22082c8f78021002609fc066421b8c46086a33fc8211052344441846798c321214335c5270036126c0098447078e01dc63b8257101e203468888088c23359c40e45f78196417205fc0bf152517d6105904a8b87082c9604339832a0ce22d0c20d041611c22c1c53f053515fe31c8fea835f07f40d7457d83ce43bc36c873712e10b0e00a82c287930dd4386871f079218448e9401d803a43aa255c637015d129e2d2814f0cee1b3c3b5816d0e2a170c09590e289330cd419885131f3509162958356847308e41228d6287d3454c0828f3500ae01543c243c3808601e21b3c63317ca0d3a19cc20d0416179c19c4365a50e19e21b1ca6d13de335c539436192860abc15588f086af18f45f541c199962cca09ad00f2481044e0f88fd721ad02a603b8258810716b43e2402780ee321a011cdcf18d5007678886ec802b1ee401180270f66007400a83df07ba45c403b90530afa21d2011c5a1004622b43d9836306ce0fa41ee8b650fce0f7c459886b0cda1f0a011c66b01060d5c3d985810c5a16842bf846d09561264011859b004e0d8c1b2836710e604d480988a10bea3b4c3bb84a70786160a041c3570f661604041836106ae1ecc2c0862d0b42009c1b2836710e604d480988a10ba217dc3be876b02260c443ee408386ae1ecc2c0862d0b4215fc23685ef015219ac04181c1115119ae1ab87b30b020d8625584990046166c1b0836307ba45c448245a188ee1ee22bfc3570f6615fc2d08581111619ac45645a18b4215fc1ab84ab0932008c2cd836107aa1edc8b88b2b1d6519ae95587b310b20f5c1ea87c31166139493b45a18afe0d5c01387b306ca0d9c445886d110a404c95b88810e661cbc391876b0e4e19ac2d085a307ce10c621881bf1efd19ae2d28307022515fe1ab84ab0932008c2cd87b307ba0f4c4439171111613942c08efa86af009c3d9802306ca0d9c3e0886f112a404c316888f08d217441ab887d25560f5c1ea884d0f5e224c153852d09ca1d121abc7b300462254316836706ca009c4379013111e17441ab802306ce0d94013886f2026223c23487c10f660f741ef88930f5e14ac27282af0e890d5e0118357105d12462bf857b1e890d5e011836706ca009c4379013111e11a43d988950c5a224495b872f0ba21f0434a87310d061c9c25584990b363584011836706ca009c4379013111e0e8c3c787b306ae0d841b1852f07863a7c769857f0af612447e186ef1e610c762d2831c8b070d841b283671d4e3b642028ede8aa317747ae412d8b4a0c1c2e14027804e008c1b1836707d20f745b283df025a1e343ea412d804e0f7c1b1836707d22d943d9812d0ba60cf4690855103ea07c43ce45518b0212863169030804f128401387b3025a1fec01185090fed128601192a50aa212844484551804e008c41787b30a1204b218ec30b063914262e981f911bd128609687b30b0218b42e984ab0932008c250859b06c20d8c1b38135114211a40c085511ffa020c45483d5110a14241e181c11d85142631685d30d2a1422041c5810c5a020a2a8c62d0e4e14263bb91da825b009c25087b300460d8c1b38895100204b45b2889f07d222b439092a5114d0fa61ef867e830707e431b8832825b1ecc2508027100204b44358183115a4a9445383e906320f741ef887b0f850fa6234866b25560f6442c88b30aa218d43a1867d0fce0f6c771830b21621f0a0c1c4a110d6009c400812d0f6619ac011889508ce18dc39e88a703024adc39787270d2a401c22883e911164aac0c143e987d2142495b87330ed61e541ab836106c614bc1e183071d96160c2028f4d1d411cf62508027254a20022a8c5330a5a222c1ec88b28307060c42c412d86ca0d9c2e585d5170e229a013c4a1004e04b44568023112a3aa43f341838a6614b444583d5116504b63d984a1004e15440c18635025915461b283670b9617546a941838942009c0c183d31115060e2508027025a1284013818307be1f0a0c1c46d0f661284013866b0a5605ec0f480d31e563b8c3f34027804e008c3ea80270f820cfc3d9862d0ba605ec01181e71fa61544426818310fa1cf41eb80d10f5d1cf63c183d31121060e23681828aa3008c7e981e70f664aac43e831120760df423688910dd2072c1ef8c72804f0cfc3d981990956126401184a10b36009c1b0801506ce16040a38d3489434ab43d980230f721ed423485d503021f5c1ef855107ba12843e087af112607a406986350a56439479544a18f721ed43eb85d507be15441ee85eb22e20664011802706c2005425081470262350469d45518aa219fe011801d002a11243ba45518f721ed42ea87d707ba45c40c084690bd61ecc00e801506c60d9c5b2807709421cf433f85510f3d1e363d980230f5e224c42e866d8c6a19b239ec01d002a01dc3d3867f81a607bc2be8867029e0c2c33f90be8afb0d841b188448aa30d841b292a6894345c423487b300460d5c3ea87e109421e343ce86350a56) (ReplayFast.packedGroup 6 0x43820cac1950bce210a3ccc0a10a2a09da3cac41f08911e4e07480288f1f02ec8cf478d860e40ca3c1c26f16d612ba349c6931f2d0f0e02c83c28f0303cc0178c2523950ac6158917c8efb128c26d805f00511dde6cd8c63006236e45d08dac8eeb174434a872f12e11d0e069815100d20f243c94649888e12140e790b887ef07bc0348fad1361059e35191570c920a240b34015802a0fda39ec01524b91cb600a925a831f00540c74721802a3b9238cc015212d1c0e00a8f7a8de3005483046ef802a42da376c015239d1b7600a924a8d6b005481b467f802a409a335c0152105196e00a90628c9f005480b408d802a0232134c01504d1036e00a80da8c2300548c445f5802a437a2eac0151ecd170e00a907a8a8b00547d44533802a1e02285c0151ee513de00a8f0c82b700540ad44e7802a3c22014c015005112be00a84ae8953139487e41db83b2076a11bc1ed046d04d6157813489370abc913421b8c66086a1ccc341187d0d9e2968c92861316941844209868208221a7c2291b9d0ce60fc926e864700f437841cb895a072a190cb7316e10b9e2628dc485cb07e45de42c983ea4902147c1591e2d0a3600a8289004a3ef2130c533073108de3189078845700d47f7421983ce3fca0e5c5b10591060631c8de6821b18cc8ed40bf8622340a054c56d0e3101d618590be804f18e465940218046356c6b9823718b10016013821900ea09840028025041a17d419c828f20ae11a40c080bf0f4a03440fb822b0042029405488290a66419c347866102923de436a82ff1f223d94172882081530f540134021800a009c3208f71004212a405483d5076902fe1f08027843201d41308025095a126c25484a3004e02fc0e58841104214b4086863d051a20e42338fe90dc243d40c588350baa1a542d291dc851b0f7c01341cb804e098406081cb041a098478386ec8397009c13080bf00ea009424d84a322fe0a344014027841609fc03a802704320094106820b0f4a2104068852d054e07d431e8fed1bfa37445e786e106420c8c32882e70d2a052433f882080eb098403a90f50316030401084a907ae0ed4054410d854a0092054c261000a06d424d80130c0641cc1df40758432043403a84690302359c0fa802501a208343e388470c720c4405486e90396053c0a888210d7e20c203ac0750673001432082610bea3dc441a428f84c217d41ee8838821b082c13f87a481530a8c1aa4075a36e0094144801b00260a3c03a87e310aa1efc45781ef108e04340548d9080eb0a3c8db8075102d0a3e8db820d04160014238802505120ce41b2807510260a3c40540758036004c03a428f84c20a3c27385f510050ce631c8025041a0ce4152834f0f3207c41888d910dca1dac25387ab0d7e0c543d8870305ad0d3e19c8a3d069d02a618080a8869f009406882a5204a15fa19cc639004a1eec3ef80d1054607d418883550dca129c2bf886500c24892199d1fb0616129c399407580ea31da147c20d0416384c18d8e0284c309846b387ea84c3359c14787a507be0982147cd6706720a3c0be846903d20ccc106834f10421afc41881510f8d0d3e0a787c6867309846b3800505d220d2199c0250546034432886e1245e18e442342e98c863dc2147c20d041600142388d670a8909866b3820d0416001423888390a8a12b424d84a909461f1c8d791dc84570a8c0124219841a082c00284711ace2092086c6e90cce009410591ed20790016106820b1ace212c002866b06820cc40c487ea800b08646b3884b000a12b424d84a909461f2418a8821108e0c0431981f1021a3e1210ccd670f8e212c10688470622086416a82d7068249840a187ea843300941058a8f1c29043625386e4804f0094106820b1c0a38341458ddc800b009c2e18025021a0a7c00284ad093612a4251884b104a19ac3198dd1179e35d4115834f0dd21b8410c81f10f91009e012810d053e0014013884b104a1e94335863303ea48bc5e78260804f009414f8a93004e032c3f9410d800a0094144820d0416206c401880b021a18cc2e188070f4637445e78dfd1c1a03440fa821b051e0c8437486e10396441c0a482e90b3a0bfc404428d89ee38a2130c6e90dc20866012820d041637446fe8e0d04320a3c14683211042441c0e5859d0db9043640d833d10150016105800504fe212a002c20d04160cc40c4861106320094199833906ce086414f82610dde196c6ad8dc91b9a331c285808f021a1ad43578d2b0c9e1a5c16980051bb51bbe0128219077237d2130c20d04160cc40c4826104fa1faa002c0050e591b6601b912484c30d0419940038ace000c130436786821fba19cc3410fd10cce0128339066608646b388028673083410583310312184419c80251042217c40487ef053e47b4104433386320ce4106820b0666172c19881891b96357c13f802522fe200c41a87eb060607ac1048367174600d42618f811d911846106820b06660cc430e8804804f006c0098d751ba201d41168c82804b184410591b30c22009c01286d907c51bb618a82f685cf0c8c17282e71e551b66105878a8cff167417f467981a63faa335c33d104918660f8830d06ad04d60fa863d026915163f5833b104910be35f844884370cf4917402781d615147df40258c22082c8f7910321261e2c14b8623085e009c33c801b0c3e)) (q (ReplayFast.packedGroup 6 0x27de5c790551e951bbe3778ba693d727ac1a0833b14c127ae4f589f685630a2c1584881969a0cf4594487790ee0b6a434c32d05b508b64408c8b1bae08b46bd47e79d2221a475587e696ab056c21a805e966704843ee4a138c62284c23f4b2b8dda0922588c98b06222b4a566c1090202078a239c473049126b600284e30dda26b42e2434f869e262a11bc33f046d0d3e4c88cd712b508ce0118d7318b608cc6ae423d8c821802011c023069e08f411d8c6c94ef29dc70d40bb816202ec0144881910231d41148c64955f05c48524a939b2644ec7424a8f9aea44ec7114a8d9c5a44ec6bc470382be1c0a53bcc9b047a3622539c1eb06a9293e503834115b527be19d8aae935b15e47ae49839e722b4a4b5cf39131525860f390109287264419e8982927f2a3456a493194020d04565413f827204fc01449058c7218cc56d4239999e08e46fb822d1b6d237e4c8834112b522d61878303154522ce734913b1b1d22c622585b71429164e01a86c48a8b0c3c186898e8a7b164c29e8544915f280c1048acc831f063c22f48ad83f23d4a455c24d028d090e1218c9e91532a1c4be8a7314ee0c4491f45b38b6613823fcc77919090af615e87f8914f13dc18b459b8926127c2cd48a599be101466448a3865e0922450c161113f16dc1bd45b989b216e244ec0171f25226e3d5896a9133042408280050cb6432244bc7d92261036e06d9190912b12fc6f246c99c2239443648e429127100c150489186260c2c475488f83ba0a72446c06911f5222e8598f1c91130f742254887a1260f8a442c09d04f1220611e82331ac9130626084c51d12371a059c60d016521fe04b83d0884f1f242b884268c0b35141c88c528ad716dc2b545e1868a092430285e090fb04f401446c99efa1b2488c45178c3a145a43dce6919420e44737470381621c0a28bc51710c121de895842890eb02ac22448738c82156a438c5711f2921be0e981e1021502062d2808090db2184124486b80d223e2434c7e708163a422f0c5e1095d11ce23985b3095d219e21b842882c7120c22381628aef1cf42bb486588163ab2431c8631a7a31441c88d4290c7218c1ca838f1891218e62383931a6d21862da85b1095d217e2d289ac90bb09e425282ca8a231444124485b9b0247e242ccef71d61087e6c18d8d071e36120b1c1e30892087c0b181210851215e376860090ab325472b83911cb1214e57183051345214604980cc909b00140eb81d10dba06b2425c0050c8219fc2ad48498ae609e2423c1d703a206c2422c0432091210e02c8fe68237046c014481b82fa174484648078e7a1162251c34505821f540144273930225fc4c28b951311028e05183e10086201c40d88350ffa028c1f0800509de0c042648043076e155c79b80772056015c88f82f7039618742578517057609ca051c4c909e6128c021884319ba4a041de84d9093a20d440d8301076e040481582f905fa193c0ea80a3057609d2421c3bd0992206c1808043105e2022420c18f08c120f6137851690731cf422e447588ea44aa41ac3bd050d20ce835844a905f20bc02b807681fb34247a180fc90630c14588482f85fa1364279481b903620a612887fc904f0a7c490482589f20c5c26c91289037206c11387fc90370edc8e08d8b1ce6387473e881b077a3402410c4c3230920765f98fa521e23db48a184f303ae3c7240dc505006a429c61786970d3e1a8c32e8b8f054e39b43378de0902743c48a142c5806a0b14407c035171d20362828c2e90172bfc7858b5490130a1c81548079e3a015403b48058546293a22dc45b08b314441da41db88b2076a3fec7fd00f9200e39e8462900314141ae84bb0abe3d3c7a547fd87c213ea3dbccf709eb021c3db44759fea2f821d9c03308ea2e3a0c8c18f0766028a0c6c191031a00a203cc4c909ea010c1db83d707a203a403c44f58a7213d23fdcca307223a323fcc15902511fde2ce8617205e482a3fad1fb1ed648d2070d293072603823f9c63703ee01ac94a472d8e5a17223f8c3f124bd1fbe138819120720a6a3f5c28d05351fa60d481e28fcf352c6ac47e5813a078a3f1c5d3067e49c22b5c3150c9d15a62cd87e10ad215ac2ab855904911f86910859a88df12fc108405d88de01721f4c46f07d11f7e237929e8fbb11bc94c421f88de087a3edc46f24a91f5e23792388fab11bc41e457188de15c23e4c46f2499037623780dc8f8f11bc8bd47c588de2e6a3e1c46f2185175623785d4824311bc09045c388de170a3c2c46f1e7918ae23787848c0b11bc7b1424d88de1812124c46f0c55078e23781e284870c04126824904851f0631691d68f7f04c40cd47bb88de01741c5465f8cbe3cc23dccf591e951b163628c0c8f6f3f2401a86c48d6f0214103804f0d6e276a3dac3e100f91ece1de810a8f63030406583f88e8708f41e640038636000a2c4cbf50769123e108869d0d361d843a48589091e1b1a352c6a106f1175e27284e913e90e9e00683a687ff0ffc2b685d70bfd159e0f78742886716b484787a70866159c352866e8a6b07c429a47af8c6240a23d5c341067a25823d3c5ad1d5d1e9619e903a8ebf07c431c839a8d830a8c1548a508ac3095403e42658ac212ec2f985070b121d7c35786c104c9195e32b91248f4707dc07c479f8dd21cdc7e5479d8dd21c4c660405d80ba) (ReplayFast.packedGroup 6 0x251e4a3842a8c1b075c1e845538c1a154a540cb61055e255a161c1fd214505061618f8e807700c401d8c4481b7468406d919e818b2a0454387f512f902d605a80c5005104ee7cc8533243a0a5a06dc13b0282036a3c9d01f23050396072879287030e042d94c879b6210146dd496993ca0d044b4442f859a10bc18b4c85833e347a640d23b10f912e617384c309723af263ecdc124a63672239c61708e531d60c5845e88e71874311847298db04948bc4c5b8c3a188c312847295770c3c4b44aa795760cf45534c51997e3b5c75183931d7930ee1a08fae97ff18dc8dd86370b81179e89585e70ae91f963208bfe813302643f248cf890e3d64237478780221e1a033c3dd00cd162e467858a8f5307d43d44bff800a215a58ac30516291bb63768f5c8fbf10dc3ef4a35946a26425b7cf3915012aa679c8ad483cb079473e4a1f9bf2262a451c8fd067a23b243fcf39147d0bf6282874280cf094c033875920d6112c17e487b991638dc1c88e2e8f7733e41ca8c388a23024443f433383e60cca119c8f711fa1e944764231a07623da033c0670462096464f82fd089641ac1f08e1f18a2113420183d5241e152411e82830a2233f411980f317e6325450f917313d5144642786a480cf08c412c8c9f05fa112c83582fd241e08f41dc844d08060f842a48c5118ea032c13f86a50f7627ac74082670a222dbc64b8c9900ce2e823ddce5f0a223252352c8f7252223f2118cc6d04620a1a119cd0501e630ea118c2530ae631b4118844d0806112c2ab855907c2152406583d5077202e410082330d4a325c6508c991552316a352c54904fe2ffc288887b09b6493c21d87bb114609ea288c6a51b06144473046a5897a00c41b68ba10dea1a946c34c759c2e32047108e4b1c3131ce469834111f930ee64b8c3b1ea23262636c25307c20bf4225823320d63142033c03d00ce316a158c0f3056108c6129823098d73ce44864c6380d219e2628cec7218131364888311117530368f589868a2b07a446544658a2a0284403847285fb08c487c8c0d0eb241ac17e846507aa45ba606c2311ea92fd606280b50c9d2fae5b788b896d71f2490d48cf861a0c3c46742698a7609a25aec2d722aa0b72593c3bd050108c611d883504611fee3fd8e84846308ec73b8573164e12c414382310eb215245ae910502f2084434d874916d52dbe151896e96d70ee47a58eda96bb0f545964b278eb2001443082fd05f2077415d8f1d23ee0a1a53bc2a314a9012e064804a937f14ec38c489b89924442288c50507990936076824c84831eac44d833b137d08ee11d8240894b13a456b423b847613ea125c4db07a1091e94188fa8483151464d824b164d08ee1f085451d8e326a118ca77047629dc1238240804714440f14021804208cc0118230880312941d884009667218417e4b2da0d60e1c8b784df05f9162e45c831111f5161643082f88913162c244858490fb07c46c84145828a21f2120cc89048235e211dc23b18c52c9e7638a4307c246ac27d8e78958714b42a948b581be4722459cd9106aa18e45ae422f845e0d0419d8b2c90db0d04593471d95860d044ff437b85761c741bd407b96de01ea28bc347023e42a2091c6230a2d047e08f81228a6f14dc2704869a37a3c7478047b58bb611641df451183b62cca286c50d0a211cae1a3886c8d7f345c0cf8d4c8cbf0cac8af82ca844b014c26a86a304490dbe45a91cc843f00f4606407b8cbe087c03d836f222e01f41ef844d083a0b7210fc07d00f60dbc35f87b5043e13ec1ef844d080622cc2a6929c843f1ed403d86bf0e560dbc03e83df089a100c14384fb15ae290410f84eb1ccd1afe1b7807b00fa38743ac83df10650dbe35f87b5050e0dba362d1ad061e456a35fc6bf00fa03bc67a8e491af213d41db8e3c8d7f1ed403d84fb17d6197e1438544847f144c43482788457463472a407b850e2fd4143807d0f6a08ac865804300f6015c1ef831709f622c484e8e35047e0f5c8f1422b80fa1ed427d831707be31341158799077d08ae3da807d07be0c5c07784fb045637cc225844d16ca100c3ec84130d8908ae03e87b507be0f5c27d831701de01641c4807b0d7e08ac02082cf0cbe2fc45b54c4d82020f5c95082971be63c8c5f983be989317cc7ad4c259c4a33d40cf8d2e87eb0fd441c4a2792e60cf44be46c59c72197c6798dff010a1b1232fd13b19ce35fc6b68d25006e197c8a34a19810e164a117ca19067a289a115ccf31aee37fc115822f1c61175e2eb8a2b09d627ca211c9f3150a29f411b8a5c880310042114c0d806e339a134d0bd04d12fd63da836e8d8b33cc6968d7700661b12117cdd3045e35da5f0c63917c12fae70d872b1cd52f96430864e96d70dbc5b543ef805e0fba3dfc1e70f7d2f8618891008ebf0c443af4bcf800a1c82096c63902590b0e2d082c2895318d42544bbd8c723f7a2d5c3110b55181e31e8606975716dc57d4611800a1842299c0050a651fc62f187f080f301e405147ef81c61fba5d1c6371dd92e6e0f48c4c840f18cc845408b840e022a303c4e91f9d17d630385f4970f10448974b7385523ce25b8ca390552241a2a2c54522252ca69448b2896d7365c5464b2991e20a8c5264a61965229825a6d0ed09f108ee11d8c8896530c348ae4a6194fe0c444bb464f8c0e193a091c12303c5))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6a23cc06106020c5451483e1009a0d3c940859f0c7e11fc399867721a6053c54482a515410e8e1d1863b1bd50e8e53e863514fd0d9e1a3875885eb0a94597836680a70214029426197220c940988c708467300c1508bb8832325041eb80a307be01ec1288191089641ac226840300f6018411383e1205631a410f804d2502167c192863b23ea0bb210fce17054235ca0c8c3d723820f7c61080a30212040408283e1236e48b4890807b00e201cc128822700c203bc1308647043e0bd43eb81911cf636241188e631cb6386c67f82330b3e0c942f884bd20b200020c8d02b17ca4b1c13a81910bd10bd61f083d700f648b40828101014647041ef821f0a8e0944030807300e204241308647184246dc89084e3098e39dc8158b1120d6145c96382d709ce09d40c885a704920bd456686f114522d7c7dd84030e662a4c37e89311faa2a9a10fc22705124a04308804d096238b46ea8d791c6a087c2924261844e0f84130928106ef377c89842618bd60f5c1f091b701de08cc815906b0a2e32849048a29028e1afc4fe89ff12b627e41308a00846739ec6c48e6319fe12f463f82eb0a0a38243cc8e708463398c1508d8880a713540294157898e1f82078c07d047503861f088fb07ba0f8445c80e10ab619042c588f723f61ccc36782310d4a228c67082b305761c5447540e187c20f7447b88b923f61cbc38687330ed619dc6f6807b046623c431b80f111e61e8429385390a7623bc4749015209e0dcc0ab80e106ee23ac0b087d9112e325479188b111fa218c47a8c510d6e0e8c2dd84911d69055e1b988f3213a055a119c47907c20f74201920f109620741198d4f0d4911e61f0858a85f3100c123c3dd0899055e31b84790e661dac475889121b20e4c25540f187ba0f8447d88f70c6e055c47e86410ab63f0429c88e903f203c4477415787c217ac0ab855b0df622e20abc3e10a4e23f4907824702ae0be4469424787c2339c47d415791f6168c316846b0da21d042e988ed031223ec6a788eb048e0cd40ab870885f30f8447d85a30c6614ec474853911de149c23590f919de1e743a08301048e174c76a82f899df0f84673c53911de149c914479d8f3a21e237dc3e103e2191447b88fb0b163eac7ba8cf10e661c8c1c986fa99bf136c828464987e21924242861d1a25336603b91c50892308266ad19522a2335486c83f299ab2a2400e8900999f01d485687149997256c50189fb140e01a486c4cc9a546279a199c6370665115e76384571919331e3368aa48f6f35ec72787b71c7d129e12b83df09c60c0418a8941198e33248d090f3094d33264a0831507be0c0406084a78c06129c6644cc792820f7c940804d1991327e20e83be84ef144c13b44a787c2167c81d893f0c7e129c64f46bf8d7e3a4a253c3e10b3e0c940f9847f0e661cd43ab8cc71996129c1b38a8899970d9c54b459f8b3e2b42664c301062a327e1f08c9f12d607c44c186390666129c37288b2998f2a8456b833315a1330654c82a515b113d67788db51a2e13d476d42ef87c20bba65fce4f0be6394265ccbf306610c961f0832484c70a944fc833b1515014e145805304c532ce269822285df013455f928105dd321e6438d9a98ff12fc7fb90a698f70efc8a182828757021c1d54c71a34628125c8c2ef157d21765c881968983130475f409d813a047c195885c98db316c2224c5f98f6323a529c61b20f922be4578ad48b1326a488d8a52894b31b42144457a32646ac252409f824a027c22b85888007141c00145e3a1e23e2c13c85e308b9217e272923a8a83078c08f85408a2b079c28a42659c4e39447278e1104ca380227bc26f04fd06de0db82f324c50bfe00284f705fd1fe630584a08ef3168c42f42298ff21de462f822918e131ee63d8c831922099463f4c6995a22b5c4c690cf15412e7e026829d07f12cee59d891096ab01341fc834904912cee6348ad68a13240c48689130a122442365c90711aa240448989110d9622ea494d03b157920c6233846b08da2cea39ec73d1c89207647588f111ee23f447d82470b4a07e45cf473d999a03cc68b44e18492138439e465f9c861014728456f8ade0b72126c81f049a051a2ffc3111061123e2f9848e8a83027432f450f8c8617fa1c0c54107010a56287829488b70c5403d420d813e116a08dc20d023510ce263881c840b055c2194167840a059a0a9c63b02a520963168928894f0c2c2534783801a2d523bac4c710491ade234877489230d6424840e18c6e0382251c20d094515a62638568805700ac35b448f8976123a2d0c5a10f05081e0f88206869b0d3456c4ca78196488a650c6f10365327e79c8a9e9937013414c83f88c9f24341578ad0852b0a548e44623a17a188c3274c5b8c2e316a64cc96f06222952430c861163d24d630b86bc91cb173c49a833b11c9325e157906c93bf277c6d08a84992b104c83244b98902191a25ace8f1d2e0e3c743443980223362173c4b905ce368c25a8d9e804710e421b802297bb339c1508cf2972b3a1c1508d9496d33a743378de889fb16940a784fc929735ec1508e2e8f771eec679493d924a24bc49e8b951295238e4718dfa82773e6409d40eb96d2039c075838889272f74726413b8276124c90946b18c861ac42ed81d30f8d324e223909895cb0cec5724c4583a2121215cc2b91c49) (q (ReplayFast.packedGroup 6 0xd141a4828b13b62a2c357833b0d2e0c8c5d942eb898a00dc109869f0d361d2432e86970d5e0bac1af86d893ff10e40a3468580be04ca1afc1e91e9245f476486d906be18bc0aa868521f527f621a916493f718f453949f9832201da4f3c3e112f126b66428e96929b2534683474b9946334c2f98cd0891317cc243874b0911058e0b184ae92b73ac42f98eb2929b34742f98d1a9263311430848f58552325a477c361137e2ca2432c8651de523ae0cf8bcc84c30f8413042938a5a0a4a001c4bf0005006e00b801a9133226403d48db897a3d2a2bfc1f10afd0fd624f83f482c712b40b14869a52e21a22eac05f0ba923563218fb68c93111c32448b388ee0b9228ac1ed0a2901e60c88078819b011406687e98356017c3f44205840a439a0a9c1f702a511961058464905f3da44594401876e10023efc191105d1e0e3ef88708037006c3c14497800a32821fac49707e9058e24f8162915f0c54596909c913b196c8d048939f6a3ca210ac3150429092e264841301460edc125489184ea09e444780988cab195438a45af90c6094a0c7c20b21e2450c0c744df81be1842220c441087e137c1c54577a2121e8a12cc56104b1114e113807a88270f5405143e983c218a41e8434f9532007448941e5836a1b420b1c5af0aed025644e88068127056c636409180be114c0498091002e0fa420f841d03ca0d3c2418163012a017c3ea82f108060c541ee91bd1d8e317a1a7c05f03ca0c042298045077200142098017031e107c052812b028628a410086030faa0d3c0a4816d0cee1ccc8ec8891092247e2448d151115d079602f83e9083e107444886030806019c16b889303ca2b6456d88b18592244a449c5452056313411382bb172a3a2c12085471439224605b84538286421a125c3c7049613ca1b7c81f210d0d9e65f8e2684cb057417b42339cfe39d42028e64812f0c444fa405f9772308419083bd1806017c449844880bf025c1a2834906de23541a3831708a6095c890914900be308411981df0c4a0114223844504fe051c1d384db16ee1e1a04bc34506920dbc46a8347062e114c12b91212292017c1de8c03014a02241b387b11162099202fc8d5068e0c5c2298257184200141b781df0c420784022811d18aa104c224922d086a3e7c02f9001012e00a2229cc2111aa0ef41b7804508a6224462a810524b2300c1a487b117a5224631280451122100c0828cd891ab02941de808906ce0b5a458cbdf080a2f52448c3bd06420a846014233877a0c841198403089a3082190c22700f60c821b7c89100f60c841b74891844e0dbe2a48367077a300c5dc84c106f21a6c3a483b918563d2c609436786ce224416988b106de18a430d83491796156c1b2436791220d9a1b7c891068e2354061836e91ab224416980c306921e745e548b1984222443fe8f15041a13ea448c89105a6225c4488c21083e0b4c2638625008a094c4428cd9089a008c89748978322094a448c2d304a92216022814710c610e20f2c1e51cb9218e0c88708907f10e47f3844d2446015c02a81fd0fd120de89a88850359098e1318b228fd70aac4a64765a0161d922c3c55f0b0d11ce239843c84e3007c00782710fd52076265841b237d203e26d87e1898e13ca3ebc06709f51ee6407865d0d3e43fa3d7c4db20be442a3d0c4bf0f720c8a1e1c04118a901e61e180788f3b4a5c78047958c8246f23becbf511b51bbe00286ee8de344c4439450b907e47ea1c2c2e506a908361698066830b075c0c2877c818f0f8403e806680472eb4301850b041a2eb424181b120ae02f40da8643018e0014378860103ae294c3018ec50372008c1c284448a17165c22443858b2e165422483850a1518ae1e98bf2841b18ac1dc862b175a120c32181b30c020f4c106465f8cbe38ba384c25500f518ae3158bad01961c22381c0050e063c1a315cbad238e1c241ef83d3016e294c30190570ffe1e54022800502b611143158837070a1b740764795975a1e543014035806a44cc8c34799806a00bc61c47098c062fec1df46fba24a41541af46d19f7212aa35fc2a11d591ade2018f952551191e0d991a10cb601ea2d3c1b50d7e12aa2a3c2af09cd13560be8fd085930abc42f82c88957256c2558a030b4e282431884d50a8e281a2f8c6310f5e071480d45e9829e1eba2a3c4ab07c2235450185a7141217a4500831103e718c40f9847f0a8e1cca2f4c3e111aa169c50484ab140617a42db89fb029e0c2c3d745e989560f8446a84e719962bec66445bb8af2180a2d3c4ab1406169c46a8fab0e761bac2f489e70b7628143e98a068bd30c345b945bb940e12ac5018fab0e761bac399876b062248d432089ad23e1169e2558a0307c2281431d84d5a3f21cec3758a070956280c26a92348aff0aac18683548a8f19dc29cc15121611496068852d054e0fda255c4ab140d135650284d50a4912ae25584d507ba2814292cc71055e4a0446a44b1862a4222255c4b10956139c46a44ab87c2281429584aa8a2f0c4464044b189ce23541f08a0509ca12c2273c1ef00d218e418892491fd513560268a0709aa28141f0853911aa27f4069895b00d207bc52d86630cee1c8c03a86ff13f6280483583010afd135650384e5009a149c4ad84b183e20c441ab44ab87b627f21e4c0d314b60f243304393872644da248c6370c62) (ReplayFast.packedGroup 6 0x4145bc40bb980a018401b8c3308d630b461186f5080a0f6c5c98c1d008a041c07f800518aa04845d380bb0c062fdc00d85f315951bd6018836d0c0f04741dc8c148a7f0ee4608436d806e2e4a08ec705074900de08e853f186630b401b84bb06da1bd42d7c6a11f922eea29fc5af0a7e30122d7cc2d177611b41d48b990e150dfe236846b06fd15fe2698076823b16bc2bf80a50c063014619846717b20a1c0268ad5023a0efa2d7cc33185a17cc5fb457f985a11b45dd8fc90d2e1b0c1d4853e80bb10d41e583891062027c241805c8a7f0edc60a411d880610141ed8c1d18460474240862887b7102c5d44361874a3c6446d416b80d20d14810816a862707d491543098c8a156a115c1e910350096115836105120092177caf9004a246c4cc82ef0a8e2bda177c3dd15f22664012891b00d207bc1778aeb15ea1134184863708fe4364526873315ba1c8c37f88af15e50bbe57c82ef15ea0f54012891b0c6e43a439d86eb0c4e48d44cc430995f22bd4012891b0fe60dcc1848add09d601ac0fb8637133211341898f25213a2bca177c2ef07b22bda177c02512362be42a38998804b250401240df861a3ce2012c02514720f8455f863d130e15fc37387570dd21cdc3038fab15620f6c55e40258df6250401282ef01be0f849408ddf04ad037e06f807122d2443c0c891e71be500964a086fb004a0f7c29f89290d322a7418289868a7f037c381871d0a7e1fbc38a85af00e2129a29fc71d03f6037c14b92810a7e3a6c8118943106e464404c812b00c205241ef88810c7e216a38ac13f0e2a0b7432d84a68e2b07ec09f878f05b6047c0144703a2624a0237dc6fb07be2bd237dc9990df60c4457c46fb87c22bdc31e899903e225045c88c308dbf0f840c884a709f51a6618a8897187903b630186990b2e46fc14380ec84bf12fc12f40ed87ba180c34c83df0c8603b424283bd03a2445430085d90bba1b7c37d40ed87be180c321841b222a20741a48449001a003c00883d305d2415c3008cad0bb2177413c86fb03ba03b409d84448df70a6c0f246df84f2003c2cb8f128db30f4c051429b809a0a6c1fc445780fa115a193c17b064d1abe0f584aa8d33132c3014685a17a01da003c0071121197600388aa8cab001c41f4099800e0262239c00708e5192e0038702813b001c04e4541800e1502126c0070499138600384e08c53001c3c14625800e2daa232c00708c918860038870823f001c08f450d800e143230dc0071599109e003842680bb001c02e45ff800e1f722fdc0070fb5170e00387d48ae3001c2b84593800e1f2206ec00701b915a600387c68243001c09044ed800e170a269c0070f090926003824883c7001c0f144b78822055a1f8c0070902176c46a87c70fc10fa685c83f1232d0f1600381a9027e06ac02e43b3800e15a211ac00704690dc690b894a86bf263c272898c8693106c81a4347a26a301a1a2c1ef1f990cc6928861086430aa4155891307c22b6218dc1f115890bae4f784aa856b079c36f428b8e2a438c09642838b1e16542574273a1f2001c3208b2b0ab502a60038435015108d619587850945088e18791e883c3034c0688ae51415077e113807b18ed07662a8884883a7129c12941b3855e410a0d6c5d102fa07ac37486870e02312c0d28ffd08a2043c1d9416784ce0cc40eb8764826704cc1888307135504ce58a89d081131a743b0858680bf17fc49689ca800f077c04481ad04a60c040038257077a138c099834917ae059c310861b03a607641a3862516aa017c8ca85a51842106c20e85fb0366453416d920b056645441ec844704e6241432a41df906a001a0d6c007077a001c099884506922f5c314861b035a0fa4051855b001106b61db8006826702245eb8167000e188430d81d9035a218c0828c21083610742fd919f07be0a1c23c408998420d245eb81df06ca02241ee813283bf01ec0d6c1df000d059e5eb8007069206b40b3836500f6077e1de886e82cf30848f3800702ce095c1b8849506922f5c0d6834507f23cdc13d8b26835b02240b3cc21048e001c88684c917ae07840e983490f6646fc0044133800e077c3128f891429001e5eb81ad000d017e1a383490789001e1a48133000e002614383f8800f0d241a282232286097402f8c03178203bc141854d000e2dfc3d08b8c800f017c2a68349068a450c5e08235180612dc1ac803713ee2edc191859317c61a5c003800909fe059a141cb97177e286460c422380be2f0411a84d3180612dc31083450c36074c0ec862506920a2c5c08baf056a04cc14186970d320a04351864b0f3a2d54077832505d6088c15284ed0a6a06cc13142eb80be001c2c9428b97820a2c141c05f069204cc1408a950692139454b413380be138c044c6290c36156a02fc08900be04ca0d6c0a50d0904ce60b8bc880bf04cc02f8286826744b409940898506022412e8bc1068a074c0ec8349026602940d6827d095619741458a8b06762fe2141c08904ba017c13e8bd700be2f041a281d303b20d241458a8b17f20cec0d984aa81130974357805f050604ac6018bc1068a0d2419086d905162a2c175808917120c6c5c242eb868a0d245e0828b151612f401b82eb06be2ecc19e86fa8db3300c5d882eb17051abe12e8c0303a6076413f8133014a06b4255835f0cbb23ac5ce435f9782))) (q (q (ReplayFast.packedGroup 6 0x31a1fdcbab08910fa6312864508990f6e1578948879f0aa453b43c3809a0792179c2f304a50e962418200871b3c447e5423984760c0411c887e8393072403d86032316008c1d281c900f6462c3018023071a3b1482b81c90c060b3c71540039af6390c7278e011c4e000c70843a585a60e3675d823a86ff485c0998e1c802b0054412436d802a1d121b0c01524f50d2600a91068647005434742fb802a1a32158c0150ca10a2e00a868a850b00543094277802a1d02103c0150d2907263018597017a07243f288728393001482b81c9040e0c5488f819b20ae3b1458f42078046180c8c581c902de40ac103827705a6211c74d83f91d76391213bd18b004640ac84042078c06008c8dc82cf2101072682b8603231605bc01181b51e0e3c1416982d123720bec8159115077e3e2c14d8ebb1c35071e3f286f08387015c85541bd921a0aa451f419b816e04fa0b7c0c103f60014323416b80461132092c8651a9903c622580f0815b0ccc45d406f82da04ac145402b86020134015806f015a24347a08151121216dc7548cd71206244c3e28315237902b60158315252d00ae18080ad0056049445d83e105562632092c301015a00ac092890d07c20aac56841259e82053c48083e105562a82056c06f015a0c047a0814f12020f84550863b03ce04c47dd87330cee05bc03084a70af2103455183950a1502b6026890d07c24a042cf406f917601760269281064900ae4b68a3f216a28ca00dc01b0a0a00ac6ce8e2f0a921d0c94d8cb08057136c2ab8559000a15242648f15077a104c7c4822707aa3e4c20a924f002e10ec12485e1208e10d4282835d00ba31946b88db31af635946948ceb021e00aa02ecc2f079a3102023c4c70b2612ba00dc01b008e0ef475340478aae15641ea8415087609247c98017249e136c00d8005077e13247c485e1044e011c8238280808f136c20a843b04923e4c00b924f233609dc2a480471985016e48980691321011e68a8e3f1bea0ac47054037954a2b544898adb13221244790401b89b60dcc2ab855909c60f8400283b719be2f6c1e5801700b61054927801b087609242868229100e116427890f1077209ec1408ec7146e41045184015806e011c26380ad09b6005402e806e802b049461380ad008e049426d8037098e0054279854906c214fa092c047015a00dc26384db00bb13cc02e8047000a02b426d8037098e0054236846908ce0ee41ee83d510722d02056c0ad181d011e0b5806f008e301202ec0370ada104421a89fd00ba0fec00c81251fba166c1c64047808e00520b5cc29072a2de40568c0f16ce0052089c41916c501be0378c00815b30b40568bc306fe1bdc38383a5182902b61dc8014808f011c1a4803680df0ef400acbbb015a1314037801517261e4c056406f815a2f641918bc2802b02b400a8c23080e30740378c0f172630b408985af0df1044e1bf8bc2802b00545d4406f80ba01ba054c435178e0f3c0544015802a01be0568369077d005603783d300de005401b816b05d2417408983a70b360e2a089c01500de05ac82e83a7022505ae23684690c560a14559411380de00dc169801506da11b4174926302263cec0b589c1045e2c341828be682d70db4931806f05d204ac0b580370af2183c23681c3037a18244b189cd04821a220b5c36d006e0b4c00a806f05d2044c79d9263015a0da4236819b14462c4c1ef886d02d5066e1b6803705a6005403782e902263cec93180ad06d215e4307846d0386081c50b8a1107be0cf40b5c30521562152089c0370af2183c23681c308d62cdc51089c3040e2cfa037c06f08ce11b40898b0f08da119c4e3812b08ce11b45a480370af206f4304819a82270f0c1b6803705a63cea037c3c3006e11a423383cb00de0eb43ff8b65163101be01b806f075a1ffa037c3cb078604ac0378015089901be01b857908d206f43048467087a10fc30e81d508c2044a00ac12b006e15e423481bd0c12119c20c841f002a05ac79681c900de0f2c21e843f0c3a07542308b1902272d640cd89d880df00dc20c841f002a04ac0b581c908da11a42338b4111061fc4037811308e501be01b84c700dd044e01b8419083e0054095816b039211b42338b471e5a2c3c26e83e308da119c4e3830502260a949408aec8227071c08941c988da11a40e483cb02fe2d0c1ef8939138a151c5a2417f8c92185c0bf41c9887a24d421f416b878611b40de81c7039211ac1e983df167a24dc157816b13850f0e234846b08ce20c41d68b52802b00541e183dd075a20c200ac3dd000a00dc20f841908da11a423383d516821fc41ed84c7002a136c23943db88ce11b41ea803708d22d043f8841f000a01bc62d920f07d10f0e236846908d6119c5a983d916710db61688036815b30141db8c15006e301488a8b9317522fdc019819f0159062e20185eb076505fe30a83e8823b10ec1244107898e15642b484f881ff062c0d740ad82fe3c9c05640bb81da113201bc03717260ef401b8c33017603fc5c58c0b176a041c34b8f82820f1b0c1dc83a517f903fe07f80bb186610146118c2d183a2eec7c186970d860e441d28c0f00ba305207fcc05017600c41b683b9185a047460a40bb980a02ec619836d01fe10141ed8c2316f2307485583c300ae01543f440ff86da30b45dd803d0c0d02ee05d80371726) (ReplayFast.packedGroup 6 0x12ac18791bd009a0bf40de85090a16353c271920c85fb0f748de42fb80f60c5c0104231846212ac2a291bd04b2244c66b82f987ba06f212cd1bd05520f7451642318a8a2dc48de8ec70462239c521896d120a0be40de83d904b228dc18f8a3a85f3416c8d3812b014a06d2118cec70a8a2dc410f83210c5a13ac8de82a9117607c41cd8f25120224240a18259037a40ec28585790461096632281b884630cf416d82bb1205087e154891084272ae4188898483c30c444d341af83b628f400a807b060206bc03341dba31615120d7c01500f60c043ac81af047613240ed41af899200540028f150ae62ccc83581d508960ef40d741db86021d6427c84d90ef9072e0a88d0c838f264c429413782a207bc03483c8824741d417d411d8d82209c47b410f80f6323206dc01504ad02b606080da8073441401c8d3e812b00543fe405b8c720c4a024c6370aed00de8d28efe805b01541e8401b802a0f8412c40158092006c04a802d09c60f8400a82511c8a0c5416983dd038e00dc3a5894d01e600c2023c0ad1201005602480150036025401684f109de138c1f0800504a6018479b8439008226fc1ea83bf0ab2155c1ee880704920b94023859d232a454466a8bff20d61cac0e585790d6e10042c64049812a0a1a00ac095050e00b400d889b07ba011c94283e1000a108437684030092105c04a84e30a92089c09e81430e3212ac8ca915100b63ca47788d171b6a3bcc77087330e5e30bc85385ed0af61dac39385050a021a5c00a87390e2e168c1f54095808e1f941f083dd023a032c10080b9250a00b402280a5003604ac27880050a92089c04a80610872070c41490ab110a13b438c840302ea0ef4118813707aa0ee4087911f17ca0bdc09184ff05a20cac5f18a931b7623942448a1b03c2448a087c95f129e043c24386310ef5043e3a786a108de36d204ac11d0036089c087801b005a094c2a4822711360b4c04a802d008a032c5b1889b0036101c643411d805a0f8400d8549044e014c1dc8ef11b6a076c666405b80b60d3a087c54908060ef404ac3b9010d014e79b81c321560154066402d823a100c023928509e213bc00d80050a92089c2ac83d50426109c25784ff005a019c8cd80530772043a029c3bf012a3e946b78da71ac6014c674409585420252016c25109e213bc0028047250a156400d811d0426109c25784ff08061524113821f077200b409b86bf0b7e366a10fc21300360474128804708061524113808684270ef400d820d850e169a08ec047250a13c4277801b000a089c2ac8857023904de6dc82a11d6104762ac80050a920ecc08e8137041a13046a48571095e13fc42c851f0e9e1a8410983791a4e102c6dd42139a16429c6cd420d8a92047410641378a92047409b820d88260edc6668db503b6346c6a88edd01e61ee20edc3cd0317141476d41378d7e36d208ed1bf0772049408e8eac821f043c08ec2a11b5a36e47978d26821f366c04acbe31d61021e3bb82a11d4a3ac417e8cae808f006c722403b86b20d6c74e403192222404056890c803700c40878227003600ec15084031c9e4a14043403b803600c408782270a920a840c588ce8037006c018810f043e13bc0028549007636fc2ac8557010e011c2018432803700c400d821f041900c6087821f026e319401883911b5100c6087801b043e04dc63280311af64a146df84ef0a920f5404a83871b5e10d463e8ba0812b13c427780050ab20f541c38095023904de087822705f20a82087c01b1d6e006c10f82270a920f7408784c1089a100c6ce81db196a37bc1f7869b0e9204da0edc48f1d0d04de75c8f471d0d043e08792850036087c27884ef044e00142a487e507d2107c6ce84bf03b61a6c3a4851f09fe04da0edc213230a00bc62341378b2212ba087c01b1c5d021e3f283e880a300bc74c401b9e2a0da410f84f109de089c0028549081e15642ab83bd076e006c0ed802d00a23194620880d198501460288d3119ca351c3c08d2880a313bc1138549026e10241ae850508320f34245840d19d636cc6d48b8f010e043c028864c881300142a48edf1b5e105471f4137897610646d78ed90d72102409b44198a0a3d2c1e6874d081a35ac675440f9e2a10dc6ab8419081e091a21bc24708363bf220cc22707ba11342258403085a3bac2af810f07da1c6c35088211b7d076e2078c1b0c5218842ff8803086e076a09bc8210d3a1d8434f86710d2e1c5c261810f0abe31bc1f681370fda161a206cceb01e635ea10fc2510826155c206888907ba1134201906b00c2089c1f0902b0832087c85e8fe7087510361f08f370aae1564202825109e213bc002828710863f9c02b88890bf612bc16e8655088e050c27b840c887709442098559250a13c427783dd00c20f84225906b19aa0a648498465077d10ce27f85be882b011c27f874287630ec441c436f81220dba203c2270fca0ecc95486be880b0f8403091171052091c201841f080a089c20a84071e6e42ec1ee884708963c748358419a056335410f4407882a10142778247083e104488b83e1000a15e427181b503ca0f741df86af250a101c2ac878b008e46548a8850d0b3a2ffa20ac247083e47f42028b7504fe0a1c27783e1000a15642ab83dd008e09bc7f3840d8032080422584d30fe2065a203c3bf07aa10ca202c829222e)) (q (ReplayFast.packedGroup 6 0x25ec0f8816586a603c4541863d019e29fc1ef83d311f6403c53440f1846e033e52180cf13ea059454380f114be076454181ed128223ea0f6c17b067e3f9405290050db5076606789f501e2297c0b28a87103220542a4853081e3033c0b28a8713ea03c400e83e111f60f3c61d40f182ca2a1c06789f5003a0d041f088fb01e23eba0b2c1d91486059454181ed054a050452a41ed83b2290c1458165019e27d40f68477183e20ba145c3010eb209be41691410b6a16c42d0423da25a2cd20ecd20914e2297c06789f51d5225ea0b2ca4307c223ec32080cf13ea205c4bd920914e23aa452f85510bba19fc2ca81530eb24504137872a82a718fc776873b0dd604c40f6847720b20e1407981a0819f290c06788fb00f61bba067c1d90392033c52a81651f5d033e0fc81d9019e2a0c0e48819102a1e7c7f6928b02a63f2a0ecc0cf1506254c1528a5500f61e420b2c8172516059c34882c101ce02d442640cf819e11dc0b240cf87c223ec1e781c9150e033c3488a5f035e1e920b2c16503b1068639987310cee1a0c0b681bf034108de1ee8a7e83b30f747d78a7e82cb05945438a7f068227d40d78f3882cb29fc31f83e111f607dc0ec8a7b08fe3ce439a873b1e1e0f5453480d314b607244fa817d051605944bd41d98bb608f2067c3dd03922a1c31983e111f6033c53f81d9014a45d4446897a81e300dc07789530a763e3c00e83dd003a0f8447d83cf006e152454389f50682206440a8a7f207640fc3ac8a5f0576059a00eca8713ea00741ef8a83068203c447d401d95062a1c4fa834114fe007452a82a51f5d00764fa8a8714fe0d047d78a8313ea2a1c53f8d1911f625ec0f0801d0a363ca466b872f0e62030c36a86832562297c75490ef1f661f8c059c12f056d007654189f5150e29fc4bd834103d600740598f76803b2a0c54389f5068207c400e8a7f1f5e0a940f0854d14aa08dc86a8a5f22ee29ea00eca87003a0f7c47d401d95060d0400e80f189360f4c534401d86960e8c2728a7f21d21cec375842103de01a407789531e723fb400e830103921d6464c928b05760624768877301e10d2e1d184e514fe43a439d86eb0e6a3c3c3998677084207bc03480ef0bae254c7f6834b068a067c0e28b6c884325e4272897a883321ac4bc4219a0860d048348218882f062415d8772882b07d483f82f4882728ac1888966881f23b41578a5c8027004c206c045050d058e26681628817101c1fc40138816103418080370026003c006812b062a04fc255840f09c600546b4840107de18e40578f1f0569103e01b804104ad1036205803700820b4c253440b806e010412944099226264456c8cc715b50fae1d783d0849707d415783ea83c32b5c6b4928d23c906c61f080f5a51a167a023c047131e2b4c2038301006e0054026887315b64a3448883150bd22a8a023c4071e3a101c01b928d062a06c40238407009a00dc00a928d0ab6190418a80db00c206c407a8aa521b2264207ad28d080e06c401b80db00c2039c0ee81d1019e013400a855b0c821854172831503c2092c8fd90d90e6a3c3c1a0833d01ea12ac54d80a5213d092e30a88df1286427c1258ce083c34a3420381b1006e46bc0f041b1806e0c5454f81b11315101e9468d69251a193c01b831508020ccc1f7c3ef120110068e8898c864b0fe41ef83f9064a0c2c27185790a16167a0d8c037009a001400a855b0c8a19048a88f1d03ae074420086dd0361100601b893f0a690fbe1578aa087d718cc9328c3e8707056c01480e507061f3c1e843e98842445c10643d9877a0e6a1e4cac9131e244409b8ab887870ef42d343b3850e0f0a1cdc28703c9051e64d86d0822f27fc0a38119022e186a1bcc0050cb643d2044c08910410d7620284fa805b016401640bb820e02ec2cd435b880648647cf865e86b323144e78bed13810d3e24e849501450d2e31f901c865719942b44329931a22ec4bf927713150bee1de8287002a3c541de82fa864315a4051431d8c7218cc5b042fd850e0bee01b81e4849700fc25141fb86ce22a200cc0191f29074e0fd8720814713e400a84f280f30ef414381d3077a028c2a4801500f200dc7638c91191e31646418c3918923f22051c2fb09f5010e02180a313f203a412542fb877a0a1c00a91210c061324279922d19ba074c00283bd05f6326c1fc8331053a1fbc07382fd0b4e051444d42fd9e2a12e411f856885f7079478a8e4483a70f840c881d309f50be601f828684e735fc89d8e3284b3237c4a8824083c3078400a927d04b207d41a5827312a2462c1204273802a06ec93e853b061230f446f898113163c0c4c38143108e0a720f0c01507ba30f40f0902b2076262a0f0c01503760f7412c81f5187a15244a8918b03c226e44a789650ba63e140bd86e10daa0ca412e878a83c340ec183895f03c21f343e5903e84b3005461e853b07c2001445d827311a20f744a8918b119644f42e7903a84631de44da85ad13a9087e06880fb1f3a413a01ac4bf006907661438036837b136c083c7e1002a3f8201bd2971e0246f401b81bd0ae6076408385dd24ad07660de91bd006e3c04434878b01c607620dec037237a1e548f84037846246f40de88e7148615144b6825905f229142c091bd08ee0c7428580371466138c9078d4e837b0aa410f82310642160445d82fb0e1e) (ReplayFast.packedGroup 6 0xa8c4994019886a006488e409584fe0262048c40316c64aa2043c099010e0244206844d027a09a2048c829031a026414383bd04fe099c0c48301002a024406489bf012a049c16d40958fce10a41b1822f1bc502468c58098810f026414380cb013206240c6828704fe0ef4043842b012a099c1ea924f024a066a043c095013209fc1338287077a0054156818d0a76223c0c48091077210341ea924f010e251c134408786020f842a4808708863a4c472892b143607dc3fb419b845e1fea043c3fd1c8a4aa4043822f0571063616784c70a76223c00a8b4d062d062604c8015069e1904143827f0c06131c083832109b217748a48317059e222a016c077005a0f8a0b2d2810d09057e25f8dc282870e1c1c4849f003104664c6811915a22b5c03f87f4825b0c2c27e411980fe2b5c273855c817f0c2c15a407f95ae01fc01b8315131a0c440f88639187a41ac2718ac71056094a03fc12d15a201fc01184ab0c862a8456b8639017e17744c68119157e3d7c3df41198b2e143a05fc12d15a201fc0118b23154200dc56b8535131901fe0a1890f023201fc4c681f11542053c56b8ad90c660c040968ad100d2333c0b280bf09fa0acc563815f0b0233840dc8abe828704b4568811903fa00dc03f898d15ae2a84946853502be06247c6914f093104665508037131a2b5c16f853480ff26340a184ab15420014182818d157e04c469982b50686207c1d3801316c6046c33a8ad900521a0c08c807f1f2e2b3c5918c4a831b04b45688305031a2b1c2238e76831b04b45688ad707be0596182890f07f20c7c8498ab68287050c0968ce2828704b456883f9121e2a844c6830503e2072456c863303fa013456b8165157e050c8488aab02be0d4437086d519363fc412e88371f1640242898463159d05964c6830503e2072456c86330b0201a427e412d95ae46a423b8f391f5640ec399815f0cee1dac0968165258e2a820b2c1651319045684787a7022a08120b2c4771e723eac39986770ed604b401b82c715ad04b601b8407062a0fe44c68aa1063601842538579025a2b5a0afcb231556072419e8ad882731ca46b040dd9f22421414840c189aa182c0e540b78abe12ec4008f4b0a5e1d1c10387170b520fb2058c2bb042a09b41328045031a49142fa40538eb20c5c73b4007800a066a001c0cb00a606a40d580450afe024400180db04ae39140268053000606a40d58045016212143d88c9b069e185438c9071000d02c620387b0812306a487a83bd016e01ec0018005008a0b4c18b88a7028604e43018091057e1adc4778aaf03f5024600281ab213a05842e183c48007024400184488123014c065809080a706a487a40038196000c0608090800700140d4800302ca02c406e813e8007113421780cb00a60f740018256821743447d0847a819b0f2c1df409d8006026600a803707c220a47638c8a8007042c001834f01323e6c16081e4813307ac001823f0dbe48b41a784e30602424c1f1848306ce0264293829519ba0d1c3f781b707723fd4066835b052a187c0af81e3043a027416d415f8602075476283350f0e0bc40ec8b17128a2d445a7866d06b103362ea8091019a057c22441b7a18e1abc1ab8ad8813308fc36f909307c60d9c240848303d6000c27d8227000a0d3c447829d000e026415b8f1505da0efc20481b707690ade1ec8275a432252a11fc4fb044e0b4c0f581e5096e0ef41b8410b83d6000c91684fb069e20a42718301009a08fc2bc84c705a612dc18a828b03c2142c2e287690ea209d494088b503623e6c241810a84eb078431c804d07f20d341f7829d06623c8442390f112160e64255423f809a000c27d834f1052138c36f83f9080e120c240800703c218e411f82b3065a2d5417983ef0a420a2a11fc04d00060d3c36f83f9080e120c003829d03ae223c04c9093000a0cd493182b7047e09d4176c6dd06dd09d603c83be83d7180c0f58003245a0d3c26382ed04ea0b3c41142ed809a101c829833083d7000c916834f0c06131c16981e51f3644d484984df20a60f8a001c00303d60c741bb829883d707ac00184fb1052013414c87632362129a0f5c003039212ac27d882909c60c0456b82f70c72326c0f584a7059e15e423885c51646480a001c30100062b5c1768ad909c60d9c2bc91df11b90bb656b84fb1052013414c8c9b094e0c94900400389f620a4001804d0532078464d84a7064a0c54176400389c60c040018adb0c5e0cfc54b852d0aaa1d74375887d131d0cfe8d9909312222fb455c4003867e12dc1678002867f0c0436f836711610c7618084e3039212ac17b89fb03d648ec1ab852d152d0bde0e484ab09c60c0456b81eb0b762372160c2d30dbe180c1b389911532244c56d852515b10ade9478cb885170174200424d8bca20f20e7c05d07e500360068622830b07540c24165839e059205dc63d0639014620d80ba807b00f4028409d83ae027211bc4ad07e905fe223817e83db11e401b41d9992610aa0e6c03710fd061e1d3824c830b061c0c2416583ba192a04ec1cd013903c661a913f11c6140c3168c4e8037006c03d40cf85760bda00ec0f1003a254c06783df14fd00760678a7f003a008c4fa81eb01e22a0c31e8165019e29fc00e802313ea0cec8298a5e803b03c400e81d92516290c06782c314fd07660788a830c7a)))) (q (q (q (ReplayFast.packedGroup 6 0x7c263812f002a0f1c008805110520b4c447809d053a012c0eb828d059e04a202fc4c7025e005400f810709b20f1c258401f807a041c097801502aa00141a78011098e007c61a809302ae107c02f813b10c20754240832b08be0ee41cd405f807a0f4c01e812f002a024c0ab844702aa007c2718143229a30d449e909b00be27844e589d524e626d202fd09b00d20d1433186770dfa0e74405900306ea017a049c12f002a48b40aa803d07a6414c011801f0b2e0fec0498103023e066c2cb802305aa120c0228186823f30d47458e268207414c1658f57023d024e097801502aa00f48298023003e30d4008805105a6485c5128e26803f04bc00a81550206051c3d8813d012645640a88155025e00541fc801f007a0d3c829914a82a3238c3f6913e828f055409780150011007e0aa80b91e6e007a049c155025e00541fc8b750125040e01e812f002a041c0088051101e040c2238b650b36008c049881f028e066c3684147817202741bf4093825e005440784c7000a00f408384470b36190c1e98321069e004402880930f6a00fc064809d04a5040e01e814307a6040a0a1c03d020e00440a8802303fa4244240832b18ea0ee407f4103825e00540aa857909c6040c8a688dd062227244cb86a91385040e081813b007a04bc00a8155098e15e4271914d09020c842e588dd01fa071c89e86350a561494118836c827704bc1a78005098e0aec18a8584820704bc00a81550af2138c224914d0276040c3ae86eb0b2e3fb428b8240827718e446e813b0622168c4e9413b8b821dc4375835502860d4a081c52b027500f6097801502aa00f408181471869040e008812f002a203c00284c7078e0d3c0814147828e00f40978015101e11340aa857909c6060c8ac87d91166140c2d28bfe8307051c31b84e302aa04bc00a844d083e00f42bc90fd0ede1cdc1fc859723fa238c794813c828f051c263812f002a0f1c1a78011101e05540028183127624342258c6d03ba02cc1434183825e005400284c7078e0d3c008880f0306040e081829c8307138c0978015101e11340c1844b13ba18e43ec8f211639060e0978015007a138c407844d0c6a0a9c225899f0fb23c8456f4147825e00540aa83c107c500f6226841f007a02941cd401f825e005400f9236807b00f4008812f002a203c0aa8005098e0f1c1a783e307a2040e0ee8c6d089500f6097844d0806014411383b917b9007e143809c8023131c5c3856d0822051c09785eb002a203c1138155020e0d3c1e384cf033215d465687ff0d26004400f82d522c620a4226828704fe060c8a48289007a359401e81030d4e1d240ca8c65072236720cacda51b5646046cc41038cde08840278c60807b00f410786970d361a8c3a48103032a19bc65b8cbd230232aa0cac03d032a31e2081c20f0d2e1a8c5be8103032b097c2828df4828f15b420884c7170e04bc00a880f02aa0d3c1e38195033215d465687ff0d26007c0da8279028d06661f883e3075a18347fd4195825e00540aa8411098e2e1c0ca8cad07e233b20cac1c90f0d04be028835d000a131c0de834f09f61f5c169812f170e0f7404e82fd16ea0324049844a83070ba40b5c3d3076905561f08155032248da0aac9410139054620f816b0b35050e209833b16620c444dd413b8c6a1552061c0c307c5047e241811e825f0bec30184050312019a08ac189022a0ef40634115822a048c063c015018d048e1438098822b0054301911505f904462718254821b1c2412940f3886a050a078d14d01e22a3205bcabb12b102ce1dc83d080a70464079805314fa1b1481d405381e6045452e86c5016e014c47c897903de02cc5378f850dc61d44086801c81e703cc4f980b700a60cf452e8111082e0d941618a7d1e720c04963411581e60b0c4f9411192f229640a78c57016e0cf452e863301e627cc059805311f242c4923867306ca0a8c366871f02ce1a441338aad022a179c0ee813b0c3a111453a40f3816e25e40598a6f0e1e007205bca8512f2014c0598a6f039227cc362801d0c7204c4079897900a602cc5378a85039227cc00e8365016e1f42079c41920ed02ce0799209150a02cc53e86c519ad03ce08c80eb13e50306394821a816f066401b805311f2050447a40b3816e27cc05980c0816f02dc01b80eb8196213a059d209016503060298365016f014c03d8419191502ce54283410c66100c02988f903d220440598a7902fa1744060822b034e069434087271ac228bc1e98a6701a602dc08881228183014c47c80a507a6299c0608a75088e01ec39e40c1885a0302059c05311f205fc1e98a7514ce02cc060c0eb06ea38dc079807b197502ce1e98a6702fe29d402988f90ace25e2029c0c1033a27cc02989e703e203bc54283df14fa3ca466b873118ae1a0c0978a79032a297421187e302aa15f425d80b2825f3ca439887510d061cbc39383410c6607c47e185d121aa436c6b0812f0f1227da060c053241229ba029d20713ce18fc029830118ae06744f98ea91dda2974399872f1da21c8c39380c114e9014e4f3863f02a247e479c903b0e6600dc00e80530ed6060c8228a75114241b20a8c47717e103064f381510c7e3aa40608fc514ba29e40ca8c56833b411452041398272410a0cdc0ed20a631ea0c6d275033a43fc69e413d87b648ca093cc3715ce) (ReplayFast.packedGroup 6 0x18aa05bc3a10022000405b83f91c9902de08c800100c213941af8b3b12222a5c55c81ef043d015e1dc8f3300222d9c0548481222e001402b845d0c3a187c8e2887509c1015e00080110e120b4c18084831e66134c02a8057007e02d40549117090201f42bc83dd016e1f0c42882270002018413f914d04ce0cbc1b888e3186a44fc16c862d025a0e5c12485030b6e456205bc00100221c24169911700fa089c21c8f37032e032c74d83f906e102d60548483000210e479b81c9016a3ccc1dc905310ba134a05ac0010902445c79b82e920ae02d2054c0010872104465682e90022000403e825505a60c0421c8411195a120c0549117059e498c93683dd096a000449588e50592287205ac3bf0a1a05aa056c383075e31b2051c001215502860508f5d022a483a050c641000a1ad405185970b2a46fc00286b50142006c3eb8872814706242ad40a1802a21cc00a83d5000a4a1429e83dd077a3f6c8e180da8133260c63584e712d5025e0009258812702dc186809681130f545e340738986022202ec4c302bd002e0a5814d0015014634881670fde039c02e90a08057154c50940019282024c039801f00a200ac1ef8001006e3aec11c407380a2024c1ef8ebb00e5024e3018050805725040b783df145200ac1f0811907be2c4407a803c8057024c1ef8fab0056112c399876b0d9e19dc1f0811902de28a481d803d05164a341528263152e45ac0258a88805705bc25583e102320f7c5148051000203bc0498e77007a129c015928d0b2e2e42049c699205501464a083e10232024c028816f006e0f7c49f83d7156a14ac51f84e90c322fa44b2409380a200dc0498a4501be2642049c051006e05bc61d84aa80a30f7c04981b100a205bc2558f290e761bac1f0828b06fa0782049c69907be024c51a8aa8812705bc25583e102321a641ef90430dca1ba43b587371e522a7c0c08ad280ff01b44b540738002094c0008941047501c627284e9003901be126819680bb103408d405187c24a34660404b83e2053c037402996ce033400080591f261582000c1910e120f7c014804b00f6089c082819107c203bc180828102320144173805d12d6260c01e84e503ce33e40008d7c80bb0414014807b00960a041ef8301000a0f8408c8101052e018402e859f0c7607fc82d81490256186c44e866b04c212941df4051820a00a403d828107be0c0400283e10232040414b806106d20de42558a29007a01742cf863b08fe07fc8fa873302921bf430d839f0cd60c542728fa3091900f66c8885f130500a60288029076e041401e4051841600a403d807323ce01fc1db8071020a327c0e9828700a20f7c025860303d901fe01483b7020a479c64f804b05b901460828029076e03bc3db4029809601ec0388073020a0404084819107ae082c1df802917e6177c22a818f099a137a014c3d7077e02845f9802902422102025c07b00e201cc082810903220f8443182d3050e2f3c08c84ab0096165c3d691e7184a09842fe404b87be0144226804a80bf1974368404b80f60f5c028804b00e206442cd838b1ddd014603d8073020a0a1c44c807f00a2044c02f407f91320414143841f00bf0e6c0c883e1251a01fc63881e109ca26b46aa405191320414143804b00a20f7c002807b020a064403083e100be0bac527893f11be19ac31c8d0f1be6186c9468c710292067c42d405f83223a52028c89900f60414143807106e60f7c1eb8bc71e5a11040a480511c4a01841f081e10362017481590c480a328a403083e1149e24fc46f90c5205a3422025c07b00e6041426583e91e2500f607784f4807313ec11384c70146136440791b7007a004400f8e77246e0a1c1de803f077202e43ef85c905aa11d401c856f0bd604cc6da8bc51a72062c12f403d850e445400f80c7081a445400f8011098e138c1e3803d00c2064421c87df02ca329c06584030b2e03c201ec01f246d00e61de8424803f00f400f82d3098e028c26d88290022026427d8227009617ac2d38179220a00e412f850507723b6a025c03d098e028c008859b0806136c414910522763ab201ec01f05a600441e1401f807a0f7401e82d3059e131c05184d709b6127c414801f00220a1c4a080c900962544308888f0e3224c40eb81290c86064c89784030ff6441412c88e5227643da025c34f000a131c05184db00222dd414380c90e5a250413f803d05a620a42bc827b20a6166c1de842507ca26a461a913f177a456201ec04b007a030c143404b802a0c5c26382cf014613641438b7501920bfa01ec05116ea00f400a8287077a0b4c41480050eea012c4534051813200f61eb8051098e424c05184d709b620a401e4051803e0f4c51484c72126028c26b84db10520d3c0028301002215e41438b7507ae03241de80b30e5a03a42c490dd22b230d431f810a807b007c00883f9007a144441d89a8807b0b4c1cd401f85a6001400f8015062e1dd40ae815922da02d404c401f898e028c26b84db1052001416981c902ae02b442381b51c8e02cc0c2926b07c500460978015007a007c1e98155098e0f1c00880510902120c190809300be040c13890f10bba11640ab83bf083e424485d92368207017c00f812f002a131c1e3922d069e0cc202fc4c7025e00540aa922d003e1844299826701ce024c02f825321560b5421c82ca8127)) (q (ReplayFast.packedGroup 6 0x73200dc01500f6016c023801b07ba0124722405b848e011c2ac8557077a006c00f8015055a0d3c02d8067012a452403782db1a460cb412488670b7101be03380470036007c1a7809522920c6400a80af00b6100c022800318aa0b341ee844b085a1b22033c04700ce006a02dc01b008e016c033c3dd010d016e00a80af08060ef45464049802a021c0574047803600541ee8301008e00dc04c404787ba032c63b83b9002a006c1de83010a9200740238ca51d2e32a46ca83cd072a3a0a023c3d50142029400a81c113d6463c06e804700fa034c024805a808f00544a880ae80370ef4033401581c2036c1de801507ba006c5b3844d1ddd006e070801501b6006c5b383bd22cd006e06d808901c206241de9285002a0f7487c8f33003607b42258b67238a011c29b8115082233b4266814b019606141dc806f09a5022607080db02d2005404480c282d3038400a90f9007e06245b3818e822b47cc22540e181b60a1c1ee801b008e006c180828707ba026202dc0a50142016c548831281bb0ee47fa4007800e0a0a045ce65193a0216021870880cb0c0483540639fb205a2005c52d01a207dc23e80e1158649dc08a872f0e76018c0328f791f0e3e4428380850016022c06e865680170d841588b7b00161aaa06ec0d102f605dc06e41c589ca18d40e2875d0ee2171a0e2c6690cfa0d140e290b081630c54058411d8006488a00bc4950239003600b800c835b0b6405741a1868206b20cec4fb041d05c601f8234822f01a42f840418082045a08ec49d047d04561c687a281eb08ec0f140e18bf23f2a057c0f5022a067487c920f060200dc13f8b75050e02940578171043a03840e5837b1c0e0c248d3811c82e30c5c08a40f589f601ec1ee822d02e200dc08a8287014209ec09580a5060203d410f811d115a25c40d081ca84f70d3c01b8115003e09fc14391491a460c5a057c0af053e00720b8d18b006d045605782a3022905861a7827a822b05840ce811500221ff403c8066822b05840ce8115043a05c40e08e9282e305c40ce421d853e02ba0d7c5f3194905c60d78e7682c302bc14f80e1033902be10e819d015e006c01040af852a067405783dd025d02be14a819d015e0a5c09940af852a11dc10e80af08b60a640b0844b02e10a66083863708ee13ac180845b0212082c0368ca51e4a0cf4085889f02f102be14a81070c6e08742758301006e04ec057876f050e1cdc79480cb028d0a56154821d853627a414c80f5033a0a54528821d241e00740ae896f193201a48cc91af148e0cf46a78a48843b0a6407a829514a200740ae90eb0e661dac33b84e3004e291c4b78c99235e14e419e821d1142292214dc29901ea0a545288c9919ad0a660ce8297822a212a14ac3dd0339087e4f482a302b103d652b82a301e90876402815e839f014c1578158811b052c04683ea815b14ac4d84047862a011c00081cf00d20872018c2a9043d001600280ac80030004018409980020262146c001110d049e0008126850700041b74281800a0a0a016c001005902c600280b084e3000420541538002054a0b1c00502c509a600083ee84c70004207426180020f2212fc00108110956000834c849b0004194423f800a0ec211dc00107490476000811c838700040e1423980020a6a118c001229904fe002813e827b000409e422b8002277a110c0010ca9087e00087ea843b000466a420f8002115a105c00105c908160008b9e8403000428a41ff80021b2a0fdc0050ad507be002886083db000421c41eb8002238a072c00501c9079e0008a80828b00140a241e580021e1a0eac0010d49074e0008c4c839700045f541c1800231ca0dec001114506e6000916081af000406b41b78002162a0d8c00111c906ae0008952835300041fc41a7800207020d2c0050db9067e000921e833b00041b2419b8002140a0ccc0010c4d0656000913c832700048ac4191800244fa0c7c0050b91062e0008c34811b0014046418980023cda0adc00502b5061e00083e2830b00041004183800223120c0c001119905e6000891682df00043cd416b80021e5a03bc00100ed059e00088e682bf0004479415d800223a20acc00111a5055e000890682ab000445d4151800223b20a6c0011181052e00284ae8293000448f41478002235a0a1c00111fd04ee000891482670004493412f80022482096c001123104a600088c282430004468411f800223c208dc00111ed044e00088b88217000448e4109800222f2083c0011249041600088ca820700044634101800222fa07ac00111f903c6000895681df000447040e9800222da06fc00111b10336000892e818f00044aa40b78002248a054c001119101f653189ed041229aa02bc9590586289a004c0090152000405b807700b201f4004825100ae030e1de8eee816f002401f80a880131c2406380c30036000400480b700720fe2004c10709b2377c40490890011031e38486d900ae030c063801b00023cdc083834f077e0f4c1da86b102ae100c54640c780360004030803f0e1202dc27184c70fbe071c89e8f0b01f9030e02b8e76816f006c0008439007e1c246ef871881530b4c1068057816e02a402b82d3076502de00887088153015c88b83bf090200442ad80a900023cdc05b80c30532178c31540c380ae0a1a05bc05701520f4c05b82811026) (ReplayFast.packedGroup 6 0x1ec0db802500da336c0d78172804b006c0c780af017604ac0c385ab00f600bc003804102be111c01281a50d2206f404d404185520abc029401b8082006c38480410036090c12d80711c9a010605c8067002220a40e180a31066015470e80410fd20d9c14381c9146901063fe82271e2a02d4020406780ce02e60d4801b803635ea033c0111e2a1ff4051822700ce0e9c05ac4031295019e1b3806681271fd48f48faf06021d64187809306820cec062826f12e502a6035806d0091026e74b8c5d00e1009604d8024801f003c3b3409b806a063c0d1870f030d023e0758118810701ac866408180d603da032cc091745017e1e98af0809326f402480a9013603a402f8121000e0414904818317461ccc39787230daa0554047806501020534081808302020c54137408f81c2044c0db8cc48103001c082809b01d205545d1873b0dd61cbc36a804901520384032814d22d6050408087bd0211019619d8bd12011017e4de80e10c7a026c1188049015203a41a0815500be0684821878d10f2048c0808301212641ac32981290206099c29580650299017e04d80e90682012405485d1137a08c42c086d30942017c081404982aa038404081210c5e0124084852d089e026c074816b02de02d4082823102460d04821877f05ea1ba4370851b0a321c4c7bc86d507a604a406c8bef209e09740478ba509a205342e683490ac60c9a05ac0490102048404d80e9024630ea040c09b01d2001c100810501c20124084852d137a048c80c404980920484003809b01d248248bb844d029a0cec749404981c202d408283d3025214ac31789bd0092040c05c80658b46174c14282770e221c942a74049937a02d4082809b01d205fc0c1858122ee08c43d580810092019408040b9a2ee053205ac09b03f203a48bb88930299026e8c5815480bf0c04835819480b7000c16b40498ff21592011c2a70a5a1d6c0888554801f0f9c38f87270861001e011800f2412112400386030022190c30085d920ae02f4174905307a603b405a827f0c560efc8a480b90192056c14e871904ae075c02d805f01e6387c169804880bf16cc1404023801e180c0089053004602d40ef825700e200d40e7833b1d2d003e321848503a218042ec80bd05d2414c076800f0c560efc14e9148801f09fc003c6430c02414c2ec80ed068e001c24281d1034e3912003d0530c8618042ec80ed068e0f4c90480230906001c3da83bf001e026c0d340078c06165432186010bb203f4076858f20a602f417492090046035c0f2800707fe0cc40c59217205603c2007c7b5077e003c04d805e81fb03ec904864303de0fec35e40fb806e0672078c119130e2b040ab8181038902ee2758070814340ac161875901fa071c296819501a20a9c180823112be414c078829104ba2e9405d80a5014205f44d78b5b06824032078c2310a5a034415386bb1ef2199c3a9834501f626c40308969082902ee13e902a814314b406882a7064603e433086671ef21d6c14989b105c62c6c1048b2480fb09ac2c14067839207ac03e80a101e2019c05d813507a62d2a05dc06701e201a4180830d060a007459280bb1696424c58581111e1502ee078813720d62d5a050c1c9017601f40f581fd09ce02820fec1f10622217c1aa407d83d607f40e4807d024227940fa83d3139a1d5406980ad026a275c3ad8301060e199c72389b701f216dc052911f092d07ae0e4918b039501c60388052802b00541464039802a00e2093c015024d014e00a8052805b005401641e7802a09c208cc0150231078e00a828a83c3005413441cf802a098a0e6c01504bd072e00a82548177005405d41ab802a09320d4c015246d069e00a8238827b005409e41a3802a08aa018c0150061067600a819c833f0054916419b802a08120ccc01503d5064e00a81e6804b005401240fd802a03f20c8c0150fbd063e00a81aa831700540d44187802a069a0c2c01503c1060600a819e82ef00540cd4169802a06620a5c0150325048e00a8190823b005450e40ef802a062a070c0150301037600a89a081b7005457740c7802a2bf2061c015136502de00a8b06814300540634099802a02da04bc01515cd025600a8b02811300545064087802a2b8203fc015164101f600a89e280df00545844067802a2d82027c015030d011e25e8f3f0e7d00d601a801505560aa40774035802a073a017c01509f5006e017801b00ce00d200dc0150036072402782d306ce011a00dc01b0081013e00d8003008100be169802f012e20a471d8e53009e0e3c719404f802a0b4c20e81ed06ce180c08e804788b60a1c12f402f85a62254727803519220114001802f18aa085c34d8749008e0eec72083671e35011e32f8272806b00d40238e5105a6445464580110486013c1ca8e4c809f393c8538697002238c470b86a31ba60b440278cb305c2383a023ccfb00222fec3dd40359c9e011c78a812b076e12ec3cc82170d361d2434b86c3191631dc7268e3f19ee00d4162880d0a0a0eac1d486c703d205f40d186810e1a0e4a033c3bd008f38bc89d80150af2197c24987af10f5006e201841d227638ba00ac01500360a1a00ac06707ba005403d804680cf006c1ee83d506020054091884b050e077c01b8b6f1e7218cc532897718c6046a02dc3011bb1012615e8316808f151401b8c9d00fe))) (q (q (ReplayFast.packedGroup 6 0xac029801d006227c419c815880630c0402980330602001c029811b0fa6482437286e914da19dc3438961037e001c11e8a3e804f00ac0298027003a00c40ac8fcb0e761bac3e94031804e00c40158053006703ec19c9209023e3ce475480af0282073a018c02b06220072013c007005627c49048a6d02622984013402b805625dc0248053030e25b400e82c903b6024a015c053009200ac24d83d312e900ae4b6800712fa0d0402b40259f961cdc011400f801e009401a899e801f0094018800f12fe010c01280490056001c02689a4806300944d1400f804a00ac00782c90091003e0e382ef00621604012802b009225fc272803312ba17dc4ce80671336168c00784a8806718f40d983410b021b94371876b0ea2170430587c08063001c4d280258056009403280070266151c5854025806a00ac020802b0c7a00cc1578037006206cc1a0817d0dd2092c5cd87010a8e17440be8451068200940398d94806300c401580330a8e2a5c0758a0e806f00ac0198037006600ac0d982af03e218f42a3900f00bd00c60158033055e07c4177806305de00ac0198031006f151c54b8a0f0bee2c02018c02b00660abc31e8047141e00c49238ae280632a5c01582af004a00c418a806715fe01ac01b804a80d703043b64067804a00c418a802b055e45ac79d804b05660cf436b821a808f00ac2a3803383e2050c083831100660bbc3878581028e17dc0a485d109420cf416181788067041c188802b00ce21f437486e30dce1a1c3a8875700d6051c01987ed008d00ce03581470682041c015863d0272082462590af006602b4921406b81d6050a033c107028603ac0a3834100ce041c1888025006214d473b83150275019e22387ed029501960158035008301042a3812e80832c1401ac0350081018e0d9813104321b940df867724d101361a0849b00c9011e085817f029100ae015806f000e00d404a402b8056022404780630056022406e809903ea046417780b706221604161804b0ba60cf4250402b81ba00ac043830510f21b9433b809900ea02da015c047005602541a080dd009a0bbc38780b6809b037404c8069016e0c445f0804d1ced011e012831500610106023804080cb0f4c4cb406380560252026c447018d012e4ca8179012e151c574404180562c2a01ac04113462a5c0e48a0f00960c040e3826f15d23aa401a404b808203bc79c404183920104025895d0082012c4bf80dd02463ebc19c833b0602264c137899480970c4419c81c90112054c01a4047805606643fa89a48083041c01581330392051c04c8635004a00c40a18287014a01040bc80b10276169418384e500c9010619d817b24cd00d690482ee805700ac0a1802b020e01241888cd72316051a015c02b016e00d4012803106723e9c18081c7067a2ba454b8037857609b410a8265027d00ae01b802b01ba0c4408b402b806e00d401587f505de03ac4bf4037855e048c1888025006249fc8d781f30e660cf406386770d9e1dac093804b22d6021a01ac035141e022415787f512b900ae0fb86310b0225c479c8fa7005648f439785bd0bde152c1034035987607dc0128031031603bc4498127050e02c40bb8333024500961138031006a00dc2748025025e02bc02481f1061a0f4c122812c806f00d401884e900d602bc017810e806b009404a800700de18cc018809900d602bc06e830d07a619e406d4025806202bc0128223016d00960578e4f006200d41778037004a01248f0830303f234647e587330e6a1bf43568f0f00d613a4041839f010219641b585291ff2148c12782250e8d00de18691e0804b257401880af00f625fc024806b1912032c01281b4806b00d419c803700620c34020804381d62572020c031061a25fa01bc0af006230ec01b830d2412269201bc0af006a100c0188f690dd2199c61d8e4f03f2020427480a706ae14a40ef804700361ff41144035815e050c0758147187648240994031806a27a40188a51000e295c518815d00a60b0c1e98a4914960cf424d403582ba07a4029803114a2001c52b862f015e410c1e9900f149500c6057801d0fea25ba013ce77000634ca00dc04300f2007c0d4401781422d72001c0170036000c0c5804d006e004c0b28256802f000c00d81e3031600dc0098f150022066c0d280e701c6315405181450302009c3598069013a06e41194003802e000c1298024804f004c40f81fb0891005e00181c301461c24008818904fe005c0b0800d033e2d7200bc01105ae09fc143918b047605c2001c0250036004c095830105a60c5413f828716ea02941de800318aa08c401380611052070c05181ed0442133402a83b901ea05d400b8951024605dc09e814f00c5005e0cb8237002e18448a44027804a0c540188951050e000c11882d3003604ac12b84e30c06009c024825903761ea402482af0185009e1808027006a18e402080df03620cda020c069055e0474652403580fe0abc06640278602053c0b686770cf61b943b78027032624ac7c24031850e000c0128315003604ac077812302ee04f405f82570cf6138c3b78026804b006c057802512a200bc020818f030e01ec0188243023605448d7833b037a07240ac4031803601040db8025031e0b4c1438003006a180c0d181d501aa00c2012c01b0082063c31c812b000e068c01780bb030e) (ReplayFast.packedGroup 5 0x400187e71dfa006490a8604801b005475b8005802e0b4c006802100b601140028227002a0a8400180908043005c14381190006001411383150542100c72282af0336062c0f381a5000e07fa002c227002e0b4c00a800d00060014022805b01223a1c2478eb8800b005400b828700060b4c18a8e850c0600144ad81ca802f003416d801f006500163018004801b00341de8017001a006c0008021002e0b3417e40218486007200bc00d002b006c019400d801a089c013400d803a00d427182b3005a0b341678315002e005408c863d001a07840f185210309005e01a802d013a00560168315002e254489582cf059a462c0008015000e1f9c1508021172900d6019801c802f005c013c02f004d00366cb800c802f005c18a82cd059e0acc01a803309c600c490c4035802e0c5411382cf056600cc2718031001900ce00082568063048c07781770c72148200bc001002e00b60008252804306c412080691961005e010801c801702ec0c740098002314c90a8efc800b0d9c0e64001800a000405180550336000c72240058002000c229801d0146016400280070012462c1d3800b08060944150805d050e08441de86970d46003474a801705122da200bc95b033100361508e4f1c66123c547400b8002028c3848453000a00240cf834f0386062403083a708060a84045800b002e25445ae400b801a033c8a540058002028c02c80550006114c00e918b074e013c849800504a20a1c1de8031016500168498403010a0a1c05981ad15190006005845300c2116c000802906020f6400240298232078c0c281e109ca1d7a002c119000a082c01e4005801209d2000c835000a114c000802d001210ac0158029051204940194029831a1a7c3798c43096600a47988ecd071e3bd2019c1691be500b6027909300560a1c01f83b9005a00c60d68df2800b06240f68001231608ec015800500121334018844905f201dc02a84d30066254485e807d032e150c8ce921102c500ce0ad800b08b609fc2a082da80630004005802b000a0f4c004918b0476116c223842905f201dc269809f08ea0b6a002c44d0896013c055838105f2013c0c481ed02b600140728115011900ae5b38286805334e428e8b6880171c24000c453003a094416e8453003a094400d84e304060044004802b0052013c849800f006200e408c8a1f0356062c000803b001500c600884c7032200fc106402b88a600741288e76804f077c00ec027003a00c4015802f017600cc0b38051037a3a5a019c01d004e00c405d802f03823a5a015c02b003a0c440f88053015e217c6c84031803a00ac2a38052804f07240138301000e)) (q (ReplayFast.packedGroup 4 0x22003c021000700140868007003a078c0c281190c7a000c00884e3069e00240f085990a410026002803b033600d40ee802d019e09e2003c0050232074c1578005021a138c0048b1103a60044001801b023248646068447000e003c10982610eaa14ac06983f71311001e002810d09c60024588801b0022000c08c81d3243230340cf800703ea40ac31e90fb004603443ae8667051e1bac07c834503b2029407f88df245d002600281d3023218f40128659001e14ac109400580160024017800d0009002e004800b001200bc0154005800a0062006c07b0013002400180168013002401c82dd062a002400d828709c6180c00f82db056600c401b887722561f9c009800c8013002412b4013819608ba004c835050e3ccc02c800900260e3c00a402b805620d4249402b906a00ac8b34031851200c201dc2890315003e849800e806f254400740018002441201ac653001d00ce073800e805b038c0074021800235e200fc0011af500760008d72803300046334017800236d200ac0011b51004e0008d9c801b00046ca40099b7a000600081df00110006000802e8013000400e400581520072000c02d044e0034002831500020a8420180151c9e00a48c58033003e2294004801316c5005600682270542001400a83951df2007c778819f0806) (ReplayFast.packedGroup 1 0x9c0028003003e00ec00382510336003c019800900363e4c0004009800a0272003c005003e000c18a90250051000e0868003000e39dc002902b069e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26964 : (runProg 6 (evenMask 217) (s26964,get4 s26964 0) p26964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h44 h46 h76 h82 h83 h88 h90 h94 h96 h100 h102 h104 h110 h118 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s26964 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4188,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5082 u22 22),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2135,(R Z6551 u44 44),Z2135,Z2135⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z7407 u46 46) u88 88) u110 110),(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z194,Z4632,Z194,Z194⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5309,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R u104 Z2497 104),(R Z6794 u88 88),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3451,(R Z7685 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u104 Z386 104),(R Z4786 u22 22),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1394,(R Z5501 u124 124),Z1394,Z1394⟩,⟨(R u49 Z2701 49),(R (R Z6978 u46 46) u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3658⟩,⟨⟨(R u15 Z634 15),(R (R Z4939 u22 22) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1808,Z6042,Z1808,Z1808⟩,⟨Z2977,(R (R Z7227 u82 82) u94 94),Z2977,Z2977⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4262 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,Z5166,Z940,Z940⟩,⟨Z2182,(R (R (R Z6674 u44 44) u46 46) u110 110),Z2182,Z2182⟩,⟨(R u127 Z3256 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4696,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1189,(R Z5349 u22 22),Z1189,Z1189⟩,⟨(R u113 Z2532 113),(R Z6827 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,(R Z7739 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z447 65),Z4809,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1464,(R Z5650 u124 124),Z1464,Z1464⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7034 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3718⟩,⟨⟨(R Z693 u46 46),(R Z4963 u76 76),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1871,(R Z6126 u94 94),Z1871,Z1871⟩,⟨(R u63 Z3023 63),(R (R Z7255 u82 82) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3981⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4302 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z984,(R Z5205 u22 22),Z984,Z984⟩,⟨Z2238,(R (R Z6727 u46 46) u110 110),Z2238,Z2238⟩,⟨(R u127 Z3292 127),(R Z7545 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4739 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1267 90),(R (R Z5401 u22 22) u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2549 49),(R Z6858 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3553,(R Z7771 u44 44),Z3553,Z3553⟩⟩,⟨⟨Z503,Z4885,Z503,Z503⟩,⟨(R u32 Z1516 32),Z5828,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u127 Z2849 127),(R (R Z7141 u46 46) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3773⟩,⟨⟨(R u15 Z732 15),(R Z5029 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1977,(R (R (R Z6278 u46 46) u83 83) u110 110),Z1977,Z1977⟩,⟨(R Z3092 u44 44),(R (R (R Z7289 u46 46) u82 82) u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨Z141,Z4452,Z141,Z141⟩,⟨(R Z1045 u22 22),Z5257,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2344 u110 110),(R Z6755 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3392,Z7644,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z335 79),Z4765,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,Z5440,Z1343,Z1343⟩,⟨(R Z2645 u83 83),(R Z6884 u82 82),(R Z2645 u83 83),(R Z2645 u83 83)⟩,⟨Z3614,(R (R (R Z7833 u44 44) u46 46) u110 110),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z557 79),(R Z4909 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5872 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2921 49),(R (R Z7178 u82 82) u83 83),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3847⟩,⟨⟨(R u79 Z754 79),(R (R Z5054 u76 76) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6402,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z3163 127),(R (R (R Z7339 u46 46) u83 83) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4112 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4202,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5087 u22 22),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2146,(R Z6562 u118 118),Z2146,Z2146⟩,⟨(R u63 Z3235 63),(R Z7429 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4644 u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1129,(R Z5314 u22 22),Z1129,Z1129⟩,⟨(R u49 Z2511 49),(R (R Z6801 u44 44) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3458,(R (R Z7695 u94 94) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u104 Z397 104),(R Z4793 u22 22),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1403,Z5507,Z1403,Z1403⟩,⟨(R u49 Z2712 49),Z6992,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3668⟩,⟨⟨(R u79 Z647 79),(R (R Z4946 u22 22) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1813 u100 100),(R Z6058 u94 94),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2990 u26 26),(R (R Z7233 u44 44) u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4282 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,Z5189,Z971,Z971⟩,⟨(R Z2187 u110 110),(R (R Z6691 u46 46) u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3261 127),(R (R Z7519 u88 88) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4712,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u32 Z1199 32),(R Z5359 u22 22),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u113 Z2536 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3503,(R Z7754 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z455,Z4831,Z455,Z455⟩,⟨(R Z1471 u31 31),Z5689,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 Z2808 63),(R (R (R Z7049 u46 46) u82 82) u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3735⟩,⟨⟨Z702,(R Z4983 u76 76),Z702,Z702⟩,⟨(R Z1894 u38 38),(R (R Z6155 u46 46) u110 110),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3035 63),(R (R (R Z7261 u46 46) u82 82) u110 110),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4308 u22 22) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z988,Z5210,Z988,Z988⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6739,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3317,(R (R (R Z7559 u44 44) u88 88) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u102 Z292 102),(R Z4746 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1277,(R (R Z5406 u22 22) u124 124),Z1277,Z1277⟩,⟨(R u113 Z2570 113),(R Z6872 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3560,(R Z7788 u44 44),Z3560,Z3560⟩⟩,⟨⟨Z512,Z4891,Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5833 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2859,(R Z7158 u44 44),Z2859,Z2859⟩,Z3813⟩,⟨⟨(R u15 Z739 15),(R Z5033 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2002 u40 40),(R (R Z6334 u46 46) u110 110),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3097 u44 44),(R (R Z7293 u83 83) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4060 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4464 u124 124),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1052,(R Z5290 u124 124),Z1052,Z1052⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6763 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3399,(R Z7650 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z344 79),Z4769,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1357,(R Z5452 u124 124),Z1357,Z1357⟩,⟨(R u36 Z2666 36),(R (R Z6912 u44 44) u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3618,(R (R Z7837 u46 46) u110 110),Z3618,Z3618⟩⟩,⟨⟨Z586,(R (R Z4919 u76 76) u124 124),Z586,Z586⟩,⟨Z1712,Z5915,Z1712,Z1712⟩,⟨(R u113 Z2940 113),(R (R (R Z7186 u82 82) u83 83) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3859⟩,⟨⟨(R u15 Z760 15),Z5058,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2089,Z6454,Z2089,Z2089⟩,⟨Z3175,(R (R Z7357 u44 44) u83 83),Z3175,Z3175⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4241,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z5119,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2165,(R Z6611 u44 44),Z2165,Z2165⟩,⟨(R u63 Z3241 63),(R (R (R Z7497 u46 46) u88 88) u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4660,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1153 u31 31),(R Z5321 u22 22),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u49 Z2524 49),(R Z6805 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R Z7722 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4797 u22 22) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1413 32),(R Z5630 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2743 113),(R Z7007 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3684⟩,⟨⟨(R u79 Z658 79),(R (R Z4951 u22 22) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1822 36),(R (R Z6086 u46 46) u110 110),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u90 Z3001 90),(R Z7237 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3958⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4290 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z975,(R Z5193 u22 22),Z975,Z975⟩,⟨(R Z2212 u44 44),(R (R Z6698 u46 46) u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3267 63),(R Z7528 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z275,(R Z4724 u124 124),Z275,Z275⟩,⟨(R Z1205 u22 22),(R Z5390 u22 22),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2541,(R (R Z6844 u46 46) u110 110),Z2541,Z2541⟩,⟨Z3519,(R (R Z7761 u44 44) u118 118),Z3519,Z3519⟩⟩,⟨⟨Z472,Z4837,Z472,Z472⟩,⟨(R Z1494 u94 94),(R Z5705 u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 Z2824 63),(R (R (R Z7091 u46 46) u88 88) u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3759⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z4987 u76 76),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u102 Z1905 102),(R (R Z6178 u82 82) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3057 127),(R (R Z7278 u44 44) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4356,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1016,Z5218,Z1016,Z1016⟩,⟨(R Z2318 u46 46),Z6745,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3325,(R (R (R Z7563 u46 46) u88 88) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z308 15),(R Z4750 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1324 90),(R Z5412 u22 22),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2597 49),(R (R Z6876 u44 44) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,(R (R (R Z7792 u46 46) u110 110) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z519 15),Z4900,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5852 u124 124),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2880 u40 40),(R (R Z7165 u44 44) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3823⟩,⟨⟨(R u79 Z744 79),(R (R Z5040 u76 76) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2029,(R Z6362 u88 88),Z2029,Z2029⟩,⟨(R u63 Z3127 63),(R (R (R Z7309 u83 83) u88 88) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨Z173,Z4496,Z173,Z173⟩,⟨Z1063,(R Z5296 u124 124),Z1063,Z1063⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6769 u83 83),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3418,(R Z7662 u44 44),Z3418,Z3418⟩⟩,⟨⟨Z356,Z4777,Z356,Z356⟩,⟨Z1370,(R Z5486 u124 124),Z1370,Z1370⟩,⟨Z2686,(R (R Z6930 u83 83) u118 118),Z2686,Z2686⟩,⟨Z3635,(R (R (R (R Z7844 u44 44) u46 46) u110 110) u118 118),Z3635,Z3635⟩⟩,⟨⟨(R Z590 u44 44),(R Z4924 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1762 u100 100),(R Z5962 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2952 113),(R (R (R Z7198 u46 46) u82 82) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3864⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5069,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2110,Z6490,Z2110,Z2110⟩,⟨Z3192,(R (R Z7365 u44 44) u83 83),Z3192,Z3192⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4247 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z5131,Z922,Z922⟩,⟨Z2172,(R Z6622 u118 118),Z2172,Z2172⟩,⟨(R u127 Z3250 127),(R Z7504 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4680,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1177 u83 83) u88 88),(R Z5326 u22 22),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u113 Z2528 113),Z6821,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,(R (R Z7730 u94 94) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z437 65),Z4805,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,Z5643,Z1447,Z1447⟩,⟨Z2755,(R Z7028 u44 44),Z2755,Z2755⟩,Z3704⟩,⟨⟨Z671,(R Z4959 u76 76),Z671,Z671⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z6098,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u90 Z3011 90),(R Z7248 u82 82),(R u90 Z3011 90),(R u90 Z3011 90)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4298 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,(R Z5201 u22 22),Z980,Z980⟩,⟨Z2219,(R Z6717 u88 88),Z2219,Z2219⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7536 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4734 u76 76),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1260 u26 26),(R (R Z5395 u22 22) u124 124),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2545 49),(R Z6851 u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,(R (R Z7765 u46 46) u110 110),Z3536,Z3536⟩⟩,⟨⟨(R u90 Z491 90),Z4878,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1499,Z5823,Z1499,Z1499⟩,⟨(R u127 Z2840 127),(R Z7132 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3763⟩,⟨⟨(R u15 Z727 15),(R Z4998 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R (R Z6218 u46 46) u82 82) u110 110),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z3068 u124 124),(R (R (R Z7285 u44 44) u82 82) u118 118),(R Z3068 u124 124),(R Z3068 u124 124)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4368,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1021 u83 83) u88 88),Z5244,(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨Z2340,(R (R Z6750 u82 82) u88 88),Z2340,Z2340⟩,⟨Z3375,(R Z7634 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z320 15),Z4755,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5416 u22 22),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u113 Z2622 113),(R (R Z6880 u46 46) u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3595,(R (R Z7804 u46 46) u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z550 79),(R Z4904 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5864 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u104 Z2902 104),(R (R Z7169 u46 46) u110 110),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3830⟩,⟨⟨(R u79 Z749 79),(R Z5047 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2064 104),(R (R (R Z6387 u46 46) u88 88) u110 110),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3152 127),(R (R Z7317 u83 83) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4510,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1074,Z5304,Z1074,Z1074⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R Z6777 u83 83) u118 118),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3436,(R Z7679 u44 44),Z3436,Z3436⟩⟩,⟨⟨(R Z377 u40 40),Z4781,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1389 u83 83),(R Z5492 u124 124),(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6956 u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3651,(R (R (R Z7849 u46 46) u110 110) u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z620 15),(R Z4934 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u36 Z1772 36),(R (R Z6015 u46 46) u110 110),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2965,(R (R (R Z7210 u44 44) u82 82) u88 88),Z2965,Z2965⟩,Z3874⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5073 u22 22),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2122,(R (R Z6526 u94 94) u118 118),Z2122,Z2122⟩,⟨(R Z3201 u46 46),(R (R Z7395 u83 83) u118 118),(R Z3201 u46 46),(R Z3201 u46 46)⟩,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4190 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5084 u22 22),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2136,(R (R Z6554 u46 46) u110 110),Z2136,Z2136⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z7408 u88 88),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u1 Z195 1),Z4634,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z5310 u124 124),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u104 Z2498 104),(R (R Z6795 u88 88) u94 94),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3452,(R Z7689 u94 94),Z3452,Z3452⟩⟩,⟨⟨Z390,(R Z4787 u22 22),Z390,Z390⟩,⟨(R u32 Z1399 32),Z5503,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2705 49),Z6979,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3660⟩,⟨⟨Z643,(R (R Z4940 u22 22) u76 76),Z643,Z643⟩,⟨Z1809,(R Z6046 u88 88),Z1809,Z1809⟩,⟨Z2979,(R Z7228 u82 82),Z2979,Z2979⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4264 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,Z5171,Z941,Z941⟩,⟨(R Z2183 u110 110),(R (R (R Z6675 u44 44) u46 46) u110 110),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 Z3257 127),(R (R Z7512 u88 88) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z244,Z4700,Z244,Z244⟩,⟨(R u32 Z1190 32),(R (R Z5350 u22 22) u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u113 Z2533 113),(R (R Z6834 u44 44) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,Z7740,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z449 65),Z4810,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1465,Z5651,Z1465,Z1465⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7036 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3719⟩,⟨⟨(R Z694 u46 46),(R (R Z4964 u76 76) u124 124),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1885,Z6130,Z1885,Z1885⟩,⟨(R u63 Z3024 63),(R Z7256 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4303 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z985,(R (R Z5206 u22 22) u124 124),Z985,Z985⟩,⟨Z2240,Z6730,Z2240,Z2240⟩,⟨(R u127 Z3293 127),(R (R (R Z7553 u46 46) u88 88) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4743 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u90 Z1268 90),(R Z5402 u22 22),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2550 49),(R (R Z6859 u46 46) u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3555,(R Z7782 u44 44),Z3555,Z3555⟩⟩,⟨⟨(R u90 Z504 90),Z4886,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5829,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u127 Z2850 127),Z7142,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3774⟩,⟨⟨(R u15 Z734 15),(R Z5030 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1989,(R (R (R Z6279 u46 46) u83 83) u110 110),Z1989,Z1989⟩,⟨(R Z3094 u44 44),(R (R Z7290 u82 82) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4048⟩⟩,⟨⟨⟨Z146,Z4456,Z146,Z146⟩,⟨(R Z1046 u22 22),Z5287,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2345 u110 110),(R (R Z6759 u44 44) u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3394,(R Z7647 u44 44),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z340 79),(R Z4766 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1349,(R Z5441 u124 124),Z1349,Z1349⟩,⟨Z2647,(R Z6896 u44 44),Z2647,Z2647⟩,⟨Z3615,(R Z7834 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R Z562 u76 76),(R Z4913 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5879,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2927 49),(R (R (R Z7183 u44 44) u82 82) u83 83),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3848⟩,⟨⟨(R u79 Z757 79),(R Z5055 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6410,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z3164 127),(R (R (R (R Z7349 u46 46) u83 83) u94 94) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4114 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4206,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5094,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2156,(R Z6563 u118 118),Z2156,Z2156⟩,⟨(R u63 Z3237 63),(R (R Z7464 u46 46) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4648,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1130,(R Z5315 u22 22),Z1130,Z1130⟩,⟨(R u49 Z2513 49),(R (R (R Z6802 u46 46) u88 88) u110 110),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3460,(R Z7696 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z400 u88 88),(R Z4794 u22 22),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1404,(R Z5508 u124 124),Z1404,Z1404⟩,⟨(R u49 Z2719 49),(R Z6996 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3670⟩,⟨⟨(R u79 Z648 79),(R (R Z4948 u22 22) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1814 u100 100),Z6063,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2991 u26 26),(R (R (R Z7234 u46 46) u82 82) u110 110),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4284 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z972,(R Z5190 u124 124),Z972,Z972⟩,⟨(R Z2188 u110 110),(R (R (R Z6694 u46 46) u110 110) u118 118),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 Z3263 127),(R Z7522 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4716 u124 124),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u32 Z1200 32),(R Z5360 u22 22),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u113 Z2537 113),Z6839,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,(R (R Z7755 u46 46) u110 110),Z3505,Z3505⟩⟩,⟨⟨Z459,Z4832,Z459,Z459⟩,⟨Z1490,(R Z5691 u124 124),Z1490,Z1490⟩,⟨(R u63 Z2814 63),(R (R Z7054 u83 83) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3739⟩,⟨⟨Z708,(R Z4984 u76 76),Z708,Z708⟩,⟨(R Z1896 u38 38),(R Z6162 u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3036 63),(R (R Z7263 u82 82) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3998⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4310 u22 22),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z989,Z5214,Z989,Z989⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6742,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3320,(R (R Z7560 u44 44) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u102 Z293 102),(R Z4747 u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1287,(R Z5407 u22 22),Z1287,Z1287⟩,⟨(R u113 Z2575 113),Z6873,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3561,(R (R Z7789 u44 44) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z513 15),(R Z4892 u124 124),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 Z1617 32),(R Z5837 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2860,(R (R Z7159 u46 46) u110 110),Z2860,Z2860⟩,Z3814⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5034 u76 76) u124 124),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u104 Z2004 104),(R Z6354 u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3124,(R (R Z7296 u83 83) u94 94),Z3124,Z3124⟩,(R Z4069 u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4468,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1053,Z5291,Z1053,Z1053⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6765 u83 83) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3412,(R Z7655 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z346 79),Z4771,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1362 u31 31),Z5481,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u36 Z2667 36),(R (R (R Z6913 u46 46) u82 82) u110 110),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3619,(R (R (R Z7838 u46 46) u110 110) u118 118),Z3619,Z3619⟩⟩,⟨⟨(R Z587 u44 44),(R Z4920 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u36 Z1726 36),Z5943,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2943 113),(R (R Z7187 u82 82) u83 83),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3860⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5061,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2104,Z6458,Z2104,Z2104⟩,⟨Z3177,(R (R (R Z7358 u46 46) u83 83) u110 110),Z3177,Z3177⟩,(R Z4126 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4242,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u22 22),Z5124,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2166,(R (R Z6614 u46 46) u110 110),Z2166,Z2166⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7498 u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4664,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1154 u31 31),(R Z5323 u22 22),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u113 Z2525 113),(R Z6813 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,(R (R (R (R Z7723 u44 44) u46 46) u94 94) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u1 Z423 1),(R Z4798 u22 22),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1414,Z5631,Z1414,Z1414⟩,⟨(R u113 Z2744 113),Z7008,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3686⟩,⟨⟨(R u79 Z659 79),(R Z4953 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1828 36),(R (R Z6087 u46 46) u110 110),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z3008,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3008,Z3008⟩,(R Z3966 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4292 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R Z5195 u22 22),Z976,Z976⟩,⟨(R Z2214 u44 44),(R (R Z6699 u46 46) u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7530 u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u102 Z277 102),Z4728,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1235,(R Z5392 u22 22),Z1235,Z1235⟩,⟨(R u49 Z2542 49),(R Z6846 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3521,(R Z7762 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R Z480 u26 26),Z4846,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1495 u94 94),Z5706,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2826 63),(R (R Z7114 u46 46) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3760⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z4988 u76 76),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R u102 Z1906 102),(R (R Z6190 u82 82) u94 94),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3061 127),(R (R (R Z7279 u46 46) u82 82) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4360,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u88 88),Z5219,(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨(R Z2319 u46 46),(R Z6746 u118 118),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3326,(R Z7565 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z309 15),Z4751,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1330 90),(R (R Z5413 u22 22) u124 124),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2598 49),(R Z6877 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3579,(R (R Z7793 u46 46) u110 110),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z524 15),(R Z4901 u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5853,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R Z2883 u40 40),(R Z7166 u44 44),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3826⟩,⟨⟨(R u79 Z745 79),(R Z5044 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6366 u88 88),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z3128 63),(R (R Z7310 u83 83) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨Z179,Z4500,Z179,Z179⟩,⟨Z1070,Z5297,Z1070,Z1070⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6774 u44 44) u83 83),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3432,(R (R Z7663 u46 46) u110 110),Z3432,Z3432⟩⟩,⟨⟨Z365,Z4778,Z365,Z365⟩,⟨Z1371,Z5488,Z1371,Z1371⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6949 u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3639,(R (R (R Z7845 u44 44) u46 46) u110 110),Z3639,Z3639⟩⟩,⟨⟨(R Z591 u44 44),(R Z4925 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1765,(R Z5974 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2955 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3866⟩,⟨⟨(R u15 Z765 15),Z5070,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2112,(R Z6494 u94 94),Z2112,Z2112⟩,⟨Z3195,(R (R Z7368 u83 83) u118 118),Z3195,Z3195⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4250,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z5134,Z935,Z935⟩,⟨Z2176,(R (R Z6658 u46 46) u110 110),Z2176,Z2176⟩,⟨(R u127 Z3252 127),(R (R Z7507 u44 44) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4684,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),(R Z5340 u22 22),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2529 113),(R Z6824 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,Z7733,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z440 65),Z4806,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R Z5645 u124 124),Z1452,Z1452⟩,⟨Z2764,(R (R Z7029 u44 44) u118 118),Z2764,Z2764⟩,Z3706⟩,⟨⟨Z677,(R Z4960 u76 76),Z677,Z677⟩,⟨(R (R u36 Z1841 36) u40 40),Z6110,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R Z3012 u124 124),(R (R Z7252 u44 44) u82 82),(R Z3012 u124 124),(R Z3012 u124 124)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4299 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z981,(R Z5202 u22 22),Z981,Z981⟩,⟨Z2223,Z6719,Z2223,Z2223⟩,⟨(R u63 Z3272 63),(R Z7538 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z284,(R (R Z4735 u22 22) u76 76),Z284,Z284⟩,⟨(R u90 Z1262 90),(R Z5396 u22 22),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2546 49),(R (R Z6852 u46 46) u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3542,(R Z7766 u118 118),Z3542,Z3542⟩⟩,⟨⟨Z492,Z4879,Z492,Z492⟩,⟨(R u32 Z1503 32),Z5824,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u127 Z2841 127),(R (R Z7133 u46 46) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3764⟩,⟨⟨(R u15 Z728 15),(R Z4999 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1957 102),(R (R (R Z6219 u46 46) u82 82) u110 110),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3073,(R (R Z7286 u44 44) u82 82),Z3073,Z3073⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4440,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5245 u124 124),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2341,(R Z6752 u82 82),Z2341,Z2341⟩,⟨Z3376,(R (R Z7638 u44 44) u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z328 79),Z4756,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z5417 u22 22) u124 124),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u113 Z2623 113),(R Z6881 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3596,(R (R (R Z7808 u44 44) u46 46) u110 110),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4905 u22 22) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5868 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R (R Z7174 u82 82) u83 83) u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3831⟩,⟨⟨(R u79 Z750 79),(R (R Z5049 u76 76) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2065 104),(R (R (R Z6388 u46 46) u88 88) u110 110),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3153 127),(R (R Z7319 u83 83) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4512,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1075,(R Z5305 u124 124),Z1075,Z1075⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6779 u88 88),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3437,(R (R Z7680 u44 44) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R Z378 u40 40),(R Z4782 u124 124),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1390,Z5495,Z1390,Z1390⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6958 u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3652,(R (R Z7850 u46 46) u110 110),Z3652,Z3652⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4935 u76 76) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1783,Z6026,Z1783,Z1783⟩,⟨Z2966,(R (R (R (R Z7211 u46 46) u82 82) u88 88) u110 110),Z2966,Z2966⟩,Z3875⟩,⟨⟨(R u79 Z786 79),(R Z5075 u22 22),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2130,(R Z6530 u94 94),Z2130,Z2130⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7397 u83 83) u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩,Z4176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4191 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5085 u22 22),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2144,(R (R Z6555 u46 46) u110 110),Z2144,Z2144⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),(R Z7412 u94 94),(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨(R u1 Z200 1),Z4636,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5311,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R Z2503 u110 110),(R Z6796 u88 88),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3455,(R (R Z7692 u44 44) u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u104 Z392 104),(R Z4791 u22 22),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u32 Z1400 32),(R Z5504 u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2706 49),(R Z6980 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3661⟩,⟨⟨(R u79 Z645 79),(R (R Z4944 u22 22) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1811,Z6050,Z1811,Z1811⟩,⟨(R Z2988 u26 26),(R Z7229 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4266 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z5176 u124 124),Z943,Z943⟩,⟨(R Z2184 u110 110),(R (R (R Z6676 u44 44) u46 46) u110 110),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u127 Z3259 127),(R (R (R Z7517 u44 44) u88 88) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z247,(R Z4704 u124 124),Z247,Z247⟩,⟨(R u32 Z1191 32),(R Z5351 u22 22),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u113 Z2534 113),(R (R (R Z6835 u46 46) u94 94) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,(R Z7743 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z450 65),(R Z4811 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1468 u31 31),(R Z5652 u124 124),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7039 u82 82) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3722⟩,⟨⟨(R Z695 u46 46),(R Z4965 u76 76),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1892 u38 38),Z6134,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3025 63),(R Z7257 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z3986 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4304 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,(R Z5207 u22 22),Z986,Z986⟩,⟨Z2241,(R Z6731 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3298 127),(R (R (R (R Z7557 u44 44) u46 46) u88 88) u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z290,(R Z4744 u76 76),Z290,Z290⟩,⟨Z1273,(R Z5404 u22 22),Z1273,Z1273⟩,⟨(R u49 Z2551 49),(R Z6869 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3557,(R (R Z7783 u46 46) u110 110),Z3557,Z3557⟩⟩,⟨⟨(R u90 Z505 90),Z4888,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5830 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2852 127),(R Z7143 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3794⟩,⟨⟨(R u15 Z735 15),(R Z5031 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1998 u40 40),(R (R (R Z6280 u46 46) u83 83) u110 110),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z3095 u44 44),(R Z7291 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨Z152,Z4458,Z152,Z152⟩,⟨(R Z1048 u22 22),Z5288,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2347,(R (R (R Z6760 u46 46) u82 82) u110 110),Z2347,Z2347⟩,⟨Z3395,(R (R Z7648 u46 46) u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z341 79),Z4767,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1355,Z5446,Z1355,Z1355⟩,⟨(R u36 Z2664 36),(R (R Z6897 u46 46) u110 110),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3616,(R (R Z7835 u44 44) u118 118),Z3616,Z3616⟩⟩,⟨⟨Z573,(R Z4917 u76 76),Z573,Z573⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5899 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2930 49),(R (R (R (R Z7184 u46 46) u82 82) u83 83) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3854⟩,⟨⟨Z758,(R (R Z5056 u76 76) u124 124),Z758,Z758⟩,⟨Z2083,(R (R Z6434 u46 46) u110 110),Z2083,Z2083⟩,⟨(R u127 Z3165 127),(R (R Z7350 u83 83) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4222,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5099,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6566,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u63 Z3238 63),(R (R Z7490 u88 88) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z212 1),Z4652,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1141,(R Z5319 u22 22),Z1141,Z1141⟩,⟨(R u49 Z2514 49),(R Z6803 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,(R (R Z7700 u44 44) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u1 Z414 1),(R Z4795 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1411 32),Z5625,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2738 113),(R Z6999 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3680⟩,⟨⟨(R u79 Z656 79),(R (R Z4949 u22 22) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1815 u100 100),Z6070,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2997,(R Z7235 u82 82),Z2997,Z2997⟩,(R Z3898 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4286 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,Z5191,Z973,Z973⟩,⟨Z2189,(R (R (R Z6695 u46 46) u110 110) u118 118),Z2189,Z2189⟩,⟨(R u63 Z3265 63),(R (R Z7526 u44 44) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4720,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1201,(R (R Z5361 u22 22) u124 124),Z1201,Z1201⟩,⟨(R u113 Z2538 113),Z6842,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3510,(R (R (R Z7759 u44 44) u46 46) u110 110),Z3510,Z3510⟩⟩,⟨⟨Z460,Z4835,Z460,Z460⟩,⟨Z1491,Z5692,Z1491,Z1491⟩,⟨(R u63 Z2815 63),(R Z7085 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩,⟨⟨(R Z718 u94 94),(R Z4985 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u102 Z1899 102),Z6166,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z3037 63),(R (R Z7267 u44 44) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4020⟩⟩,⟨⟨⟨Z88,Z4344,Z88,Z88⟩,⟨Z990,Z5215,Z990,Z990⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6743 u44 44),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3321,(R (R (R Z7561 u46 46) u88 88) u110 110),Z3321,Z3321⟩⟩,⟨⟨Z294,(R Z4748 u76 76),Z294,Z294⟩,⟨(R u90 Z1317 90),(R Z5408 u22 22),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R Z6874 u44 44) u46 46) u110 110),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3572,(R Z7790 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z517 15),Z4898,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 Z1620 32),Z5849,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2872,(R (R (R Z7163 u44 44) u46 46) u110 110),Z2872,Z2872⟩,Z3816⟩,⟨⟨(R u79 Z742 79),(R Z5035 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2009 104),(R (R Z6358 u88 88) u94 94),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3125 63),(R (R Z7307 u83 83) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4071 u76 76)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4484,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1057,Z5294,Z1057,Z1057⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6767 u83 83),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3415,(R (R Z7656 u46 46) u110 110),Z3415,Z3415⟩⟩,⟨⟨Z349,Z4772,Z349,Z349⟩,⟨(R Z1364 u31 31),Z5484,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2669,(R Z6922 u83 83),Z2669,Z2669⟩,⟨Z3620,(R (R Z7839 u46 46) u110 110),Z3620,Z3620⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4921 u22 22) u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1737 u38 38),Z5954,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2946 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3861⟩,⟨⟨(R u15 Z762 15),Z5065,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2107,Z6470,Z2107,Z2107⟩,⟨Z3182,(R (R Z7360 u83 83) u118 118),Z3182,Z3182⟩,(R Z4128 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4245 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z888 u26 26),(R Z5125 u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2170,(R (R Z6615 u46 46) u110 110),Z2170,Z2170⟩,⟨(R u127 Z3248 127),(R (R Z7501 u88 88) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4672,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1171,(R Z5324 u22 22),Z1171,Z1171⟩,⟨(R u113 Z2526 113),(R Z6818 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,(R (R Z7724 u44 44) u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u1 Z426 1),Z4800,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1422 90),(R Z5636 u124 124),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2745 113),(R (R Z7012 u46 46) u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3688⟩,⟨⟨(R u79 Z660 79),(R Z4954 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1834 36),(R (R Z6088 u46 46) u110 110),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u90 Z3009 90),(R (R (R (R Z7244 u46 46) u82 82) u94 94) u110 110),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3970⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4294 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z977,(R Z5196 u22 22),Z977,Z977⟩,⟨Z2217,Z6713,Z2217,Z2217⟩,⟨(R u63 Z3269 63),(R (R Z7534 u44 44) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z281,(R Z4732 u124 124),Z281,Z281⟩,⟨(R Z1256 u26 26),(R Z5393 u22 22),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2543 49),Z6847,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3522,(R (R Z7763 u46 46) u110 110),Z3522,Z3522⟩⟩,⟨⟨(R Z483 u26 26),Z4848,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1496 u94 94),(R Z5707 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 Z2834 127),(R Z7127 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3761⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R (R Z4989 u76 76) u124 124),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1923,(R Z6195 u82 82),Z1923,Z1923⟩,⟨(R u127 Z3062 127),(R (R (R (R Z7283 u44 44) u46 46) u82 82) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4362 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1018 u82 82) u83 83) u88 88),(R Z5220 u124 124),(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨Z2338,Z6747,Z2338,Z2338⟩,⟨Z3357,(R (R Z7566 u88 88) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z315 15),(R Z4752 u22 22),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5414 u22 22),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u49 Z2610 49),(R (R Z6878 u46 46) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,(R Z7794 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z530 15),Z4902,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z5860 u124 124),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R Z2884 u40 40),(R (R Z7167 u46 46) u110 110),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3828⟩,⟨⟨(R u79 Z747 79),(R (R Z5045 u76 76) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6378 u88 88),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z3140 63),(R (R (R Z7315 u44 44) u83 83) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4504,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1071,Z5300,Z1071,Z1071⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6775 u46 46) u83 83) u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3433,(R (R Z7674 u46 46) u110 110),Z3433,Z3433⟩⟩,⟨⟨(R Z375 u40 40),Z4779,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1383,Z5490,Z1383,Z1383⟩,⟨(R Z2695 u124 124),(R (R Z6954 u44 44) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3641,(R Z7847 u44 44),Z3641,Z3641⟩⟩,⟨⟨Z618,(R Z4929 u76 76),Z618,Z618⟩,⟨(R u36 Z1770 36),Z5982,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2958 113),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3868⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5071 u124 124),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2115,(R (R (R Z6518 u46 46) u94 94) u110 110),Z2115,Z2115⟩,⟨(R Z3198 u46 46),(R (R (R Z7373 u46 46) u83 83) u110 110),(R Z3198 u46 46),(R Z3198 u46 46)⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4254 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z938,Z5135,Z938,Z938⟩,⟨Z2177,(R (R Z6659 u46 46) u110 110),Z2177,Z2177⟩,⟨(R u127 Z3253 127),(R (R (R Z7508 u46 46) u88 88) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4688 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1180 u83 83) u88 88),(R Z5345 u22 22),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨(R u113 Z2530 113),(R (R Z6825 u46 46) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R Z7736 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z441 65),Z4807,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1454,Z5647,Z1454,Z1454⟩,⟨(R Z2775 u22 22),(R Z7030 u44 44),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3708⟩,⟨⟨Z683,(R Z4961 u76 76),Z683,Z683⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6114 u88 88),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z3018,(R (R (R Z7253 u46 46) u82 82) u110 110),Z3018,Z3018⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4300 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R Z5203 u22 22),Z982,Z982⟩,⟨Z2236,Z6721,Z2236,Z2236⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7541 u44 44) u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4736 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u90 Z1264 90),(R Z5399 u22 22),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2547 49),(R Z6854 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3545,Z7767,Z3545,Z3545⟩⟩,⟨⟨(R u90 Z495 90),(R Z4881 u124 124),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u32 Z1504 32),Z5825,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u127 Z2846 127),Z7134,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩,⟨⟨(R u15 Z730 15),(R (R Z5000 u76 76) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R (R Z6220 u46 46) u82 82) u110 110),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3080,(R (R (R Z7287 u46 46) u82 82) u110 110),Z3080,Z3080⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4444,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,Z5255,Z1023,Z1023⟩,⟨(R Z2342 u110 110),(R (R Z6753 u82 82) u94 94),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3378,(R (R (R Z7639 u46 46) u94 94) u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z331 79),Z4760,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5436,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u113 Z2632 113),Z6882,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3602,(R (R Z7810 u44 44) u118 118),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z555 79),(R Z4906 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5869 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2912,(R (R Z7176 u82 82) u83 83),Z2912,Z2912⟩,Z3832⟩,⟨⟨(R u79 Z751 79),(R Z5051 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6390 u88 88),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z3154 127),(R (R Z7321 u83 83) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4624,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z5307,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6788 u44 44),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3439,(R (R (R Z7683 u46 46) u110 110) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R Z379 u40 40),Z4783,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R Z1392 u83 83),Z5496,(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6972,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3654,(R (R (R Z7851 u46 46) u110 110) u118 118),Z3654,Z3654⟩⟩,⟨⟨(R u15 Z622 15),(R Z4936 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1785,Z6030,Z1785,Z1785⟩,⟨Z2968,(R (R Z7212 u82 82) u88 88),Z2968,Z2968⟩,Z3876⟩,⟨⟨(R u79 Z788 79),(R Z5080 u22 22),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2133,Z6539,Z2133,Z2133⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7400 u88 88) u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩,(R Z4184 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4194,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5086 u22 22) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2145,(R (R Z6556 u46 46) u110 110),Z2145,Z2145⟩,⟨(R u63 Z3233 63),(R Z7423 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4640,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),(R Z5312 u124 124),(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1128 u82 82) u88 88) u94 94) u118 118)⟩,⟨(R u49 Z2510 49),(R Z6797 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3456,(R (R (R Z7693 u46 46) u94 94) u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u104 Z394 104),(R Z4792 u22 22),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u32 Z1401 32),(R Z5506 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2707 49),(R (R Z6987 u44 44) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3665⟩,⟨⟨(R u79 Z646 79),(R (R Z4945 u22 22) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1812 u100 100),Z6054,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2989 u26 26),(R Z7230 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4268 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z5177,Z970,Z970⟩,⟨Z2186,(R (R Z6683 u44 44) u118 118),Z2186,Z2186⟩,⟨(R u127 Z3260 127),(R (R (R (R Z7518 u46 46) u88 88) u94 94) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z258,Z4708,Z258,Z258⟩,⟨Z1192,(R Z5355 u22 22),Z1192,Z1192⟩,⟨(R u113 Z2535 113),(R Z6836 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3501,(R (R Z7744 u46 46) u110 110),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z452 65),Z4812,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1470 u31 31),Z5686,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2806,(R (R Z7048 u44 44) u82 82),Z2806,Z2806⟩,Z3733⟩,⟨⟨(R Z697 u46 46),(R Z4979 u76 76),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1893 u38 38),Z6146,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3031 63),(R (R Z7260 u44 44) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z3988 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4306 u22 22) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z987,Z5209,Z987,Z987⟩,⟨Z2269,Z6738,Z2269,Z2269⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7558 u44 44) u88 88),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4745 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1274,(R Z5405 u22 22),Z1274,Z1274⟩,⟨(R u113 Z2569 113),(R (R Z6870 u46 46) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3559,(R (R (R Z7787 u44 44) u46 46) u110 110),Z3559,Z3559⟩⟩,⟨⟨(R Z507 u76 76),Z4890,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5832,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2855,(R (R Z7148 u46 46) u110 110),Z2855,Z2855⟩,Z3810⟩,⟨⟨(R u15 Z737 15),(R Z5032 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2001 u40 40),Z6310,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3096 u44 44),(R (R Z7292 u82 82) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4058 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4460,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1051,Z5289,Z1051,Z1051⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6761 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3397,Z7649,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z343 79),(R Z4768 u22 22),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1356,Z5451,Z1356,Z1356⟩,⟨Z2665,(R (R Z6903 u82 82) u88 88),Z2665,Z2665⟩,⟨Z3617,(R Z7836 u44 44),Z3617,Z3617⟩⟩,⟨⟨Z579,(R Z4918 u76 76),Z579,Z579⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5907,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2932 49),(R (R Z7185 u82 82) u83 83),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3858⟩,⟨⟨(R u15 Z759 15),(R Z5057 u22 22),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2084,(R Z6451 u94 94),Z2084,Z2084⟩,⟨(R u127 Z3166 127),(R Z7354 u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4230,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5100 u124 124),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2164,(R (R Z6587 u46 46) u110 110),Z2164,Z2164⟩,⟨(R u63 Z3239 63),(R Z7491 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4656,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1142,(R Z5320 u22 22),Z1142,Z1142⟩,⟨(R u49 Z2518 49),(R (R Z6804 u88 88) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3463,(R (R (R Z7701 u46 46) u94 94) u110 110),Z3463,Z3463⟩⟩,⟨⟨(R u1 Z415 1),(R Z4796 u22 22),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1412 32),Z5628,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2739 113),(R Z7004 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3683⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4950 u22 22) u76 76) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1821 36),Z6078,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u90 Z2998 90),(R (R Z7236 u82 82) u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3946⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4288 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,(R Z5192 u124 124),Z974,Z974⟩,⟨(R Z2211 u44 44),(R (R (R Z6696 u46 46) u110 110) u118 118),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3266 63),(R (R (R Z7527 u46 46) u88 88) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4722 u124 124),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u32 Z1202 32),(R Z5362 u22 22),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u113 Z2540 113),(R Z6843 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3517,(R Z7760 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z470,(R Z4836 u124 124),Z470,Z470⟩,⟨Z1493,Z5704,Z1493,Z1493⟩,⟨(R u63 Z2823 63),(R (R Z7090 u44 44) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3758⟩,⟨⟨(R Z719 u110 110),(R Z4986 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u102 Z1900 102),(R Z6174 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z3056 127),(R (R (R Z7268 u46 46) u82 82) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4354,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z993,Z5216,Z993,Z993⟩,⟨Z2295,(R (R Z6744 u46 46) u110 110),Z2295,Z2295⟩,⟨Z3324,(R (R (R (R Z7562 u46 46) u88 88) u110 110) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z300,(R (R Z4749 u76 76) u124 124),Z300,Z300⟩,⟨(R u90 Z1318 90),(R Z5409 u22 22),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2594,(R Z6875 u44 44),Z2594,Z2594⟩,⟨Z3575,(R (R Z7791 u46 46) u110 110),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z518 15),(R Z4899 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5851,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2874,(R Z7164 u44 44),Z2874,Z2874⟩,Z3817⟩,⟨⟨(R u79 Z743 79),(R Z5039 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2010 104),(R (R Z6359 u88 88) u94 94),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3126 63),(R (R Z7308 u83 83) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨Z162,Z4488,Z162,Z162⟩,⟨Z1058,Z5295,Z1058,Z1058⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6768 u83 83) u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3417,(R Z7658 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z353,Z4776,Z353,Z353⟩,⟨(R Z1366 u31 31),Z5485,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2680,(R (R (R Z6928 u46 46) u83 83) u110 110),Z2680,Z2680⟩,⟨Z3632,(R (R (R Z7843 u44 44) u46 46) u110 110),Z3632,Z3632⟩⟩,⟨⟨(R Z589 u44 44),(R Z4922 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u102 Z1755 102),Z5958,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2947 113),(R (R Z7197 u44 44) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3863⟩,⟨⟨(R u15 Z763 15),Z5066,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2108,Z6482,Z2108,Z2108⟩,⟨Z3186,(R Z7361 u83 83),Z3186,Z3186⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4246 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z5130,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2171,(R (R Z6616 u46 46) u110 110),Z2171,Z2171⟩,⟨(R u127 Z3249 127),(R Z7502 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4676,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1176 u83 83) u88 88),(R (R Z5325 u22 22) u124 124),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨(R u113 Z2527 113),Z6819,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,(R (R (R Z7727 u46 46) u94 94) u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z434 65),Z4801,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z5637,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R Z2750 u118 118),(R (R (R Z7027 u44 44) u46 46) u110 110),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3697⟩,⟨⟨Z669,(R Z4958 u76 76),Z669,Z669⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),(R Z6094 u118 118),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u90 Z3010 90),(R (R Z7245 u82 82) u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R Z3973 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4297 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z978,(R Z5200 u22 22),Z978,Z978⟩,⟨Z2218,(R Z6714 u82 82),Z2218,Z2218⟩,⟨(R u63 Z3270 63),(R (R (R Z7535 u46 46) u88 88) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4733 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1259 u26 26),(R Z5394 u22 22),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2544 49),Z6848,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3524,(R (R (R Z7764 u46 46) u110 110) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R Z484 u26 26),Z4877,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1497 u94 94),Z5817,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 Z2837 127),Z7128,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3762⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z4990 u76 76),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6202 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z3063 127),(R (R Z7284 u44 44) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4364 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1019 u82 82) u83 83) u88 88),Z5221,(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨Z2339,(R (R Z6748 u82 82) u83 83),Z2339,Z2339⟩,⟨Z3372,(R Z7633 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z318 15),Z4753,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R Z5415 u22 22) u124 124),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u113 Z2621 113),(R (R (R Z6879 u46 46) u110 110) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3591,Z7795,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z531 15),(R Z4903 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1659,(R Z5862 u124 124),Z1659,Z1659⟩,⟨(R u104 Z2891 104),(R (R (R Z7168 u46 46) u110 110) u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3829⟩,⟨⟨(R u79 Z748 79),(R Z5046 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R (R Z6386 u46 46) u88 88) u110 110),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z3151 127),(R (R (R (R Z7316 u46 46) u83 83) u88 88) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4508 u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1072,Z5302,Z1072,Z1072⟩,⟨Z2454,(R Z6776 u83 83),Z2454,Z2454⟩,⟨Z3434,(R (R (R Z7678 u44 44) u46 46) u110 110),Z3434,Z3434⟩⟩,⟨⟨(R Z376 u40 40),Z4780,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R Z1388 u83 83),Z5491,(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨(R Z2696 u100 100),(R (R (R Z6955 u46 46) u88 88) u110 110),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3645,(R (R Z7848 u44 44) u118 118),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z619 15),(R Z4933 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u36 Z1771 36),Z6006,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2961,(R (R Z7205 u82 82) u88 88),Z2961,Z2961⟩,Z3873⟩,⟨⟨(R u15 Z767 15),Z5072,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2121,(R (R (R Z6519 u46 46) u94 94) u110 110),Z2121,Z2121⟩,⟨(R Z3200 u46 46),(R (R Z7389 u44 44) u83 83),(R Z3200 u46 46),(R Z3200 u46 46)⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4256 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z939,(R Z5136 u124 124),Z939,Z939⟩,⟨Z2178,Z6670,Z2178,Z2178⟩,⟨(R u127 Z3254 127),(R Z7509 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4692,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1187 32),(R Z5348 u22 22),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u113 Z2531 113),Z6826,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R (R Z7737 u46 46) u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z446 65),Z4808,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1457,(R Z5648 u124 124),Z1457,Z1457⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7031 u46 46) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3716⟩,⟨⟨Z688,(R Z4962 u76 76),Z688,Z688⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z6122,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u63 Z3019 63),(R Z7254 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4301 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z983,(R Z5204 u22 22),Z983,Z983⟩,⟨Z2237,(R Z6726 u44 44),Z2237,Z2237⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R (R Z7542 u46 46) u88 88) u110 110),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z287,(R Z4738 u76 76),Z287,Z287⟩,⟨(R u90 Z1265 90),(R Z5400 u22 22),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2548 49),Z6855,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3546,(R Z7768 u118 118),Z3546,Z3546⟩⟩,⟨⟨(R u90 Z502 90),Z4882,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1510,Z5827,Z1510,Z1510⟩,⟨(R u127 Z2847 127),(R Z7140 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3769⟩,⟨⟨(R u15 Z731 15),(R Z5001 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z6226 u82 82) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z3086,(R (R (R (R Z7288 u46 46) u82 82) u110 110) u118 118),Z3086,Z3086⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4450,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R Z1044 u22 22),(R Z5256 u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2343 u110 110),(R Z6754 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3380,(R (R Z7641 u94 94) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z334 79),Z4764,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,Z5439,Z1341,Z1341⟩,⟨(R u113 Z2634 113),(R Z6883 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3613,(R (R Z7814 u46 46) u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z556 79),(R Z4908 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5871 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2920 49),(R (R (R Z7177 u82 82) u83 83) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3842⟩,⟨⟨(R u79 Z752 79),(R (R Z5052 u76 76) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6398 u88 88),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z3162 127),(R (R Z7332 u83 83) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4628,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),(R Z5308 u124 124),(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118),(R (R (R (R Z1124 u82 82) u88 88) u94 94) u118 118)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6793 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3446,(R (R Z7684 u46 46) u110 110),Z3446,Z3446⟩⟩,⟨⟨(R u104 Z383 104),(R Z4784 u22 22),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1393 u83 83),(R Z5497 u124 124),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2700,(R Z6977 u44 44),Z2700,Z2700⟩,⟨Z3656,(R Z7852 u118 118),Z3656,Z3656⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4937 u22 22) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1791,(R Z6034 u82 82),Z1791,Z1791⟩,⟨Z2976,(R (R Z7214 u82 82) u88 88),Z2976,Z2976⟩,Z3879⟩,⟨⟨(R u79 Z793 79),(R Z5081 u22 22),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2134,Z6546,Z2134,Z2134⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z7401 u88 88),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩,Z4186⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26964 ok26964)
