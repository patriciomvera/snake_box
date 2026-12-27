import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s36364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 891813885987192868) (lf 57349)) (node (lf 1368103) (lf 131951059927056) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093634) (lf 13826064462) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 909834883244310596) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3178841) (lf 9003001991155533185062) (lf 9597722763)) (node (lf 1974447) (lf 1135043453861691416) (lf 1974447) (lf 1974447)) (node (lf 120960037978252) (lf 12818645087) (lf 120960037978252) (lf 120960037978252)) (node (lf 16846332147) (lf 1099000919389798492) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 1080953530431176720) (lf 7453367412465659838520) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1135012667535654956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415315) (lf 76972794044428) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410180837560) (lf 1098981670956531720) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 85837127663781805736280076) (lf 1638563) (lf 8117540285406610391122) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 113255335444532) (lf 139100906021021) (lf 139100906021021)) (node (lf 12839492372788972978204) (lf 882810541734133802) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8658034753) (lf 8117396131735627300876) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1204363) (lf 3359035) (lf 972885277557686308) (lf 1204363)) (node (lf 1507494) (lf 360472) (lf 1507494) (lf 1507494)) (node (lf 58829174300683) (lf 963882476215369804) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943787) (lf 1099000917779185732) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000834017446539126980612) (lf 3195235) (lf 7748479281151949111338) (lf 81000834017446539126980612)) (node (lf 102816619585683) (lf 900822190524940316) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583948817) (lf 107758515421192) (lf 7583948817) (lf 7583948817)) (node (lf 112434676557187077582258228) (lf 76972793364488) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10182981059645553131524) (lf 10940022812) (lf 990893080071340088) (lf 10182981059645553131524)) (node (lf 16711622839) (lf 14630469676) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865689) (lf 122608163455012) (lf 66526426865689) (lf 66526426865689)) (node (lf 9298289549712696230074) (lf 118754235842568) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 14362894422) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 9150449851752004452406) (lf 1581121) (lf 1581121)) (node (lf 1827035) (lf 860288695843356722) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 891789699013197836) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 990910671452045348) (lf 4630814725)) (node (lf 1053944579064422562) (lf 864791188308672536) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634058124478226456770) (lf 119860592590926) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429734147099646853164) (lf 972888583004946506) (lf 13429734147099646853164) (lf 13429734147099646853164))) (node (node (lf 918820095555379332) (lf 3482023) (lf 9002983978956046925866) (lf 918820095555379332)) (node (lf 3557187621) (lf 138548935098396) (lf 3557187621) (lf 3557187621)) (node (lf 102158438020456222074355730) (lf 12818645000) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 801731996492808200) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797321) (lf 131952334995500) (lf 8117540273311982485564) (lf 2214797321)) (node (lf 102816351084699) (lf 112161863598126) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398212635) (lf 120959097602084) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975708) (lf 76972793561100) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564827) (lf 702640712344371216) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 1135017069743407162) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 122607492726834) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 801731996492808228) (lf 3490065) (lf 3490065)))) (node (node (node (lf 891803995751956615) (lf 3211601) (lf 7969822193439333613606) (lf 891803995751956615)) (node (lf 11142112669538808283150) (lf 963882476215304216) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5167947789) (lf 136354072559706) (lf 5167947789) (lf 5167947789)) (node (lf 16040714415) (lf 122609640210514) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 3539325) (lf 909824988243640370) (lf 13892968591)) (node (lf 30239992635415) (lf 100061195714604) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852433491) (lf 882782499154460684) (lf 7852433491) (lf 7852433491)) (node (lf 66527500640313) (lf 846777889042399240) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361547) (lf 12215148598) (lf 9003002007648207601732) (lf 10537361547)) (node (lf 68723570860077) (lf 1135009369000722484) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029675162) (lf 1004410480183771174) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 7969759128750899150860) (lf 2105535) (lf 2105535))) (node (node (lf 105563922071696) (lf 13422952464) (lf 105563922071696) (lf 105563922071696)) (node (lf 8412634141899923931268) (lf 9150503900445091135552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827429) (lf 1098979471933562936) (lf 827429) (lf 827429)) (node (lf 3178789) (lf 909820588183601188) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548869) (lf 3162419) (lf 990893079265738788) (lf 548869)) (node (lf 56628540137479) (lf 85764859985944) (lf 56628540137479) (lf 56628540137479)) (node (lf 8486466157489704943750) (lf 131954818023508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 1004418178778546244) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476787339) (lf 3440987) (lf 9002812842170206535722) (lf 11476787339)) (node (lf 1974417) (lf 109961632120860) (lf 1974417) (lf 1974417)) (node (lf 5302214671) (lf 12818087944) (lf 5302214671) (lf 5302214671)) (node (lf 16577880243) (lf 76968229961736) (lf 16577880243) (lf 16577880243))) (node (node (lf 945853788618670227) (lf 13086588952) (lf 882806689014251576) (lf 945853788618670227)) (node (lf 66524279136309) (lf 136352864600108) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 1099000914021089292) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332411) (lf 1098986069003108360) (lf 8255332411) (lf 8255332411))) (node (node (lf 103914654638221) (lf 13691805772) (lf 1098993765584797778) (lf 103914654638221)) (node (lf 1135012671898730652) (lf 119852807913524) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 139103053766813) (lf 909832139498405930) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050817) (lf 7453331359479384997900) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597587) (lf 3506491) (lf 945864778902454308) (lf 1597587)) (node (lf 58827026571307) (lf 11677319192) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291179273090748661770) (lf 1135019264605585484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1126030764498567338) (lf 945864786217418822) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 86321394720907) (lf 3178857) (lf 9002857878166480322602) (lf 86321394720907)) (node (lf 837769598262853778) (lf 109961632448540) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1513271052682756112) (lf 122608834625544) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 139104933028083) (lf 97859890610184) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838675991) (lf 10939170860) (lf 7748515319844572790844) (lf 5838675991)) (node (lf 33539064487979) (lf 1135039055815114796) (lf 33539064487979) (lf 33539064487979)) (node (lf 1549304248486494232) (lf 108864469516324) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 8658067549) (lf 134148204068872) (lf 8658067549) (lf 8658067549))) (node (node (lf 778267) (lf 16107462768) (lf 778267) (lf 778267)) (node (lf 11806492703664705601568) (lf 927841584434233398) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876645) (lf 882803389875388466) (lf 876645) (lf 876645)) (node (lf 3457287) (lf 909804097522712588) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 1098999263142838308) (lf 1006706695)) (node (lf 33538124898341) (lf 102260219002904) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634058124478159274122) (lf 14362001492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 1004423676739420234) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 3342709) (lf 6936804531906789441586) (lf 5301739535)) (node (lf 4094107701) (lf 11677319212) (lf 4094107701) (lf 4094107701)) (node (lf 1089990970954113218) (lf 134153237331976) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130743) (lf 846770192460890120) (lf 16712130743) (lf 16712130743))) (node (node (lf 48932092846089) (lf 95662008336430) (lf 9003002003250161090620) (lf 48932092846089)) (node (lf 9224227824150620029098) (lf 131953073193006) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104575551798932480008470554) (lf 6980100132) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1139548161054572732) (lf 6936723446222775697420) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1826967) (lf 864770297587662864) (lf 1826967) (lf 1826967)) (node (lf 1728707) (lf 113262180548666) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 882810542673657912) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 891803990382395428) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188963496369373188) (lf 3342673) (lf 8117414160427787976742) (lf 1188963496369373188)) (node (lf 11745452199) (lf 963883575726948376) (lf 11745452199) (lf 11745452199)) (node (lf 6241755205) (lf 138554572243056) (lf 6241755205) (lf 6241755205)) (node (lf 925807) (lf 990910678095855704) (lf 925807) (lf 925807))) (node (node (lf 1140957193) (lf 3441023) (lf 9002983983354093436978) (lf 1140957193)) (node (lf 101717107957927) (lf 109963645501484) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852466261) (lf 891789698409218060) (lf 7852466261) (lf 7852466261)) (node (lf 113643749955258445145505848) (lf 945857082320945160) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111123) (lf 12483584058) (lf 909835983359918150) (lf 14698111123)) (node (lf 68723839311925) (lf 12885426228) (lf 68723839311925) (lf 68723839311925)) (node (lf 51133398294605) (lf 1004418176765280294) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056383) (lf 6936777489418304241676) (lf 2056383) (lf 2056383))) (node (node (lf 352291) (lf 8043699229632225706000) (lf 352291) (lf 352291)) (node (lf 56630687883271) (lf 1116998268757901376) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443547845) (lf 1004413780195098684) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 1098971775351734308) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 891816085010481188) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 1116978477548142616) (lf 12282355879) (lf 12282355879)) (node (lf 13490503876) (lf 14631370842) (lf 13490503876) (lf 13490503876)) (node (lf 1621361844068098148) (lf 990899682979577924) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 13624500363) (lf 3178845) (lf 7453313361573549899818) (lf 13624500363)) (node (lf 32439284441139) (lf 1134992876326191132) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532684431) (lf 122606686879752) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 828739301008310280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3557007385) (lf 131952334995480) (lf 7969903268128231079992) (lf 3557007385)) (node (lf 35737953542169) (lf 1135019264605519916) (lf 35737953542169) (lf 35737953542169)) (node (lf 8191327264458147414166) (lf 105014769303588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599019) (lf 972888576092618760) (lf 16980599019) (lf 16980599019))) (node (node (lf 846764701413228684) (lf 113255335444515) (lf 1098999263142936668) (lf 846764701413228684)) (node (lf 532543) (lf 14362001460) (lf 532543) (lf 532543)) (node (lf 138553297944732) (lf 972882534281707562) (lf 138553297944732) (lf 138553297944732)) (node (lf 1157563659344281792) (lf 9002857861673805905932) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 73733) (lf 3375425) (lf 945866977925742628) (lf 73733)) (node (lf 90068884478223274941366282) (lf 13422198808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 131955086458956) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584129069) (lf 1004423676470984774) (lf 7584129069) (lf 7584129069))) (node (node (lf 112709673787525) (lf 3309929) (lf 7748524317148222898218) (lf 112709673787525)) (node (lf 8929061901273685835922) (lf 112160655638556) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728595) (lf 115461539381256) (lf 1728595) (lf 1728595)) (node (lf 138555110105330) (lf 108856349065224) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 12282159251) (lf 105564055535660) (lf 9002893916859104002108) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 95663149187118) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16644776150) (lf 111057050353700) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792889672658288700) (lf 828739301008506892) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614215221262) (lf 1117024659922944112) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12953559201) (lf 1116992771199762486) (lf 12953559201) (lf 12953559201)) (node (lf 843843) (lf 1004413779524010034) (lf 843843) (lf 843843)) (node (lf 3260681) (lf 9002956940865608237068) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 7453250308979743342630) (lf 2617368583)) (node (lf 4094009387) (lf 1080969471201902616) (lf 4094009387) (lf 4094009387)) (node (lf 630859) (lf 16912449620) (lf 630859) (lf 630859)) (node (lf 16175194347) (lf 1098989372571549770) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 3449251) (lf 9002839868166017318962) (lf 9731956875)) (node (lf 7852204085) (lf 13422198828) (lf 7852204085) (lf 7852204085)) (node (lf 8929206034056095482002) (lf 76972189581324) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 93465468026888) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 10939433012) (lf 9002920942854914785348) (lf 3959660571)) (node (lf 1548349) (lf 837769590141796404) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 134155384815652) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 7748380185467472363532) (lf 1007735) (lf 1007735))) (node (node (lf 2214830105) (lf 8043564121643404345360) (lf 2214830105) (lf 2214830105)) (node (lf 11953940565910645915652) (lf 136351925076026) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 909832140437930040) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 990883183660941348) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006739467) (lf 3277139) (lf 8117450189224807006246) (lf 1006739467)) (node (lf 16040452263) (lf 136347495596056) (lf 16040452263) (lf 16040452263)) (node (lf 121509793849541) (lf 122606687084582) (lf 121509793849541) (lf 121509793849541)) (node (lf 17181843694) (lf 118754235899992) (lf 17181843694) (lf 17181843694))) (node (node (lf 10805715085) (lf 10939293740) (lf 7231970454783723536440) (lf 10805715085)) (node (lf 135802102669463) (lf 12482723884) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852433477) (lf 1004418175020449804) (lf 7852433477) (lf 7852433477)) (node (lf 141303956283609) (lf 1098979471933243400) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 8043618171440365453450) (lf 927847087293972544) (lf 9003002008747719229510) (lf 8043618171440365453450)) (node (lf 33538661785629) (lf 112163608428596) (lf 33538661785629) (lf 33538661785629)) (node (lf 51133398229021) (lf 122606687420454) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958111) (lf 801717706465624076) (lf 1958111) (lf 1958111))) (node (node (lf 1466531) (lf 8043708236831480463376) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 136352327729216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 1004423675799896124) (lf 7986815079) (lf 7986815079)) (node (lf 3260711) (lf 891810587452260388) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 103361072824356) (lf 1335429)) (node (lf 15503646887) (lf 105557411594264) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 16913072252) (lf 1663051) (lf 1663051)) (node (lf 876619) (lf 107759119622212) (lf 876619) (lf 876619))) (node (node (lf 24740957921293) (lf 3293533) (lf 9002839863767970807850) (lf 24740957921293)) (node (lf 63225878470707) (lf 85767544537116) (lf 63225878470707) (lf 63225878470707)) (node (lf 1071978770998018190) (lf 105015708942344) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867061) (lf 909804095508938760) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5704687645) (lf 85766403620892) (lf 8117513249515194957880) (lf 5704687645)) (node (lf 11511056563710617616408) (lf 131948912214060) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1777753) (lf 105015708942372) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 990907372917112840) (lf 16846315707) (lf 16846315707))) (node (node (lf 990895282651873420) (lf 688195) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581247) (lf 16912449588) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 105014769811498) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 882782499758440460) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 972892974139195428) (lf 2483134469)) (node (lf 129205167055019) (lf 117653515960344) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314800843) (lf 981897974504915022) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389435437) (lf 1098987173548294214) (lf 8389435437) (lf 8389435437))) (node (node (lf 7526974222789667537028) (lf 3244397) (lf 9002920928561263624234) (lf 7526974222789667537028)) (node (lf 64325255864371) (lf 1116978477548601372) (lf 64325255864371) (lf 64325255864371)) (node (lf 102158438020456222141603906) (lf 118753631862792) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147507) (lf 120952453365768) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429905047) (lf 117658683621420) (lf 7969939299124273365052) (lf 14429905047)) (node (lf 103916399648923) (lf 102266258800686) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 122609640030244) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 909804095509135372) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564833) (lf 79170474541072) (lf 1564833) (lf 1564833)) (node (lf 9445602264933595545760) (lf 136351656640566) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892581) (lf 990896933328093234) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 990868890815528972) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 7231925408891845099558) (lf 13355835527)) (node (lf 3020201997) (lf 13422460952) (lf 3020201997) (lf 3020201997)) (node (lf 6241755211) (lf 131955757547606) (lf 6241755211) (lf 6241755211)) (node (lf 16040943823) (lf 990907373118521426) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 3219847) (lf 9002857882564526833714) (lf 11745222795)) (node (lf 7852171301) (lf 119852807651372) (lf 7852171301) (lf 7852171301)) (node (lf 51132995625029) (lf 860285394758287372) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926621122665) (lf 882803388063301640) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959644171) (lf 138549404860468) (lf 9002956971651933814852) (lf 3959644171)) (node (lf 68723839311931) (lf 1116992771199516724) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003407855771) (lf 860288695038050342) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105595) (lf 6789167508031340363788) (lf 2105595) (lf 2105595))) (node (node (lf 4362346521) (lf 100065222246416) (lf 4362346521) (lf 4362346521)) (node (lf 125907571875973) (lf 13423345728) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 1004421476508172344) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 828755793682972708) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2885804043) (lf 3408215) (lf 909818391173873702) (lf 2885804043)) (node (lf 131403384971407) (lf 16107044888) (lf 131403384971407) (lf 131403384971407)) (node (lf 120960038027460) (lf 105015977697340) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986896947) (lf 120953259155548) (lf 7986896947) (lf 7986896947))) (node (node (lf 679955) (lf 819744752043212816) (lf 7969840217733447778360) (lf 679955)) (node (lf 7010591510958326464662) (lf 105558753935404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 990896930777956364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284696) (lf 945859281344233480) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 51129505521677) (lf 1135012670153392192) (lf 972888577166475338) (lf 51129505521677)) (node (lf 95509714816837451367415836) (lf 138551887888436) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 68725718556701) (lf 860285396771553322) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 7305739392490930634764) (lf 8658067577) (lf 8658067577))) (node (node (lf 10773348927599370608674) (lf 1134986279256752144) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127008023060679) (lf 13691846732) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 891820491177246788) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 97863514603556) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90117) (lf 3408175) (lf 909828284765110308) (lf 90117)) (node (lf 30239724199943) (lf 136349106503696) (lf 30239724199943) (lf 30239724199943)) (node (lf 7896134315035445444742) (lf 117661166649428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 1004413780731969604) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3277145) (lf 1098969576328986662) (lf 10403029131)) (node (lf 12953444497) (lf 783712100156801052) (lf 12953444497) (lf 12953444497)) (node (lf 1695823) (lf 105012755791880) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 134153237332072) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 1116982327450206224) (lf 7748515317645549535288) (lf 12013756563)) (node (lf 1515577) (lf 112163608428588) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 122604942589964) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 909834881834975240) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 1638595) (lf 9002984000946279481426) (lf 103914386186381)) (node (lf 139101174472861) (lf 963883575726948404) (lf 139101174472861) (lf 139101174472861)) (node (lf 12839492372788570325020) (lf 882798991828877354) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 8657969217) (lf 828739304229896204) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335435) (lf 3391803) (lf 990899676335603748) (lf 1335435)) (node (lf 1400875) (lf 131948911886360) (lf 1400875) (lf 1400875)) (node (lf 58829979607051) (lf 981896874993287244) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250187) (lf 909835989198389318) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000834017453136398098442) (lf 3260771) (lf 7969840210036866383914) (lf 81000834017453136398098442)) (node (lf 133603213631667) (lf 102265050841116) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583932433) (lf 122608700391432) (lf 7583932433) (lf 7583932433)) (node (lf 112434528969722038816768052) (lf 1098955282677071880) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237015) (lf 1080953531236483100) (lf 9003002001051137835064) (lf 1237015)) (node (lf 16711688377) (lf 16107044908) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248486510676) (lf 107764957872164) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2072701) (lf 1098997064119549960) (lf 2072701) (lf 2072701))) (node (node (lf 778273) (lf 14631067738) (lf 778273) (lf 778273)) (node (lf 11806208975238779568160) (lf 9298023804341949300790) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1827031) (lf 1004403883919212594) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 9002902897670079692812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 118754235842596) (lf 13221601413)) (node (lf 1053937981793255562) (lf 12214255640) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8043708269824413548682) (lf 131955220676686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429788193594112835628) (lf 972888576562495562) (lf 13429788193594112835628) (lf 13429788193594112835628))) (node (node (lf 1171471) (lf 3178869) (lf 990885383489945642) (lf 1171471)) (node (lf 64324987412517) (lf 9150666010240467468316) (lf 64324987412517) (lf 64324987412517)) (node (lf 133605361377491) (lf 6980100104) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 846767993437601800) (lf 16712130803) (lf 16712130803))) (node (node (lf 3825410057) (lf 136350381572140) (lf 972880880585080892) (lf 3825410057)) (node (lf 138001260109995) (lf 113261375242286) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626072694859) (lf 120952655151140) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975676) (lf 1098955282677268492) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1826971) (lf 85771570872336) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 918836584202731578) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 1098983324385181746) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 828753594659684388) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13745036271623) (lf 3244369) (lf 7231970444888118886438) (lf 13745036271623)) (node (lf 11142328850567594852390) (lf 981896874993221656) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 761933) (lf 138553095848026) (lf 761933) (lf 761933)) (node (lf 8855513644349823500462) (lf 1098993770618060882) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 9002920932959310135346) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 12214255660) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672078421) (lf 1004410478438940684) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445950943320) (lf 882806686598234120) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550643867) (lf 1080963977066709046) (lf 1098986069003403332) (lf 12550643867)) (node (lf 68723570860061) (lf 109964048203828) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029609626) (lf 1004411579695415334) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 8117333081340843999244) (lf 2056439) (lf 2056439))) (node (node (lf 1335331) (lf 7600977371862391160848) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 9298077853035035983936) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 882810542942093372) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 972870983906312228) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 90119) (lf 3227955) (lf 101162049536036) (lf 90119)) (node (lf 10846928735012479320070) (lf 918820090991050776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502125765) (lf 138551887888468) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621357445551800420) (lf 972885284470063172) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13624270987) (lf 3473755) (lf 6936804527508742930474) (lf 13624270987)) (node (lf 16174817425) (lf 918820090991181852) (lf 16174817425) (lf 16174817425)) (node (lf 131405532717255) (lf 6375637000) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 747674506507681800) (lf 16846315731) (lf 16846315731))) (node (node (lf 3556974611) (lf 10939170840) (lf 9002893914660080746552) (lf 3556974611)) (node (lf 35737953558553) (lf 138551887888428) (lf 35737953558553) (lf 35737953558553)) (node (lf 118211661586583) (lf 91263693275172) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255266875) (lf 945864778902454280) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506840682637) (lf 1080976071694614604) (lf 990910672257384536) (lf 121506840682637)) (node (lf 138551150198940) (lf 688180) (lf 138551150198940) (lf 138551150198940)) (node (lf 139103053652125) (lf 1004413778987139114) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249018097) (lf 7969840193544191967244) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 990900775847247908) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 100059182432280) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233316286277107722) (lf 8043744298613848326220) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584178253) (lf 1004418178912763974) (lf 7584178253) (lf 7584178253))) (node (node (lf 112709673787531) (lf 3211625) (lf 8117450191423830261802) (lf 112709673787531)) (node (lf 1089973376620322978) (lf 13423050780) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1513271052682756112) (lf 111063492804616) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 139104933028069) (lf 101158828146696) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838659603) (lf 4496719916) (lf 7969876248729490063420) (lf 5838659603)) (node (lf 32439015923739) (lf 1135043453861691436) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762043081) (lf 108858027065380) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389566557) (lf 747674506507878412) (lf 8389566557) (lf 8389566557))) (node (node (lf 188431) (lf 16644333688) (lf 188431) (lf 188431)) (node (lf 11806492703664705568800) (lf 113261912113206) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942181) (lf 891817741525762098) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 9002920912068589207564) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 134148204068900) (lf 1543577607)) (node (lf 24741897609229) (lf 12482723864) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 14630469716) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 111063493050442) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154239499) (lf 3252619) (lf 7453313365971596410930) (lf 3154239499)) (node (lf 64325524332597) (lf 100059182432300) (lf 64325524332597) (lf 64325524332597)) (node (lf 981902380672499858) (lf 134148203995144) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 882798990016725000) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252200188107210760) (lf 11678277678) (lf 1098981670956892220) (lf 84628054252200188107210760)) (node (lf 9224227824150620029082) (lf 136351119769646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 14966128676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609204125884) (lf 7231871351402665394188) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1564815) (lf 918813493921415184) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 12482936890) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1004410481391730744) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 909818389160312868) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1188963496839159814) (lf 3162451) (lf 846767996390572070) (lf 1188963496839159814)) (node (lf 11745452175) (lf 13825064984) (lf 11745452175) (lf 11745452175)) (node (lf 51132458639373) (lf 138555109113976) (lf 51132458639373) (lf 51132458639373)) (node (lf 8657969257) (lf 990910671653404760) (lf 8657969257) (lf 8657969257))) (node (node (lf 2214731785) (lf 3473791) (lf 990889781536456754) (lf 2214731785)) (node (lf 101717107957911) (lf 918836583665713196) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672045637) (lf 1004411577950584844) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554777) (lf 972878680487821320) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12550627467) (lf 1080966176089964602) (lf 9002920943954426413126) (lf 12550627467)) (node (lf 35738221912093) (lf 1080969471201902644) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718605909) (lf 1004421475300212774) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 7453286323483111211020) (lf 2023663) (lf 2023663))) (node (node (lf 417827) (lf 112159850332176) (lf 417827) (lf 417827)) (node (lf 12027736550504854511682) (lf 117660629778496) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16376438980) (lf 1004418178241675324) (lf 16376438980) (lf 16376438980)) (node (lf 3326245) (lf 828760191729549348) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 909830483788398628) (lf 1106053)) (node (lf 11745419399) (lf 95660598984728) (lf 11745419399) (lf 11745419399)) (node (lf 118760746303684) (lf 1080983770759037018) (lf 118760746303684) (lf 118760746303684)) (node (lf 1925227) (lf 990899676537126980) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 3195229) (lf 7969822195638356869162) (lf 7453250302387237781643)) (node (lf 63225610018867) (lf 95667980976156) (lf 63225610018867) (lf 63225610018867)) (node (lf 1071978770998051014) (lf 105014769303560) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 846753699786227720) (lf 2007157) (lf 2007157))) (node (node (lf 5704491033) (lf 136350381572120) (lf 8117477220718175928376) (lf 5704491033)) (node (lf 66524816023605) (lf 13825065004) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061571222) (lf 122606955348004) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599003) (lf 111057654333448) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489084556) (lf 13825761358) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516155) (lf 14630469684) (lf 516155) (lf 516155)) (node (lf 1135028616763637916) (lf 990896932791222314) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3162371) (lf 7453367388276404027404) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 990902974870536228) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 112155286732824) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 113813212455051) (lf 136353133035596) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389533773) (lf 108864469794886) (lf 8389533773) (lf 8389533773))) (node (node (lf 112710479126669) (lf 3342697) (lf 8117459198623085019178) (lf 112710479126669)) (node (lf 33538930286643) (lf 113260167282716) (lf 33538930286643) (lf 33538930286643)) (node (lf 50033618231379) (lf 115455096930312) (lf 50033618231379) (lf 50033618231379)) (node (lf 136355885498596) (lf 111055640756232) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14429642899) (lf 105557613084716) (lf 891816087292264508) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 11677368366) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136354006221000) (lf 122609103093796) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067245789) (lf 846753699786424332) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319067) (lf 1135039058432458864) (lf 1319067) (lf 1319067)) (node (lf 17248559293) (lf 117659958689846) (lf 17248559293) (lf 17248559293)) (node (lf 843811) (lf 945860937054306354) (lf 843811) (lf 843811)) (node (lf 3293449) (lf 8117540246923703418892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 765703203097755686) (lf 4765048839)) (node (lf 3020251149) (lf 1116998268757737496) (lf 3020251149) (lf 3020251149)) (node (lf 5167996941) (lf 1117024657037197396) (lf 5167996941) (lf 5167996941)) (node (lf 16175194343) (lf 1098989367538212938) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 3506553) (lf 7231970451485188653106) (lf 9731956871)) (node (lf 4094074917) (lf 112155286732844) (lf 4094074917) (lf 4094074917)) (node (lf 51133264076883) (lf 122604942032908) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577650871) (lf 1098971775351734280) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 119857706909748) (lf 7969939303522319876164) (lf 6107144219)) (node (lf 35738222026805) (lf 864791188308672564) (lf 35738222026805) (lf 35738222026805)) (node (lf 138003542139083) (lf 1004396186532397094) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 7969741114352389636108) (lf 1007711) (lf 1007711))) (node (node (lf 2214830097) (lf 95667175669776) (lf 2214830097) (lf 2214830097)) (node (lf 97926681115943859833552900) (lf 138550948364346) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 1004413779926663224) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 91266444738596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1812045835) (lf 3293523) (lf 9002893904764476096550) (lf 1812045835)) (node (lf 16040452239) (lf 138546787287064) (lf 16040452239) (lf 16040452239)) (node (lf 112713566560397) (lf 105014769737770) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990771) (lf 122610042863704) (lf 1990771) (lf 1990771))) (node (node (lf 87970662170764) (lf 1335363) (lf 7305757431078695960632) (lf 87970662170764)) (node (lf 100617327796375) (lf 1135009369000722476) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632900) (lf 972882532268441612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956283577) (lf 882808885621522440) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1286173) (lf 981890282822516800) (lf 1098987168515031110) (lf 1286173)) (node (lf 68723570810925) (lf 13422460980) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605853) (lf 1098983323579875366) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 9002812825677532119052) (lf 1958079) (lf 1958079))) (node (node (lf 29140078338053) (lf 113259361976336) (lf 29140078338053) (lf 29140078338053)) (node (lf 118211393167559) (lf 138551351017536) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274567) (lf 105015977771068) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 909824986230177828) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1098981670956531748) (lf 1138823)) (node (lf 15503515783) (lf 13422133272) (lf 15503515783) (lf 15503515783)) (node (lf 50033081294923) (lf 1117024662405972080) (lf 50033081294923) (lf 50033081294923)) (node (lf 876587) (lf 122608700686404) (lf 876587) (lf 876587))) (node (node (lf 42334217707533) (lf 3318163) (lf 7231970447087142141994) (lf 42334217707533)) (node (lf 92484965266054652776169490) (lf 10469408796) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092016033906830) (lf 105015977410568) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305913909) (lf 945832893064773640) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182836931263069306884) (lf 89620667072540) (lf 8117540271112959230008) (lf 10182836931263069306884)) (node (lf 11511308765289750364184) (lf 136347495596076) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 66526426882133) (lf 122607894986788) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250203) (lf 115455700910088) (lf 16846250203) (lf 16846250203))) (node (node (lf 990895282853224588) (lf 1597524) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564859) (lf 7527109351664846848054) (lf 1564859) (lf 1564859)) (node (lf 778331) (lf 93465468461098) (lf 778331) (lf 778331)) (node (lf 3227907) (lf 9002893890470824935436) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 990907372917112868) (lf 4630618117)) (node (lf 129204361715851) (lf 426008) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410416439435) (lf 13825114190) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389238829) (lf 1098987168514957382) (lf 8389238829) (lf 8389238829))) (node (node (lf 918813498284261508) (lf 3260781) (lf 9002956957358282653738) (lf 918813498284261508)) (node (lf 33538661834789) (lf 117658213859356) (lf 33538661834789) (lf 33538661834789)) (node (lf 102157552558725185994768402) (lf 120959097602056) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147495) (lf 6979616776) (lf 8121147495) (lf 8121147495))) (node (node (lf 963870385950048390) (lf 119857706909740) (lf 8117513251714218213436) (lf 963870385950048390)) (node (lf 138001394393267) (lf 105564793733166) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398278219) (lf 118760074313764) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 945832893064970252) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1826977) (lf 981863889643962384) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 7527136375461634375738) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1004423675128807474) (lf 1925349) (lf 1925349)) (node (lf 3260685) (lf 9003001976861882023948) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208417415) (lf 3260747) (lf 7969795171841569341478) (lf 11208417415)) (node (lf 4094009357) (lf 1638424) (lf 4094009357) (lf 4094009357)) (node (lf 5167996941) (lf 136353804124246) (lf 5167996941) (lf 5167996941)) (node (lf 16040943791) (lf 1004423677276291154) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 3375485) (lf 882803390479368242) (lf 13892706443)) (node (lf 93091568025198314593337380) (lf 426028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241820755) (lf 860288693293219852) (lf 6241820755) (lf 6241820755)) (node (lf 66528306077785) (lf 909824986230177800) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6107389979) (lf 864791194952532022) (lf 8117540277710028996676) (lf 6107389979)) (node (lf 33539064504365) (lf 864793387331960884) (lf 33539064504365) (lf 33539064504365)) (node (lf 138003407790235) (lf 1004403883113906214) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105591) (lf 6936741460621285212172) (lf 2105591) (lf 2105591))) (node (node (lf 4362346513) (lf 9150422809263519252496) (lf 4362346513) (lf 4362346513)) (node (lf 125907840311429) (lf 1135017070146060352) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 1004423675531460664) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 846770192460890148) (lf 3473695) (lf 3473695)))) (node (node (node (lf 5033287691) (lf 3424599) (lf 9002920926362240368678) (lf 5033287691)) (node (lf 8781505959233624260750) (lf 16643981336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713499443340) (lf 107764958093380) (lf 112713499443340) (lf 112713499443340)) (node (lf 8255332403) (lf 122610311299164) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422773267) (lf 864780748316999696) (lf 8117414170323392626744) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 12885426220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 990868890211549196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284664) (lf 972880879511109640) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4093878285) (lf 112163609141324) (lf 9002983996548232970314) (lf 4093878285)) (node (lf 95509714830349899516968988) (lf 112155823800372) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68725718491165) (lf 860288695306485802) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067569) (lf 7453313345080875483148) (lf 8658067569) (lf 8658067569))) (node (node (lf 10773348923200854310916) (lf 117657408552976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118210990497927) (lf 1080976074177642572) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 891820484734795844) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 1098976173398310948) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 945857082320945188) (lf 155653)) (node (lf 56628540203047) (lf 138548129792016) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 119860189937748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 945863686705791044) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11476770955) (lf 3293529) (lf 6936777505910978658346) (lf 11476770955)) (node (lf 1581201) (lf 85765396987932) (lf 1581201) (lf 1581201)) (node (lf 5302214727) (lf 76972189384712) (lf 5302214727) (lf 5302214727)) (node (lf 16443662515) (lf 134148204068959) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 1134996725959720976) (lf 7969876246530466807864) (lf 14161240211)) (node (lf 35737953558581) (lf 13422460972) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 1098983321835044876) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615707) (lf 945863679390810120) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230797) (lf 131954818441328) (lf 990907373722501202) (lf 121506572230797)) (node (lf 105565801365660) (lf 981897974504865844) (lf 105565801365660) (lf 105565801365660)) (node (lf 139103053766861) (lf 891817740988891178) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050873) (lf 9002839847275296391180) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597579) (lf 3440955) (lf 107759119400996) (lf 1597579)) (node (lf 32438747504683) (lf 136347495268376) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385855918146) (lf 13690896460) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250155) (lf 909835982755938374) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000834017453136196747268) (lf 3309923) (lf 8117414162626811232298) (lf 81000834017453136196747268)) (node (lf 133602945163411) (lf 105563585773596) (lf 133602945163411) (lf 133602945163411)) (node (lf 184725470298188) (lf 108864469516296) (lf 184725470298188) (lf 184725470298188)) (node (lf 112434676543674628493180980) (lf 91262015537160) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1677910035) (lf 1116982328255512604) (lf 1098979471933636664) (lf 1677910035)) (node (lf 136352328261814) (lf 16643981356) (lf 136352328261814) (lf 136352328261814)) (node (lf 1549287205854937112) (lf 107758515421220) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 8389615733) (lf 120953259130888) (lf 8389615733) (lf 8389615733))) (node (node (lf 221207) (lf 1080983768276009050) (lf 221207) (lf 221207)) (node (lf 11806492703664705601592) (lf 13423263798) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827023) (lf 860290894866645042) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 7969903243938975268876) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13154484357) (lf 3293509) (lf 1098997064119549988) (lf 13154484357)) (node (lf 1053944578863022218) (lf 1116992771199516696) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 136353267253326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788190295175299116) (lf 1004421477716131914) (lf 13429788190295175299116) (lf 13429788190295175299116))) (node (node (lf 1140973579) (lf 3277173) (lf 9003001993354556440618) (lf 1140973579)) (node (lf 7852171315) (lf 95661001654316) (lf 7852171315) (lf 7852171315)) (node (lf 120410953375891) (lf 14966128648) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 1098969576328445960) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972893705) (lf 136352529055788) (lf 9002983988851651575868) (lf 5972893705)) (node (lf 138001260109979) (lf 11677630510) (lf 138001260109979) (lf 138001260109979)) (node (lf 50033349713947) (lf 122610311200804) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345000124) (lf 6272640659568023879692) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237135) (lf 783705503087034384) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 112162668904506) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1099000916571226162) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 846767993437601828) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9739988966106397196292) (lf 3260753) (lf 7305757421183091310630) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 13690830872) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241755149) (lf 9150666044325327929434) (lf 6241755149) (lf 6241755149)) (node (lf 1974385) (lf 1098993765584724050) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3383707) (lf 8117540267814424346674) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 1116992771199516716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241853525) (lf 891789696731439116) (lf 6241853525) (lf 6241853525)) (node (lf 113643749955258445950943288) (lf 891813885987192840) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698127515) (lf 1135007172595253302) (lf 7748542346939895201862) (lf 14698127515)) (node (lf 35738221977645) (lf 918839882200645684) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956382669815962) (lf 1004413778718703654) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 765688909446594572) (lf 2056431) (lf 2056431))) (node (node (lf 303139) (lf 918813494458548240) (lf 303139) (lf 303139)) (node (lf 1026932878448541828) (lf 113262583201856) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564517) (lf 882808887433527356) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 990885382684229668) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3277107) (lf 1098979471933243428) (lf 155655)) (node (lf 10847144907794593103878) (lf 927827290380009496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118760746303684) (lf 981902379933450326) (lf 118760746303684) (lf 118760746303684)) (node (lf 1621361843598311524) (lf 972885278027612228) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11476885643) (lf 3490139) (lf 7231952432688632627242) (lf 11476885643)) (node (lf 131954281660560) (lf 85767544471580) (lf 131954281660560) (lf 131954281660560)) (node (lf 113813078204559) (lf 14965571592) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 765688905285599240) (lf 16846315699) (lf 16846315699))) (node (node (lf 5704458259) (lf 10939432984) (lf 7969885253729721565240) (lf 5704458259)) (node (lf 66524816023607) (lf 112155823800364) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116066455) (lf 105014500835364) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 108858631045128) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719763613) (lf 1080976068271767619) (lf 9003002018643323879512) (lf 121508719763613)) (node (lf 138551351550108) (lf 131948912214068) (lf 138551351550108) (lf 138551351550108)) (node (lf 138553297944780) (lf 945860936517435434) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249018049) (lf 8117414146134136815628) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1089541) (lf 3277117) (lf 108858631045156) (lf 1089541)) (node (lf 32438747488267) (lf 102258474123288) (lf 32438747488267) (lf 32438747488267)) (node (lf 99740291233317385788735498) (lf 117661435084876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389484621) (lf 972886383981690950) (lf 8389484621) (lf 8389484621))) (node (node (lf 112710479093899) (lf 3228009) (lf 882798992432857130) (lf 112710479093899)) (node (lf 1089971177395601554) (lf 1135017067730141212) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 184725470298128) (lf 111057050353672) (lf 184725470298128) (lf 184725470298128)) (node (lf 1135043461982863588) (lf 103358119837704) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838659591) (lf 100066497314860) (lf 8117450201319434911804) (lf 5838659591)) (node (lf 67623924949035) (lf 837765192095268910) (lf 67623924949035) (lf 67623924949035)) (node (lf 136354006221000) (lf 122608834625572) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389566525) (lf 765688905285795852) (lf 8389566525) (lf 8389566525))) (node (node (lf 778263) (lf 16644595832) (lf 778263) (lf 778263)) (node (lf 12953559225) (lf 963870381587464246) (lf 12953559225) (lf 12953559225)) (node (lf 876647) (lf 1004411580500721714) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 8117513225325939146764) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 6936741474914936373286) (lf 2617319431)) (node (lf 3020251173) (lf 918839882200645656) (lf 3020251173) (lf 3020251173)) (node (lf 5167996997) (lf 16107044948) (lf 5167996997) (lf 5167996997)) (node (lf 7584210991) (lf 111057654505546) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239495) (lf 3375481) (lf 7969822200036403380274) (lf 3154239495)) (node (lf 3825639461) (lf 102258474123308) (lf 3825639461) (lf 3825639461)) (node (lf 1089988771729391762) (lf 134155384815624) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 909820588183601160) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 100066497314868) (lf 8117477227315245695044) (lf 1269787)) (node (lf 9224227824150619963546) (lf 138550143057966) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357895706) (lf 134153237332004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 7305658327697637818380) (lf 1056891) (lf 1056891))) (node (node (lf 1826959) (lf 9664036880) (lf 1826959) (lf 1826959)) (node (lf 11953940565911115702338) (lf 1135009369000935482) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990851) (lf 891817741928415288) (lf 1990851) (lf 1990851)) (node (lf 3277083) (lf 945847186716147748) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1188963496839159812) (lf 3195219) (lf 9002857875967457067046) (lf 1188963496839159812)) (node (lf 16040452267) (lf 688152) (lf 16040452267) (lf 16040452267)) (node (lf 5167947789) (lf 9298276037806919712880) (lf 5167947789) (lf 5167947789)) (node (lf 925801) (lf 1004423677678944344) (lf 925801) (lf 925801))) (node (node (lf 10035172900632860393480) (lf 3506559) (lf 9003001997752602951730) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 927843783054671916) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820741) (lf 909832137485139980) (lf 6241820741) (lf 6241820741)) (node (lf 136905775554745) (lf 990893079265738760) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111115) (lf 1116994973108994106) (lf 945864780378947654) (lf 14698111115)) (node (lf 68723839311917) (lf 1116998268757737524) (lf 68723839311917) (lf 68723839311917)) (node (lf 51133398294557) (lf 1004423674323501094) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023647) (lf 7969795157547918180364) (lf 2023647) (lf 2023647))) (node (node (lf 1368227) (lf 927820693713305616) (lf 1368227) (lf 1368227)) (node (lf 12027664488512300269574) (lf 119859653066816) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 1004421476776607804) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 846774590507466788) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 972880879511109668) (lf 1138821)) (node (lf 15503581351) (lf 3490021400) (lf 15503581351) (lf 15503581351)) (node (lf 14497161414) (lf 16107765872) (lf 14497161414) (lf 14497161414)) (node (lf 909419) (lf 1004423676336767044) (lf 909419) (lf 909419))) (node (node (lf 1155085) (lf 3244381) (lf 8117396148228301717546) (lf 1155085)) (node (lf 63225878454323) (lf 819740897712701468) (lf 63225878454323) (lf 63225878454323)) (node (lf 999912930287337614) (lf 105015306240008) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306159701) (lf 882782497342062600) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5704458245) (lf 138549404860440) (lf 909828286778523704) (lf 5704458245)) (node (lf 66524279119897) (lf 1135020364117164076) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061472918) (lf 105015306240036) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598971) (lf 1098989367538040840) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282853224602) (lf 13826023502) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 516151) (lf 16107044916) (lf 516151) (lf 516151)) (node (lf 1135028616763637916) (lf 990885382885965866) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3187075) (lf 7969876222341210996748) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 111057654333476) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 113254932578328) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 138552156323916) (lf 129207314784459) (lf 129207314784459)) (node (lf 8389533741) (lf 108858631249990) (lf 8389533741) (lf 8389533741))) (node (node (lf 112710479093893) (lf 3178861) (lf 9002902914162754109482) (lf 112710479093893)) (node (lf 31339638579237) (lf 10469670940) (lf 31339638579237) (lf 31339638579237)) (node (lf 63227757764691) (lf 122609640030216) (lf 63227757764691) (lf 63227757764691)) (node (lf 138554908754148) (lf 115454224138248) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12282159239) (lf 13423108140) (lf 8117477222917199183932) (lf 12282159239)) (node (lf 94905178124557991190806554) (lf 100067235512366) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136354006221000) (lf 115461539381284) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067245757) (lf 882782497342259212) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319063) (lf 1135043456478969976) (lf 1319063) (lf 1319063)) (node (lf 12953526433) (lf 119858981978166) (lf 12953526433) (lf 12953526433)) (node (lf 942187) (lf 1004418177570586674) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 972854492306014220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79187223900077411688054791) (lf 3162443) (lf 9002776811174164250662) (lf 79187223900077411688054791)) (node (lf 33538124849165) (lf 1135012667535654936) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996997) (lf 1135039055815114836) (lf 5167996997) (lf 5167996997)) (node (lf 16175194319) (lf 1099000918181838922) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745239183) (lf 3539321) (lf 7969840214434912895026) (lf 11745239183)) (node (lf 64325524299813) (lf 5637570604) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327403610195) (lf 1004393985764278284) (lf 64327403610195) (lf 64327403610195)) (node (lf 9150697582724241866934) (lf 828760191729549320) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959644179) (lf 1335348) (lf 8117513256112264724548) (lf 3959644179)) (node (lf 35738222026797) (lf 100061195714612) (lf 35738222026797) (lf 35738222026797)) (node (lf 121510733373595) (lf 860285396503117862) (lf 121510733373595) (lf 121510733373595)) (node (lf 974943) (lf 747674510937079820) (lf 974943) (lf 974943))) (node (node (lf 4362346525) (lf 79170474770448) (lf 4362346525) (lf 4362346525)) (node (lf 125907840344261) (lf 918844288031883328) (lf 125907840344261) (lf 125907840344261)) (node (lf 860261) (lf 1004418177973239864) (lf 860261) (lf 860261)) (node (lf 3359007) (lf 1098969576328445988) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885787659) (lf 3342675) (lf 7453376409769309945894) (lf 2885787659)) (node (lf 96218744414351) (lf 14362001432) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793849485) (lf 105015306608690) (lf 121509793849485) (lf 121509793849485)) (node (lf 7852679251) (lf 1098997064119607384) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 89619861700624) (lf 7453331383668640809016) (lf 1204243)) (node (lf 135801968418983) (lf 109964048203820) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 972854491702034444) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 891816085010481160) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1946378253) (lf 12886237248) (lf 8117513259410799607882) (lf 1946378253)) (node (lf 68723570810909) (lf 1638452) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718556749) (lf 1098969576328912934) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445859000902036996286) (lf 6936804511016068513804) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 55528894341157) (lf 8855364976076177129488) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 9150666030031676768320) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274535) (lf 103361073111100) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 972875381952888868) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 909834881834975268) (lf 1204359)) (node (lf 8486322024707295297670) (lf 113254932512792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50032947060747) (lf 927853679062138956) (lf 50032947060747) (lf 50032947060747)) (node (lf 7181262891) (lf 1098986074036666436) (lf 7181262891) (lf 7181262891))) (node (node (lf 42334217805837) (lf 3514795) (lf 7305757423382114566186) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 1080949679992504348) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7583948877) (lf 122608163454984) (lf 7583948877) (lf 7583948877)) (node (lf 68727329169461) (lf 972854491231649800) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981046451145162756) (lf 837759151358033948) (lf 972878681561825336) (lf 10182981046451145162756)) (node (lf 12953526455) (lf 138546787287084) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603545) (lf 105015977410596) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846250171) (lf 1098993765584617480) (lf 16846250171) (lf 16846250171))) (node (node (lf 270363) (lf 136350381572180) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 864791189650931766) (lf 1564855) (lf 1564855)) (node (lf 778327) (lf 1098983323848310826) (lf 778327) (lf 778327)) (node (lf 3252619) (lf 7453376395475658784780) (lf 3252619) (lf 3252619)))) (node (node (node (lf 303109) (lf 3178821) (lf 115455700910116) (lf 303109)) (node (lf 129205167022219) (lf 131948911951896) (lf 129205167022219) (lf 129205167022219)) (node (lf 129206509461643) (lf 1135020364117213262) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594113032268) (lf 1099000917913403462) (lf 13429788193594113032268) (lf 13429788193594113032268))) (node (node (lf 918820095555379338) (lf 3342701) (lf 8117540263416377835562) (lf 918820095555379338)) (node (lf 4094074931) (lf 119857237147676) (lf 4094074931) (lf 4094074931)) (node (lf 102158438002440724053245970) (lf 120952655151112) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 134148203511816) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910025) (lf 1335340) (lf 945859282820808764) (lf 1677910025)) (node (lf 103916399583387) (lf 13423198254) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398278171) (lf 118753631862820) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224522429) (lf 972854491231846412) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269911) (lf 9663873040) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 864793388674187322) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 105015306682418) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 1098955282677825548) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 801732000116785190) (lf 13355901063)) (node (lf 11068316684945203691532) (lf 131954818023448) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6241755205) (lf 138552827412566) (lf 6241755205) (lf 6241755205)) (node (lf 16040911055) (lf 115461539561554) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 3391869) (lf 9002893911361545863218) (lf 11745222791)) (node (lf 1499191) (lf 138546787024940) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 860290892316508172) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 97863514603528) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85232590957988797898440714) (lf 918834390481076278) (lf 9002983993249698086980) (lf 85232590957988797898440714)) (node (lf 68723570860085) (lf 102260219002932) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675210) (lf 1004406082137194534) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 7231889365801174908940) (lf 2105583) (lf 2105583))) (node (node (lf 10805813393) (lf 105562780467216) (lf 10805813393) (lf 10805813393)) (node (lf 1026932878649893058) (lf 918839882737614912) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 958565) (lf 105015709335608) (lf 958565) (lf 958565)) (node (lf 3490079) (lf 882798990016725028) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2885902347) (lf 3490135) (lf 7969939287029645459494) (lf 2885902347)) (node (lf 1581231) (lf 16912449560) (lf 1581231) (lf 1581231)) (node (lf 120960038027404) (lf 122608834625599) (lf 120960038027404) (lf 120960038027404)) (node (lf 7718199347) (lf 1098999268176199772) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 981874338628845584) (lf 846777891995222072) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 1080969471201902636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 1004423672578670604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1121531563521802424) (lf 990895278289027080) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6241361933) (lf 13422460963) (lf 990902975675990090) (lf 6241361933)) (node (lf 106115557187741) (lf 13690830900) (lf 106115557187741) (lf 106115557187741)) (node (lf 12839492372788973043788) (lf 1004403883382341674) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 8658067521) (lf 7748461250260765179916) (lf 8658067521) (lf 8658067521))) (node (node (lf 10773348927598900822020) (lf 119856431841296) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023109831) (lf 1117004871196672076) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 1004411581708681284) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 846777889042399268) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 286725) (lf 3457327) (lf 972878680487821348) (lf 286725)) (node (lf 56628003266567) (lf 9150666003643397701648) (lf 56628003266567) (lf 56628003266567)) (node (lf 8486466154191170060422) (lf 1638484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860044900) (lf 945863680263340100) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624254603) (lf 3391835) (lf 801734199140040746) (lf 13624254603)) (node (lf 1974465) (lf 864776894657429532) (lf 1974465) (lf 1974465)) (node (lf 7449731147) (lf 122604941836296) (lf 7449731147) (lf 7449731147)) (node (lf 16577880275) (lf 134155384815720) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 10939105304) (lf 8117450199120411656248) (lf 14161436819)) (node (lf 31339772813337) (lf 1638444) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441649815) (lf 1098955282677751820) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615675) (lf 107759119400968) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730843) (lf 13691543628) (lf 9003002015344788996178) (lf 121508719730843)) (node (lf 138551351550138) (lf 13825065012) (lf 138551351550138) (lf 138551351550138)) (node (lf 121510733389981) (lf 1004411579963850794) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249050865) (lf 7231970430594467725324) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335443) (lf 3473723) (lf 1098986069003108388) (lf 1335443)) (node (lf 25841543503883) (lf 138546786959384) (lf 25841543503883) (lf 25841543503883)) (node (lf 99739700883462732043010058) (lf 1080976068271833164) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772246187) (lf 1004413780866187334) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017453136398098436) (lf 3342691) (lf 846770195413827626) (lf 81000834017453136398098436)) (node (lf 133603213598867) (lf 9298023790048298139676) (lf 133603213598867) (lf 133603213598867)) (node (lf 184723188580368) (lf 108858027065352) (lf 184723188580368) (lf 184723188580368)) (node (lf 112434676557187076642734132) (lf 93461307228168) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3691192343) (lf 1134996726765027356) (lf 7453367414664683094076) (lf 3691192343)) (node (lf 1531963) (lf 16912449580) (lf 1531963) (lf 1531963)) (node (lf 1549304248486510616) (lf 122608700391460) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8658067573) (lf 1098999263142838280) (lf 8658067573) (lf 8658067573))) (node (node (lf 221199) (lf 1135026963804553306) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241696) (lf 112162400469046) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 843877) (lf 882810542271004722) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8117477196528920117260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3342661) (lf 120953259130916) (lf 1105927)) (node (lf 8633913991695749628042) (lf 1135007169977434136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058123378647646346) (lf 138552290541646) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429788193593710182444) (lf 990902975072010314) (lf 13429788193593710182444) (lf 13429788193593710182444))) (node (node (lf 3154255887) (lf 3309941) (lf 1098971775352242218) (lf 3154255887)) (node (lf 33538930286629) (lf 819750793317302316) (lf 33538930286629) (lf 33538930286629)) (node (lf 133605092909203) (lf 134148203733000) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 828755793682972680) (lf 16712130775) (lf 16712130775))) (node (node (lf 5973155865) (lf 138549404860460) (lf 990895279094595644) (lf 5973155865)) (node (lf 7010609527555859234970) (lf 1135002771931168814) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626072694811) (lf 12818645028) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606779068) (lf 6567788564747913576460) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1564823) (lf 819734300642869264) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 9298077849736501100602) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1004406083345154104) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 882796790993436708) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1188959098322862084) (lf 3293521) (lf 7969840207837843128358) (lf 1188959098322862084)) (node (lf 11142328850567594819598) (lf 1117004865827602456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 630797) (lf 136355548954736) (lf 630797) (lf 630797)) (node (lf 7584211049) (lf 1099000918718709842) (lf 7584211049) (lf 7584211049))) (node (node (lf 1140973577) (lf 3408255) (lf 972875383026942002) (lf 1140973577)) (node (lf 93696104730989123407757334) (lf 864793387331960876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385285) (lf 891817738975625228) (lf 5973385285) (lf 5973385285)) (node (lf 113643749955258445950812216) (lf 909828284765110280) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550627475) (lf 864793393975787578) (lf 8117477228414757322822) (lf 12550627475)) (node (lf 35738221977629) (lf 105558753935412) (lf 35738221977629) (lf 35738221977629)) (node (lf 1810525) (lf 945860936248999974) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 9002776796880513089548) (lf 2056415) (lf 2056415))) (node (node (lf 319523) (lf 7896125277042280857616) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 12885590080) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 1004411581171810364) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 93465468026916) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3326259) (lf 882808885621522468) (lf 155659)) (node (lf 10847144912192639614982) (lf 10469212184) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 118760746303684) (lf 14362935382) (lf 118760746303684) (lf 118760746303684)) (node (lf 1621361844068098150) (lf 1004421477313478724) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 13624369291) (lf 3539291) (lf 7305739408983605051434) (lf 13624369291)) (node (lf 1466419) (lf 10469343260) (lf 1466419) (lf 1466419)) (node (lf 131405532717199) (lf 105014500835336) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 801717702841434120) (lf 16309182643) (lf 16309182643))) (node (node (lf 5704687635) (lf 1335320) (lf 8117459206319666413624) (lf 5704687635)) (node (lf 66524279136281) (lf 13690830892) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002144061571270) (lf 122606686879780) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599027) (lf 1098987168514752520) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730829) (lf 1135019264605519939) (lf 1098997064119681112) (lf 121508719730829)) (node (lf 1564735) (lf 138546787287092) (lf 1564735) (lf 1564735)) (node (lf 121510666272924) (lf 1004418177033715754) (lf 121510666272924) (lf 121510666272924)) (node (lf 17248952513) (lf 846753702739410956) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1098987168514752548) (lf 872488965)) (node (lf 58827831894059) (lf 105557411659800) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 119860458373196) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389484589) (lf 1004421477447696454) (lf 8389484589) (lf 8389484589))) (node (node (lf 86321394720901) (lf 3260777) (lf 7453376411968333201450) (lf 86321394720901)) (node (lf 1089973376418857106) (lf 918820091528314908) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 184725470281744) (lf 122609103093768) (lf 184725470281744) (lf 184725470281744)) (node (lf 1135043461982863588) (lf 107756703219720) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 102265520603180) (lf 882808888037507132) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 864786790262145070) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564376776) (lf 111063492804644) (lf 14564376776) (lf 14564376776)) (node (lf 8389369917) (lf 801717702841630732) (lf 8389369917) (lf 8389369917))) (node (node (lf 778255) (lf 16912769148) (lf 778255) (lf 778255)) (node (lf 141300197728441) (lf 12214501430) (lf 141300197728441) (lf 141300197728441)) (node (lf 942183) (lf 909832140035276850) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 945832894541742092) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 7231889380094826070054) (lf 4764803079)) (node (lf 33538124898317) (lf 12885426200) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241755211) (lf 16643981396) (lf 6241755211) (lf 6241755211)) (node (lf 7449731119) (lf 122609103339594) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 3424633) (lf 828760194950823986) (lf 5301985295)) (node (lf 64325255864357) (lf 105557411659820) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089990970752647314) (lf 105012755988492) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 972870983906312200) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378251) (lf 102265520603188) (lf 909834883848290372) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 9150666020136072118318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439179) (lf 134148203995172) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056863) (lf 7453232280287582666764) (lf 1056863) (lf 1056863))) (node (node (lf 8191210140627507527822) (lf 1116971880478507024) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940561512599404548) (lf 117660227125306) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990819) (lf 1004411580903374904) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 972868784883023908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1138699) (lf 3227987) (lf 7748515307749944885286) (lf 1138699)) (node (lf 11745419407) (lf 131948912214040) (lf 11745419407) (lf 11745419407)) (node (lf 6241755149) (lf 12818571300) (lf 6241755149) (lf 6241755149)) (node (lf 8657969257) (lf 118760074444888) (lf 8657969257) (lf 8657969257))) (node (node (lf 9731956877) (lf 3539327) (lf 1098976173398753330) (lf 9731956877)) (node (lf 101717107859607) (lf 102260219002924) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852499029) (lf 945832893937762316) (lf 7852499029) (lf 7852499029)) (node (lf 136905775325369) (lf 101162049536008) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698373275) (lf 1135009371618508858) (lf 9002956972751445442630) (lf 14698373275)) (node (lf 68723839311901) (lf 1135012667535654964) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605901) (lf 105014501376038) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023615) (lf 8117369110137863028748) (lf 2023615) (lf 2023615))) (node (node (lf 1400995) (lf 7896134284241535614992) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 131954281152576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449944167) (lf 990895278490615868) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 882803388063301668) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 990895278289027108) (lf 1204357)) (node (lf 12282290311) (lf 100059182366744) (lf 12282290311) (lf 12282290311)) (node (lf 14497161412) (lf 16644636792) (lf 14497161412) (lf 14497161412)) (node (lf 1007723) (lf 107764958167108) (lf 1007723) (lf 1007723))) (node (node (lf 24740152582155) (lf 3277149) (lf 828755796904312874) (lf 24740152582155)) (node (lf 32439284424723) (lf 864776894657495068) (lf 32439284424723) (lf 32439284424723)) (node (lf 1071978770998050958) (lf 122607492284424) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867093) (lf 891789696731021320) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5704687641) (lf 89620667007004) (lf 7969939296925250109496) (lf 5704687641)) (node (lf 66524816023577) (lf 688172) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798001593970114710) (lf 122607492284452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 972892974139195400) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615939724) (lf 1335380) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516143) (lf 16643981364) (lf 516143) (lf 516143)) (node (lf 138553297830044) (lf 1004423674591936554) (lf 138553297830044) (lf 138553297830044)) (node (lf 3195139) (lf 8117450174931155845132) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106501) (lf 3506497) (lf 1098989367538040868) (lf 106501)) (node (lf 102816082649227) (lf 5637570584) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410282221707) (lf 963883575726997582) (lf 120410282221707) (lf 120410282221707)) (node (lf 7583932461) (lf 122608834904134) (lf 7583932461) (lf 7583932461))) (node (node (lf 702640716170477700) (lf 3195245) (lf 909820590197129258) (lf 702640716170477700)) (node (lf 3825639475) (lf 1080949679992766492) (lf 3825639475) (lf 3825639475)) (node (lf 63228026216531) (lf 118753161895944) (lf 63228026216531) (lf 63228026216531)) (node (lf 138555110105316) (lf 118753161674760) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14429642887) (lf 10939433004) (lf 909830485801779260) (lf 14429642887)) (node (lf 103916399648939) (lf 837765193840148526) (lf 103916399648939) (lf 103916399648939)) (node (lf 16644776136) (lf 115455096930340) (lf 16644776136) (lf 16644776136)) (node (lf 139105067049149) (lf 891789696731217932) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319055) (lf 79167790186512) (lf 1319055) (lf 1319055)) (node (lf 17248559289) (lf 131953610063926) (lf 17248559289) (lf 17248559289)) (node (lf 106994141370981130044981282) (lf 1004421476105519154) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 9002983962463372509196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 6936777503711955402790) (lf 11208351879)) (node (lf 4094009381) (lf 112163608428568) (lf 4094009381) (lf 4094009381)) (node (lf 42336231399437) (lf 119861129461846) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194287) (lf 1004421478253002834) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 3187075) (lf 846774593460338738) (lf 13892722831)) (node (lf 7852236853) (lf 117653515960364) (lf 7852236853) (lf 7852236853)) (node (lf 5973385299) (lf 860280996711710732) (lf 5973385299) (lf 5973385299)) (node (lf 2039929) (lf 846774590507466760) (lf 2039929) (lf 2039929))) (node (node (lf 6107127827) (lf 131952334995508) (lf 945863680867319876) (lf 6107127827)) (node (lf 35738222026781) (lf 12214255668) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003407855819) (lf 1004400584578973734) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 9002758782482003574796) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214797329) (lf 9664102416) (lf 2214797329) (lf 2214797329)) (node (lf 112713432342661) (lf 109964048367680) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 972882535221231672) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 801734195516096548) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5033271307) (lf 3490133) (lf 8117459196424061763622) (lf 5033271307)) (node (lf 131403384971431) (lf 14630469656) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793800333) (lf 105015709261880) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679219) (lf 1099000919121363032) (lf 7852679219) (lf 7852679219))) (node (node (lf 417811) (lf 89619861766160) (lf 7748479288848530505784) (lf 417811)) (node (lf 135801968320663) (lf 927847081589604396) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587207) (lf 1004421473555382284) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956054201) (lf 909830483788398600) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214830093) (lf 1080969474624847936) (lf 9002956974950468698186) (lf 2214830093)) (node (lf 68723570745373) (lf 131954818023476) (lf 68723570745373) (lf 68723570745373)) (node (lf 51132995575837) (lf 1099000915765919782) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105473) (lf 7231952416195958210572) (lf 2105473) (lf 2105473))) (node (node (lf 10773132750418740527108) (lf 9664364560) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113812943986823) (lf 112163608494156) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449927719) (lf 1099000917242314812) (lf 7449927719) (lf 7449927719)) (node (lf 3162411) (lf 990889780730806308) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 945863679390810148) (lf 1335431)) (node (lf 1515687) (lf 5637505048) (lf 1515687) (lf 1515687)) (node (lf 50033081278475) (lf 113263388508236) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 1098986069003329604) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000833945388945089052676) (lf 3162467) (lf 7453331375972059414570) (lf 81000833945388945089052676)) (node (lf 92487031319405306755432466) (lf 7084387479601361141788) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5302231057) (lf 107764957872136) (lf 5302231057) (lf 5302231057)) (node (lf 112434676557187077582389332) (lf 990868890009567240) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981059645284696068) (lf 864780749122306076) (lf 9002983986652628320312) (lf 10182981059645284696068)) (node (lf 136902151184567) (lf 14362001452) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882073) (lf 103360468844580) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846119099) (lf 990910671452045320) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 14362632278) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 105565330604086) (lf 1564847) (lf 1564847)) (node (lf 778319) (lf 1099000916034355242) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 8117459182130410602508) (lf 3285391) (lf 3285391)))) (node (node (node (lf 565253) (lf 3195205) (lf 1098993765584617508) (lf 565253)) (node (lf 837765199679471754) (lf 136347495333912) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129207314768011) (lf 117661569302606) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429788193594113032236) (lf 1004418179181199434) (lf 13429788193594113032236) (lf 13429788193594113032236))) (node (node (lf 918820095354028164) (lf 3285391) (lf 972870984980430890) (lf 918820095354028164)) (node (lf 64325524299827) (lf 131951865233436) (lf 64325524299827) (lf 64325524299827)) (node (lf 102158438020455122562727954) (lf 122610311200776) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 765703198936973320) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759301641) (lf 1597484) (lf 9002956967253887303740) (lf 31337759301641)) (node (lf 138001394393259) (lf 918829987132964910) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626206978123) (lf 122610042732580) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664395965) (lf 990868890009763852) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269903) (lf 1116971880478343184) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 105565599039546) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 97863514972210) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 765703198936973348) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3178833) (lf 9002812839971183280166) (lf 13356032135)) (node (lf 1433647) (lf 112155823800344) (lf 1433647) (lf 1433647)) (node (lf 630853) (lf 131956025983066) (lf 630853) (lf 630853)) (node (lf 16040911023) (lf 115455701016658) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 3416479) (lf 9002902918560800620594) (lf 13892706439)) (node (lf 31339772796967) (lf 864791188308672556) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704933445) (lf 882810539720867852) (lf 5704933445) (lf 5704933445)) (node (lf 66528305946681) (lf 1098976173398310920) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537361555) (lf 981884785264377910) (lf 990899677141106756) (lf 10537361555)) (node (lf 33539064438813) (lf 12482723892) (lf 33539064438813) (lf 33539064438813)) (node (lf 8191345281055680184474) (lf 882796792805621798) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 7305676342096147333132) (lf 2105567) (lf 2105567))) (node (node (lf 12953329821) (lf 918844284810657808) (lf 12953329821) (lf 12953329821)) (node (lf 918844288368394372) (lf 112163071557696) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827461) (lf 122607895380024) (lf 827461) (lf 827461)) (node (lf 3522847) (lf 891806189405683748) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033517067) (lf 3539287) (lf 9002956955159259398182) (lf 5033517067)) (node (lf 1433745) (lf 1117024657037197336) (lf 1433745) (lf 1433745)) (node (lf 990904631520952460) (lf 14966128703) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577896691) (lf 1098999263142862940) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 10939924496) (lf 9002857885863061717048) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1116998268757737516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 105012756545548) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315055288) (lf 103361072824328) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6241624093) (lf 13423108180) (lf 1098989367538286666) (lf 6241624093)) (node (lf 139101174472891) (lf 1135019264605519924) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839352759550854397980) (lf 860290894329774122) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 8658034801) (lf 7969822179145682452492) (lf 8658034801) (lf 8658034801))) (node (node (lf 88255274414894044026257412) (lf 9150566924451595370512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118211393151111) (lf 113263120121934) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 909834889686761540) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 882806686598234148) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p36364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a043428348a4e707a403f8232a4e3177c1e9484591362112937c0f9007a0b6427091eb24db479408f47c791361f1a935c73f0d6149a642387c9905e1f22933d26709de136c78e52679e32138479352658f121d1a931c64d072e031c13252618efa0e9a92fc3cf0c66182a92ec3bb08be177c1e7525b80ea486292cc5dd0e5a191292bc5e10c3607a403a9213046249568e287e0a4a748cc3c28774a4a30f142d285a30811493e0a284e9023d493603f8230a49719dc27480f70d4a472414f480991ae2022924d2490c6a18dc61a5249961e18cc593524781ae03ca922c5dd204d490e08384d085cb0e5417252418f3220fa91fc035079d48f61e2805901c21022152c02b148a0a9417e523b810e110a91cc5a314a600ac0af81cea46f20c4400c8e5100148d60dc81cb01e51f3e46f87cea4671c4438785d08183187c33140bd817a0054060522d810e1112912c7130b121d1a911c1530a99125e2d280e1092d487e0438446a4371c340ad8330a4030e6c38e91f98ca21dd28eac5a107361c7c3ba498d8d1e041c156419b8cfe174436286b2833306640d9819a91730b1427880f7024122ae2ed81fc90ab17e402983f08f5b07ec3d1c0670f3b1f8c3ccc8d90f591e5616a825703fd009688e82211dd6401c4c685d30f4622ac0fd87e50f3a22e43dc87992222480488f8025212601fc3ca87230e561cb488d90f910aa3dfc22d921690ab11dc0c785968f2b1864336863e804b3bac803898d0ba61e8c45581fb0fca1e7445c87b90fc21e5442a8799222218641df9201223e17042dd91d704d23dfc121807708b6486c01280a50856191488d83d502e614e43918594915717042dd824d23f2475484947a39dd6401c0f2898d2402447c2e988ab1dd64414900898d0f3244441df911f0ba61fa43d1884509e20f4288bc1e50fc220f445481fd07a21a6c30647018e2a1dd237ec7010eb61bf24c7c18f017d263601990068f33487c900911f0ba616fc2dd879907760f048829117200e48b4223854f0aae446c39584630cda263c4c687a78f0e1d023ccd21f1dd6480488f85d30b7e16ec9129105200e48b422292231efe010c91887eb0f4e21d43cc523183ca22ae16c81fc8f3319b42df85bb243e111424184470a72480488f85d30b821f8c3cc88611156182c2d785f30bea4434830805f005603d491884632236153c88b84e1097d48c6254922f81ca02ea911c48304b207ec3f1879910c2119c911522d889611c4239911b1efe1cac12c866d03f616a4915d20b0fc948a68ec863ca44f1c4c3a05225a4020f2c2f5522381d2488633684a8a43f3bac0438f7f005e0244849825300de174c80381fb243b1f943ce87b92431486e395846f0c8948660178467242f03a405040258c32114401252158e5613bc352521383ca00e412c81fea4231864320520f867a073a906c8412417232c45c52098e5a1a92901c66d0c15480690090070bd2441402085d303f6480c80385e9220a01040f285d30b8216ec1268257212643e41228337219a0b040fe5203a00e17a488280410776174c90183cf200e47e42f491050082174c903c8450f4648163f481faa40711542369111010e3dfa900c7e90f46211480385e9220a01041dd85d308be0f3a3cfc79f118a1a928ffc6d302720bf28fec8550f2a47ee3f081faa36f19b43204025a00e47e488e85d30b7201bc1df866d004a19048db8428a3f3093412c9093010a3dfa012c0250036120c2428405221947de42a88d70fc147d62f1803f09e20f4a8f9c5cd0b7a47c623b83e4a3df1a3438f82aea3db138407c8120a3d7179416c81fea3d31b4c09c8512a3cf04848f2c7e70f8b22fc3e251e380860f828f0c1290d7a052c37487cb113a234a8efc395024e1afc17386e9102a239446651db8e261582323c085016d002622880088c870f1c8ed45a98c8e16a432151dd8c32116432251db8c4e024422251d98b5a182a8ebc08523ab09a412151c99012235c46147eda3921fb224bc661092d474e2d2866109351d2e1288fe487bf0f0c1ef47498e921d643a551b980ba00aa004c009000646e28e8c5a5092d1fd63d387f4a36b1fcc428c89b10a11fde8da87f6a39f235c42a51cd87860f92424c7951091472e42491c991ae22a28d9c3c32365471e30d86191fc1471646b87f6a387212c42b4007800e000c30d823090e31e7c43851c1801200048dfc5f307dd46f63cc88aaa37718342d7869e901b1e7c406484b8f32212a8dcc61908510f8e1e183e2a36f21548dac8d711691fbe46c87eea36717a41f251b191ae1fb2405c80b0ff3232c3fc51af8bea18325d0c1dd015e064a529c133026e00aa522c135026200aa35bc71302ca15821d4c39107511ac635b85bd0d6129065228a53062a0c245204a53948a2e841838a52948b0c4c1828311148946b60f68275047d2ef61ad8bbca35705840b28446a35311b489351a7836e06fc0cb51a5a2460b54804519f85d20c920fdc1e503f50afe0f685c50546087215cc2bf233e0ae480d82b521b1468e370814914cd0afe15f82cb05660b1c7fd51a18ec21d640b1834a85730ae41678feca33f467c15fd1a1057e0b547f551a1a01a0aec868519f9ffa432416190fea33b19b487e519b893a30028ccc05700b6073a8c9c0432325465e0188037007a3a228cac46d08d23eca8c9c47307c9) (ReplayFast.packedGroup 6 0x497a88bc5e3222d0a961ce82a4a377175c8dd51df83d6492a3d6c0330f59475e28f91e0a37f454c95845498b36152251fc031249d23be18791de91db177490a48eb8b364af2474c253147d239e236927691cb00d493e48e38e2247e21f2c3c707c9237e1cb928891bb0e4493048d983ca49ba46bc3bb24e1234612c925691970eec91f48c18c3a493245cc25324b522ae2cd9222913b0ef48df489b807a47aa446c1e5115520ee01f88b8885b07bc8eb429b83d60a6a0fbc1e503ed0eae1c883aa84cb0e5c132423383d208ca11ac1e9046908c60f4823087e30efc21643eb877a0faa1cac3bd07e10b9e1ca82e6841f079c107420d83ce0832105c1e70415099e1cb826684c30e5c1304429877e10a2197c393065d098e1cb826283fb07940fe41f983ca07e20ffc1e503fd0a7e0f5829e874f0e441d343a587220e921d1c39107450f3e1dd83ce879b0eec1e643d387760f4a25ec3c109790fb61de83ec87df0ef41f744b9878212e2260c3c1098112ee1e084ba8a9b166c2a647cd90761f3241cc83b107120ae41d882a903b20ec40e41b1913a06c243bc89d10ed1f4644e87d0905f227444647c1913a1f023e5c89d0f95004641780108fd720bc3f547bf905e1efa3dac82f0f69203e417880e8f43226c3d0489991362262442c89b1109219e44d88668f7b226c3de4873913621ca02ac8c100a9201e460880690272344409487b91a221ea45fc8df11b9221e46f88869047237c41147ff91be1ffa44fc8e5113d1e9647287a490432394410481591ca20520aec8bf02b9231645f88c4912f22fc44b4883917e220a416c8bf1059207e45f881e912b232c44a48639196218a42cc8cb10b11ee646587b890c3236443047dd91ae1f723c9c8d70f2521ae46b886a8eaf23ac3ab48a791de1d5a452c8e70ead228e4768756914323a43ab489f91c61d5a2dbc8a30b6d1f7e45085b68fbb227c2db47db914e16da3ecc8a50b6d06c63ee81b08fab1f6c0d847cd8fbe06c23d4c7d903611e963ea81b082bb1f340ae40558f520152008c7a500211e863d080108f371e6c00847978f2e00423c9c79300214b5624084468f2b07942ee8794866b0e4c19a433187260cc2199c3930665152e2cd854a89f3167427c44fb8b3a13ea27ec59d09f9109e1df842688570efc2154425877e109225fc3c1097d4b260f792c8a5770e6c95d51db8b42476a94ac399252947c61e191f0a54307bc950529987364a62939c61d24e548ee1e3923aa4871a3c921521f878e487a8fac3bb23e9484e2f09212a3df07c48f7521b8726486a916c3c7245921561de8854a3e7010c8f951e38786478a35bc5890d6d09ee1cf827a8937169424d423f83de08fa121c1ef048509060f78240a3270f1c8c943e187860f822aec5a10ab90f761e183dc88930f1c2244443878e110a220c3c7088112562d284948927169424944998b4a126217dc39d05f50bfe1ce82fe86030e7418044c9879213221a7c39b069d0d261cd8348868f0e6c1a3421d83da0872122c1ef048946b604491ac855307c415442ad83e20ab2268c3c909a1132e1e484ca880f0f1420345178b46145a28ac5a30a29144e2d1851285f30e7417c42fd873a0bf2158c1f105610aae0f882aa855f07c4157424783de091a204c3c5081110161e2840488030f142004403878a100a222c3c70889111e1e38446899f0f24267450f8b46143a288c5a30a210ee61cc83b88acb16842b245618b4215822afc5a10abd158e2d08562a3570f1c8d552c5878a4b1294ec3c925394a0e0f79282a3d3168c8f4498d83e226328ffc39d23fd4b4e7ff84f120191f5e3eb81b0a5a300fc1e852cf8b8a1aba40dc81b10fb227443e481991a22062966c057039d4b2e35183d1254f2114463506fa0de4a9a964c26b0112090a963c7c7118d180630086faa58b017c301840881bb037406c802a87a30eec1e852c3a56e19c28a9c4e909c213c48a952c18e2616243a244cd87921332837c4e109e241ba8aac4e122a94afe27884e122ad1f4e41d87d2a57b056c38684b30a954aee38a8348a52f4a5c80f84db20454ae6290851b14e94ade32986510ba1233e46888cea56b4ad40bf817b1d3d4ad6749817d1df94ace22a846d1f554ac68ae84d722b14abe8b084df230d4ab63ad87630e814aae1dd803f023e49a41e844cd8d1e1332954c5a30d9e0fe428a52a7a0fe137c83952a59cce137c71052a3a27e137c89844cd820e13322a4c15309661522950c3c70c4e17428f8c04323e10d2e1cd834a8ffb20bc3fe43e588e20f9294fc5a30a614a762d085a309914a6e30085fd0ee90a760f5829ca5331c541a54f19a5323c6426b8f1ea533139426d8f16a52f13b426f903aa3f31e1c8fc52958f120ee2949c3c909994a462f9804f0c1a4a3e034928d91621ece44d87b2a5173e8c2428faaa513031c13352878b6e083c3fa88a6869b0e6c1a6528587361c541a652838c4e024412252818bb2183232dc65f0cb6174293fc1e900ea08ca8a6c51f182d26fe50889bf013228925b6cb6d229a11547cb527d8bb20f428a6c45916db3e9c2348f9296b31184229914c947f186c0f4807524b608cc8e287b6945f3b1c0a29092945729045158a2f16a60c5c5ac4a2f86160c3c5b64a2b948228fc515830d145d49ee3b187590dfd49e63bd8730a4ef00ec93852758736)) (q (ReplayFast.packedGroup 6 0xef40f582c101ee013c03f888d27ff1e843f453fd9802127c4f053fb873a0e7c9fcc60300be08729fbc03d059a050c9de53f58b86006c10e53f38bc207fc91591dca7e31fac0fe53ef8c8222f49f6c7eb03f14fae3f087e90fca473c3de920b085202842508640a7d31b5c29b53e780ee1fa43de80a4a7cb17cc1f553e38a9e487a9f0c18f07360e649efc73f07114f7636d84e90d454f6e2f491f0a7b3117c32253d78d061ab29eac39b073a4f4e083868f05614f4602191cca78b4f14050480b80060014119880b053d4f3e1cd839f277d4f3657f830b15c94f2e08f92c70d454f260c78740a78f1a141554d5987360e641c24d0da6420292647cc8f1a19355603a80a4991f35646aa82c1191d4f163dc87e4a7870e741cc939d8dea0c926b7c81b2739323e6478d6f0bb608841ce8399006622343f191bd27764f063368610a77f021411f53bd823e479444653bb8dae0c929dcc5f3276f013c1ca53b5807a4ece08f93afa3ca07f26b9c5f32501359e338839f07320a326acc39b073a0e64155898d0d0a359c6b984e105b200f42f281fd0fce23149d786d7064a28ac6ac53b18cee1a8a9d7c39b073a0aac33986850d4635ca9ccc51f27314eb61b488dca757305460084a113c14ea62638516a63b1a3498e41f7807a07da9d3c1bd0ac94bc68e8849908724bc29d2c0690f3a07f28dcc1cf144e46e29d1c16f0e3e15829d0c0d101a600aa9cfc6d106014e76360812f05cd4e6e1bb822526214e6609486bd09f54e5e40c8824a72b179c1e853898e56451a924d38924922c8a9c9c5730ada31429c7c30f024e1afc1735389a49231a431d8c30a707147c2908c48a29b296c8a68c0ea6f704e428b53738d7a1b9a5accb5916d9289e0828101039d288e5138633144546568ca915aa67b07641b4877d06220e9a995ca03093e3112984c39b02c6073a8cec0df0caa4cf289ec16306992f460b284350ac52ee615f932a93b708949c149ad842209ea19ac33527264dec9c7938d26ee4c242c58b25182e26b463089db0e2a0e040b192990e8e49943ae8bf109320fcc62d9243172e313c1b284b30cda44f24edd37b271e4e4c501938d26ee4c24630833517a2056c4ed835107064dcc5f88b970cc2125c0ed92b1250620c413d882104224d9c5dc49db97a24dec9c78b2527260cd49c689db0cc2125c941827d04f62fc410f821106aa2ee48ce89ff861629ea4edd37b271e4e349bb930918c22f440ad8b252726280c9ca9372866b4e4c9bd938f271a4ddc9848b25036e03845a5864d13b631844ff938917a20e0c94a82250e1a056c18e833517720a445cb49ff837e162c9cc49db837e030c2c589ff272e276c9ccc381270d4e5e112870d02b60994401882306664e561ad8b96a7274dec6335391825e1b04985d30b10694e3e9bd8c67164a4e3c9a580b30c6e30ca9a3c2430cb24d1a9c7c1dd188a1274619858b016603cc0df8192a71b319c50184a118894e2e33080e109314e265f88bd118c20d540ad9372a5bb036c96e5387836e06529b0c12f26c14e161aa92f3844a4bca9c1c29121094e0619983a926ff208c419537b85124dea9bed23704c94ca61c09328a6131614984537b850e0a043c38a0317e22c945a581db018e4d0c622849f1866162c33887650e8e0d441c08bd1172e089498d880110620e8c1888a7aa6ef4ddc501537982c64a629bbcc67094630ca9bac68526494d5e34286b2866b498c9ab8334a6e72f445928b4b26e31c349b15369a6d205a4154536f809a083a9b4c98d26d20aaa9b6c62504894dae15791ef0d1e15829b4c68d0ac14d9e148921aa6cb04e428a5363844a498c9ab8332a6c31b04172535f82da158a9aec42f26b71d643ae856326b306fc8e847d38fa606029abc82310054d560df8562a6a746f43ef53518f7e211a9a7c60d269b46f441f534b83ba491a9a4d14509e244aa9a3c62723a14d162ff8406a5c71c4c97153438f0e488a9a0c3f709291f3e3e78180a67f16ec2e486b2a5eb090c11f862725e94cf61fb8498a6770fcc20653398e8e4cde3b28670a66b0ea4999c1810fa220da998d2fd07a14cbe0579238a61f0544987532d82be0584015530f86c64c3a995c2f305594ca60b19284a64f11fc992c5e90d654c8e3ad87630e8d4c863df88bca63f1b2c3ba531d8d121dd298dc64f04c94c663069317a37a1f8a98ac71d06994bae1b792eaa627088c931531182a24c3e3838332a61b17a41f148bf917e20ca985c87b09f94c26389930782ca4b8a982c1dd0166491a981d1bd116d4c0602183dea5ff07f497ec7eb108d4bee38f8564a5f31b0409784fca5ef106423e42a78e32059c153834ea5eb05bc2b148e18f9e1f5a3e9c7d311c14bce0ad870d06653d8612c8f60a5e30fd42e852ef847e4a0c056847ca5db10bc2af46578cae19c2944d28907514bae3be83a8a5d305942b152e78c06101a972c1bf01e54b8e2178562a5c3178412c921325bf48ac32252dd8866024a96dc16f0e3e158a96cc3f309294b5e1f984990ed6145295ec1d525631e0c1d452898f8220da93ec087017d49de3c9883ca4e31f2c41b526f8c9e099a930c8711085497e0598192a4b721143ec52578ffa1f6a927c7a10fb149360d888a2a497195424c523f8bc64b2a911c6550ce148561f98514a3f3138475e51eb820e1a3c15751e18baa) (q (ReplayFast.packedGroup 6 0x1f626e6c30f062e2b7a6d5c39b073a0e7c229c24127ea08fa149c453052636866d085db0bb2348a6d0ce170bce351a149c4530526323a304d1bd0c1132c607e8792992b00d46444c6f808231bc0fe4b9b809e01a2325c03d02864e92316c5c90d5d18ae03a93fe852732c414994270c5618b46a382c31b7918b6a1393fb0c5a34a468a86770c9518b6a1382c3059e087c6d0462b9a460b0c6d3429399624fec1498df91c2e348c2f98c9f006607f43f191bd0c1a1b7410f8dc8852732c49fd862d0cee37743158d290526505c7168e230fd2115442288ca85274fec1498b9b1956186c6d78d8498df1f8c8de8d728c57377433b862b0c97322401a8c6f0be607ac1dd838f0c9634bc6d78d110c361f7441e925c8c5b32c43168d471b7a01049ea8e5d09ba445a316c3bb27f632546948dab03ca01049ea8e290cea13740fe87e10fd21f9c42288c511ca235c352941f0c5a1f7264acdcd1929445e99881fc9b9b4f542f983bb07360e741cf862b1a6a19d426e8dcd043a170c2e282b10042091c688803f03d2186c92d83d09b9b0eec1cd839d073e006c00e82b1191217244728247107a34440f48dcc8c5701040f285f3077607f488b87e90fc621148de83d1079e35cc30586950c561f72658ccb1280d38e60278e38a813050c6444c959b4e34540208c951119501e1cd839f280a509c68a80412812170c64a81fb049a501a64ad41919295026020839b073a0e7c10e801b192a50640fd824d2811509e1cd839d073e509615582a90b8a508e00e821ca80b0e6c1ce8e1d278e369a658ccb11c2e37766a38cc10082501472584551196211c3f5821f03fa0ad46ee541b810a091aa02cdaf1b3209349fd8e33009e010410f81fb1bba1fa43d98e39828601a2050c075014132c671c9405193e0a4c6558daf1962186c6494cb1852632ac5cd86730cfa32c265dd1bd0c1532c66d78041073a0e7c6498cb1049a07ec3f48845079e11a42368cbb2836320a5cdc0410776507c0f5839b0fb61fac0fd824d283a4a0c649429380820eeca0f81eb0832115430c941d17360a4c3ed94218fd607eaa0fd3fb0be63292a0ec76907361dcc1ce839f283a170c314821d003608fa5cdc455008207fc14ac7e9108a0f3a149c39b073a0a541498b9aa83b0e6c1cf824d0482324aa02cc891c734feca028df91a520104a0b8e2308aa0f3c42387eb1c71505e02093fb1b5e3614126941703f550169fd87730ec250146918671082219b422f8bfa8c9700d42f9804f077a07ac22a8619079e20f4423883f10921f743da864aa837153c04384cf088e00742e1821ca83300d4a0bc7e9108a4972a02c5f3009e00cc71c93538fc21fa43f188490f6646f498cc89d00ce12843054e39858222326d9c0330be6013c1cf8399108e20fc3da91bd00ce182c0728665051936be1cd839f0cf3189c04882468c9746f444e83950cfa19ec33c80690c16183432593990efe332643e88a288a7323c9fd839b073a0e7c22985b90ba616ec2de85e9043a011c00d801d048e0ac46648daf1c723a0c6e18d4d1b3a0ef42f981eb0066186c12681fb0fc221243ee83950cfa13d49498e629b5f0e6c1ce82b1073e091c6d78dab1a2a36f46bc83bd0be60794019861b049a07ec3f088490fba0e5433a8db29cdf07f4a0184bc9b5f0e6c1cf82470ee6072c6d78e6f1a8e366401982c30c3612640fe84450fc2392c8e7848500fe11442144e6f877a19dc0f5839b073e091c2f98e6f10921f746e6889d090618642228d889cdf22a49014e2d80660b0c4464dcd8be60ef44f34daf87360e7c1238773039638cc6948d850cda00cc161861b049a126444684450fca388c9058ced88a21902664ccc9194a33046448c93192a186c1de85f303ca093433b82c30fba1f840fc4c99a6a61832520d3170c15279e30d87dc93cb279c616445393ca323c229821f148130863e3812094834fec6528cc1193217cc52086d7239a322401685db059a4c62520d3fb194a072c3b9849907360e741cf8399148247346448013002a00b4021821d111a320c2e187e1088a091c8e78cab1926121403b8a618c3a10a24f4c7930fc207f24f3cc330a3e29924f2cc8f27f61dcc0e5839d073e12644f291cd0026005410e85c30889279664793fb03961dcc24c89e709ea114c3b4839b03820e741cf91cd0026005400b802d0086087491a85c30b8a091c158929319da15946d78c211c5203a44f284b313d1279e5308453191e4fec1cd877303960e741cf8399239a0f740098015002e00b4021821d093248d42e185c5088a091c1588ced1b5e279c295821f1456072c3b984991b9a3086074848513c5279e07489e694c3114c3b78c8f27f6071c28a8a61280a39bc71685f3009e0e5442987eb239a308469d802d022e2232a02c4530ede323c9fd81c70a2a0514530445388a6323a51fc0f7058a50149638a3ea80b175c1629404a82b21c442754138bb64c6698c888ca8231794a07c2c303f9503628f89faa8171e740fd5409847e35e2a03c2411af14ef607b82c12779501633b93dca80721cc3f44db389ea4a4c6d94453a7f60e6c3b981cb073a0e7c24c91cd0026005400b802d008608742e185c5048e11141588ced08a636be7118d89195634bc6d783bd03d2092c03a804f058203dca00d3ff03ed33b667f8ce719b233b46418ccf19ae) (ReplayFast.packedGroup 6 0x2d545ae8b310532398a0dcc2b3045606e40e08b5319be33640c880410bce0aec12b81ff0fc21fa43f587c70fb5081600481e707360e7c10247db81ee0eec0048a9505be336c5b08a2d06521f6c66b4a2d87362d740898a2c8fb700240f3839b073e0e6414c8357165e081610282030fb61e4c309806f048d2d861ce8399153220ec2738d05273a33ca5a9c2b304562d4c5b082491a312d861158da705760e6c9e78b611b0134669e78d80999f05140344b5396a60e6c1cc82d316ba2d9c1aa8ad496a72d4c2788dc305a6179c02081fd0fca1f8c90591bd199e092468c87230c364f6268cc0090d621b5c8d78dbc999f4f3c6bc4b5380120e6c1ce83990576333c26f84f109da139c68c82df16a534662f3804107360e6468c82570c3211540ff87e5241619145668d3b86b22b3a68ccd191b5e38cc7288e411ba216ec2e486f50d6534666ce8d8d1af6364c6c88d890d0634d437a85bb0d65345637a86b0999f0aec1cd824916c30ca45664b5190722352159c22b073a0e6468a8d23199e0acc68c8b6116a213c42738d4d273a34ea5a8cd1d057a348c1dd800907360e741cf8399279e34441948b2d16a208146d08d471912239441f91bd1a830c9436b860c9a6b11d49f14cc18dce235441c83aa99031e041d54b618456345469182b31a32333c1cd8399070e0e140c787690ec21d0401f80f719020e6c1ce8399070e0e145b08173108e1f2408e83250dea32240a28d3a96c31cfc6a0846911ad01460f3807900a20042159cccf16c234546408d1d0566002416f839b073a0e645a9cb5116a60d545654c8187360e642768d411843063c1c2462d8b7618b254ac39b073a0e645a88b5306ae2a525b0c5df1a2a03dc15b940925551fd63fa8846845708ac6408b61199d2dbe3c987c296c34f541cd839d07320aa415580f50d0a2d841c3876907361d841cc93c907092d866a68d351a4634745b087690ec21d0a5b0c4f1007e0e6c1cc82d70e5a47045b08b6f118e0d5c6104c819902175c2f18e16990332042ec8e8299030a3ca02422b9b42475c11593d51cba3a0c16c84df01f2320402081fd1982470a741d1fd1d0533063f487c7023e050c6605353802e008405d53318c36190290ec01b017548661e9920d0c81482600b8021017d2e7618783171739470e16c91c2a3fb0e6c1ce93c6a3af08ac70b51c383fa19d427080f9078200240f3838f0fc21fa43f3886b0f8e231425e84bf23da047c35186a50a3e1af409487050ae6054c0e887790dd2475c469804d105e06c43c9807b0a99470627086752411398e102822f0fb938ce1cd839f2835388e02680689bf31b743514d2f801232961008220966f01044f3d331111908ae6528041045622343f4884513ce13c41e849e7808222349ea839b073a279c9e38e6293cf1fa442284df07a108ae6528041077600242fa93d503ce0e6c1ce839f05b20aa415580210ce6172434282471b3a398c26f89e703f60f4441e87dd045208ac59b49e7877600240f389e6994b0a3c6528cff85b25012652d3d51c0a0f0400485f503ce0e6c1ce839f05520aac01086730b9200f4123888d1b02279e4f387e099271fac4464c8f84b207ea44ed22b0c810a4e0278d2e8013227467f85db0012324c149829583f61f8c8de8ce685270a541498ca508e6324c004889d19fe176c2258c8f27f6388c33686191b0b1904a1088bc994b324c004889d19fe176c0fd87e3237a3294673c5f324053296649889d001233fc2ed8c8f03f61fa43de87b327f63294673921901d2002c0334c9399fe227414a8c93191e36ac00485db27f61dcc3b0839f073219c414680e5049a36146d9c5f3009e19b4655c067251a182a649c89d0526323c6498c8308e65072649cc8f1b5622741258c92852b00246558295193e33fc64793fb1bf217cc44e85db009e4d4c0fd42959956002444e8cff0bb607ec44e8cff0bb60a4c2258294995700246558c8f1b56227467f85db0526112c1e78db3049a324a6d9cc8f1b56227467f85db27f636cc1268d849957323c6d5889d049a3602004c89d006600e40208cff0526323c9fd8c9f190632942398009195534be24283ee99ff22746478cff049a470a67fccc1243a33fc70b8d2f108e1fac8e0889c99ff325467f921d191e4fec7198cc1113a00cc149844b08e6392c24294291b3201fc126842923fa227290ec5e11139470e6d58d989a5f2274019829308960f3a67fccff113a330412c8d2f1c9601dc90e889d04b217848e0c03303f534be44e8cff04b2178466080331b5e36640fd8075243934a63de9218992b186c30c8d991b5e392a44ec89d2855202e194880a8013121400491c323812276a0b80010526323c9fd8d471a523254691889d1a5d359e3b987611acd505ea1594170526323c9fd8dab1a8e34a46918d111912013c44e542d8be6182aa15cccf0526112c6a38c8f27f634a4a148d1104a6186ca1354299b56323aa13c5d50be619b430593030c8134be6d58d10913b112c2398d2f0c32121403f889d283f470c214541980260f8a3fdc7fb0f7a3552a0bcd470bb20a4c2258c8f27f60f3c41f91bd108e1ed441e88491a52322498cc04f0be64c62a03c68325254fce39793f2a7ff0a540fe4c95808232529fac5c9048d37fe03a80771b0236bc6ff525b859e07f2714c03507a249040334ddd90a2)))) (q (q (ReplayFast.packedGroup 6 0x45ac202846701d219b424184a88c5700b42e9825903f61fa443380e90b760054222848308ce48822a6c0f90b7a16ec2e985b90782412c7de8f2904b218ac00992130fc221ac8d881e501f200b400a83c10a9a420c026879300ea01dc863917f088e14e435c825f041a16bc2fc84c122e613d420346b9802a090a2a6c01324261f9c40f87e90f8e1f8443581e501f200b41e08cdb043a0b7410f912502860c6408d831b03aa1e040bd8175075220d441b88cf105e1b8c3a886bd0d721aec26087dd0c32153266dc25f04d223448634cd98b1a05942cb4cd78b1a165c649c1650ac9320e29b86c70a5d2dce13482428ffb18643368cec87d71ff41f54a838bea013410649e7866e0aba46cc0770c322362439c61b24ae2a523fec5bd0b76174c2dc802d002e005400980f913ce19d44398a831d122cc47568b7310ea21ac3e487fd1186320c1628ea9055e0c9c19b8a951d4d320e33a91ed0d4a23b40b987230b2e3ae25b9c4bf0a72111c759845b17ed2a0e33a80f90782079416c8a8316e612f425f84f50a72101c2238e971d3217cc30c853b0b6e3a7c46287c50d4a47b42cac72302e616525b9c2d9192621d2541c2d90cea03e44a492130fc21fa43f3886b0f8e231425f91ed0d4a4f74476853902e61c8c2ca8f1e90e716f42e9887315052d562f9804f07dd0a4e2f9829296630b5c8e0817b118e1f1c8f64a958c36094c93f4a8395060f0433a8a9516e52cbe38a8742965b17d49b74a9585b20b5c16882ad055e3ccc79882dd05d20cdc7958f2d03ce17d4026861b250d2a0e5b982c505b23cba4f3c0f90b7a174c2dc802d002e004c4398f431d46279c7b9867d05824ef40fe81450fc21f8c7db886b237a12f427a84070a663e8c36b8a138be618324f3c0f91e864fdc7c289e716e527a62d7920293cf0b4c15682af1f220b7417483371eae3d9c2fa804d049a083c15981fa9267096416082d31dbe3c041578327066e126c76948d988b610a220ec2e905590fae2de85bb0b7200b400b801500260fac20e88731f7918ae0f2802d002e0b0416982cd11b243bc8a5912505d20abc8418337009a431c31581fa883b03e42e9802d0cea10748218fb503ca096416c89e7113612fc3f487e70a721f1c46291ed0d4a23b40b987230b2a462a20ec02d002a004c33a80f90b76174c2dc88731e823a8416c89e91266279c25f8539088e3ea420e8bf693cf0b644f349e981f2013c7d0840709ea39ba4f3d3f110e924ce16c81e50cea03e41e087930022230c43a893292fb1f2408f49498cea03e40f2825905b2226c3f087e710d62314499c4bd0d4613d436b853290e7119c5fb449b8c3607ec92a927e87d7146425883eb080e13d48f4849b1f7a3a840a28872893703e449981451e52126c75d493381f221cc82588d9123349b490948d985820ab4877487381f219d425e88750f92047c16282d9055a3fe21f5c3eb1f4240b48b98f0d04b2051446c449b8cea079412c84bd2806226a1f5c4f70a3212c44be8bf7180629640a28f291d763a8422d825907d61fa444d43eb89ee143c288876b038a0fac2228a59028a3c4a1f5c87310a2120c24d83ed07d6111c00685af0a72130244fc6d326f51f6e02081fe8bef00e40198e94871f03f415d829f053207fa196c29903f90ace3f787e2845b179c02081fc840b2d4437341b9856608ac0dc82051b4e00f416080f70fb608b419687e11b4207f2196c0092362202414e85af041e013464f42e38bca19dc0fe829d053320243f0422d856627a47058cdf279e36041158da7058200f463d800903ce0e6c1c7839f07320b7c1718dc9045a246470e86f512922cb45978b97065a0a643c086e70bc2186c46681fd113e1f842fb87dc92334f3c6c084ef1c22063c1cf824d1506044c509422d8456369c00482df1b92337c9e78d8101ee0acc160803d06a2079c1cd839904064f0c70e85e50cee13bc0fe8e110fc21f940c7880924160e2414f8723065608b4112822f0f2618fc48c89e7126527a61158da70582337c4f4822b1b4e0b041cf8b308fb7337c1158da705820e7c3ed8b3113d34f3c6c0839b1a322d723edc39b073213a42728e1d152a3842102c1b9056608ac00480410bce1f6c66c82c101ee08146418cda840b081427684e709e233e46798d591a0908161158cd913d2335c07b82c10bce01041dd839b073a0e7c5aa8b5d16620a640fe87e10fd608124f4c0f7058234bc4f447a58f4a20c24f4c00907360e741cf8b5516ba27a45984d2f81ee0b042f3804109da139c2788cf919e634146978cdb1ab31bd49354d2f8012320e16f81fd0fc246c4404829d0b5e083c0268c828fb71f6c1ce839909da139c2788d59031e39f4734939d1a5d2cde0ea933493cf07543c193348fb74f3c2f380410fb635e416089e7279e36623edcd7f0fb636f46e182d9166d35fe1608d7b8bce010488b49e9845a27a259bc5e7166d35362f3804125fd34661128ad493d3179c02083bb03ce080c4f44cdda75e0482516c0fd14592d862f3804103f51f6e12685e700820eec9f08b61058207fc3ed87e096c3179c0208db908d22d4e90383d2952b063c9ef4a2d8cfa12fa0dcc2b3045606e46f18cdd145a4f3c6bf4a2d8082179c6d282c103fa1f8c8de87e524161fa442283bb0012093430d93d91be617d48f047db8012079c1cd839d073e) (ReplayFast.packedGroup 6 0x312a6dec3d325fa1f6a4bec97d108d36e62d085a51b4b024431384489b231a141574d0588e23692675c0e91381298e39f8590941b1c8c2c849bb803602da3e1cd05039a06ec2d087c31cc2283468180f3198a03a44dd84b3137128363e18e611b22298c23b8a6d09be386a3e1ca631b221f0c681847714da33ac70d47c38b424a742e485a50b46132c01084491c9e0efc2e2801d24a238dc3418e87099a370416281eb01ea364450687230b2205cc01b807702361f0c3c9804f198928365068a639b2234142d185a11b72298c52f84b31cc24a7426686831b823a1c1628a329b7316842c6858f0ece1d7c51a8e1b1b4a393c22d8d03031e4f6c3a14da58b4216942218441002a33b62dd91cc946b33b422a8e4e941b36443b8875f0b4a29f42c5867114da33ac70d84771b4a283408c8a349b4b07340dd8a79094203cc4de4d9d866e0e1a6c8cd911a95364e3b3875f0e81364673d8a3b058237046c68e6109b629b26c6c5a30b4224ca6c4c01b0891360619b838496a701045a94d7fa58e1a926bcd29f1ce534be34286b49a33033c98d4d058b4629d267cc0411a9533ce934811c8c9f033c327937c99db16842d2923b08da340a675c4f109be3a1c65b8e6099bf1ee43d748bf917e1cc266dd40b00d9331e28f8b90996f1a0c94e4b318322163a501c5a3259627a636b853092931bd429849338792490a48cc6d7253d23b667592c519a9231e38f816f069923062ef92188cf719ec383829e9157017c97348a38f161bfa380c7870e0120be9a6860a8f7706cc97247b7a81a280a30bc5d727b916de029820c8937096444d43e990460cc214ac2c505b23aa202ac02d09620a5422585b71d7a015493384711e2a09642f081fb07b701dc30c93ea80ab16dc75e80f9052a112c016801700aa16ac339867d1dbe0f6c780825909363c542388f27105e1edc8e282af064e0cdc1f4449b80ee16dc0168ebd00aa16ac33985b5052a112c00b893309350fa654a8ed287b709541ed40558b6e3af407c8295089600b44518f1500ee015478082d304aa05ec05281210f8a1eea02ac5b71d7a09642db80551da6228c14a8f1500ee3af4225802d002e00542f0861907d2126e9f5921287d30b0476f8337055e081e2e4824482ef12144f640558b6e228c78a8cc719963af407c802d002e0f0402a82c109363b7a02ac5e10c3a092c03b81e501f20f04909861711a21f840bb817510d61e4c3ee8207097a04b406683e900aa1f5224dc2cd1de2092c2f088ab1d8a0ba41548327093522ae2f0824b00ee07948fd82078c3a47143c987dd040e2302451c5b71d7a03e414a844b005a11c479382590bc205f41ed8f010c2e0b0476f882f10e71ef4902482f82fa3554769880d866e4a0a30bd1e7242516de270867501f20a540168017078220342e285ed0c2e17745988ead10e620bc25e886f10e221ac42c88c311da3ae42388eb30c3223642db848503ce3ac43018ea4905f138433a80f907ae00b400984f5105e230c46391cf0f8e47b40be8eb908e2228a417c4f50bba0f5c016801311da20bc75c87c308e2473c451ceb311b2120c24284031d6121ce2ee82c51d520abc19383371d4e07a4439482f89ea1a8c08f86d70a3e336a30bc5ed09c219d407c83d7005a0f040f282d90bca252490989190fc21fa43f3886b0fba1f1c46284bd097e185430c861723da23b435286a30b3a22ac393851f0d7a20bc65b88a2901b138433a80f9052a0f5c01685dd101a0b6412c8949242624643f087e70fca21ac462920b097a23b4351851f1e423c7c23887fd1e21203675d802d0bba2cc4756829507ae112c04b8043002a004c258866d101a11c475c872b19be22ec2d4825313d23a9a66fc4e10cea03e446288710d3e12f436b86db09ea336e2998eb6901b17747598cdb11b2216c8e788b50ffa094c4068ea699b7120c24284051d61203675985dd16623ab4270867501f2203443884bd09ea101c758848519b608fc24b8bfe99b70c9c19b8ea9058a0a7a4f4c47d0c4e4a841228243067e0cdc136869113d21b2c20349e9a592091424c93a308911fc63c586f90ea31dac33846b9875a0e1a315c6db0a451536389855c87d7176c0fd43db85a605ec8f381fe852b0a54270846718490cb63138446852b025c1ee802d1e523af412c8467065a3c8c2058f0f0baa0a52196c4d71619025e021802d002e005400985b90ba616ec2de85e907b60f641f584db09ae13842a6809723f23a8c499825924261f94905832d0b6a119c8db432da4261f8c8de87e524161f84435825901f21ff478a84470a72130427a840719ce3c3a04bc013002a00b426d84d709c2153404b84e10ba63d0c2dd832d03f61f8c8de85b913d20cb40fd87e110921fa43d987e3237a4c647d1840709ea1f94905886b01f2130429c84470ffa3eaa196c0f9049a095c7b38f91048a0c9c19b832d1ee50a6614c829e812f005401684db09ae13842a680f90b760f0431586b904a6096c7f4901b048a090c193833704be09a47fd8fd503d619f42fa804d041a1fcc3f887b30f42203404b829f022e019235cc46716050cb633e82c1065a0a7a315c02d09b6135c270854d03ca03e42e985b9078209640fd87e10fc621248de862b0d7217cc0278a13072a1e4c36b84f500ee14cc8bd46b9805a09640fd87e524161fa443380130ffa)) (q (ReplayFast.packedGroup 6 0x168c2d28d7e8b630e043a244fd881635da171cca90066176c2d185a50b62340c2d982e31d0e138426f84db19f213f49628d61081617a43d4d419080513f66fe8e3113da4f6c682844b11da389c12c8c8f00ee186450642e389fa168c2d083c9248632dc265929d1d8a33e400e85c5058613bc17184f124a238c416e8dfd1ac647cc10e88ed04be09a44688d868b6713f42d88d03195216cc9fb87a9043e356a27ec0f901ee13f4743868f1d891ea66b18ca90066176c0fe87e3237a1fa442280c50b460f443068d610dae1b6620585348b6716c468182d9059a33e47348d5a8b6332a401985db0b4616940a285b3277a3b146c68e870cd603e46ad85b127660b4c6f3466b8bb60b349fb800d0c9516ce27484d718f916c62ed80c5240632a40a28033277a3b146c68e8701f20eb445887c70f660474036817301ca0e1419b8f1f1c35151e52081fc89fb168c2d080f501f2134474344bd84b21ff20a0c03d246103162fa85f31952280c2f985f5018a445c76240c5818a3c3428c85f30bea1d7c3b681411ab61bfc0a486e114e1050650185f30bea050473e8cf88283280c342814105a637020a0c5f50be6363474380f9018a051401885b10b6617b42d185a51b9e4b149288e8302823574023801d0f5623b43c982af00ea0cdc6a941418bea17cc6c68e8701f203140a280311e1a16c42d985ed0b46169496292511d063574023801d0f561ed43c982af108e0cdc4728d5313e201fc7208d72818b17cc2fa8f1519f2340c6d689f1006a280c63885f10b4e16bc2cc84f1058a0f4441e884710d61f243da8ec51b1a3a1c06280f90f5103162fa85f31e2a33e450182c51d8a36347438d031b5a27c401a85a709e20f4441e886b0b5e042c25f81410be617d46818dad13e23c5467c8a0309e2042c0628c71027a16642f885af006a169c1e8883d10d60b147628d8d1d0e12f427e887f0f9a21ec41f91bd0bde151c45086d90cd61842762c5a30b4a3b12062c0350b4e0f4441e85b10b6601243c980c51c513c562f985f51a0639a478a47a9897a12fc08e815300da01a40e9804b00921ea427e4f158be617d46ad81430be617d478a8cf91a0636b44f88cb71d0e137c5364dad940617cc2fa8dad1ab60b346e04f1594060b3c6e04dad8bda3c8c50185f30bea3c5467c86f50bd21acc3428dad222f0b046e04f15940639f616c8dc0940717cc2fa85ed1e2a340c50189f11e46358c10f8e7c9e47168c2d2840b0801280e2f985f5140613c426f8c7d9e4633e2501c5f30bea3c546818e7d140633e437a929f1a05280e01f85f30bea3c5468185a70b5e280a638c5a30b4a31f49628c709e4732dc7434f21807a047a6f3cde7258a357278fc7710ebe19c278acf0d17153c464208f0fa41618f2786c5f30bea13a467c85f30bea32dc26b8e869d8b36b49628d569cfb39f42f985f51a06356c0a3876d0ebe1bfc3708a7a9d0f168c2d28d69258a38aa741d251008e01a2654c5a30b4a32a49628c909cfb17cc6e085a3253e14bc36b8e7d008200cc4f8840b195139f62d381fd0fc646f49e04e7b8ebe168c3b686fb0a61373e10f8d629ab7168c2d28dcf258a356a476c5a30b4a23b2739d1b10f550836026860d0fda08326e0c5a30b4a3702737c085048539a637a929e9cc71ed44294e61889a392272ec033009a4e92663ccc7147539462d085a5010e1122727c04307c539062d085a508e648ea71bc573189538ce9a692809c5f1cac34f4e1d809a1eb270dc771039a385e146821f04f5384624281149c17175467c87fd090a378e45a91cf11b128362d087e90fca1ef45064ddf8baa480a506d20b014a19140b98a0c9ba305cc2c84a698baa168c6578cb500ee186433687fd116a473c2158c4d0966316227bc4f714d1370e2fa860a9b8317d42f98d7f9a1e4b1469649ed8b4227b439f858c9af302645894d778b4614ba2a5c48501d2152a6b9c5a30b4a17d42f98d65258a389a6a5c6d71ae527c62d185a50bea17cc6b092c51bf9027e4f8809e9a07168c2d28d6b258a38ba67cc5a30b4a35dc9628e3c99bf35b49628e30998b16845904c7f807207ea598c53b14591f6e2f387da93cf1a144f34a359aaa4d4446b49f199be019a4f6d3db0376070c2d08b308f8703a4242854b13d901463e180511ce60514662405180a21f0c2d18531198a1bd40a18dde822b014c2fc83ee80a301442258115146a386a41dc6751afe47b208ac051022a119c681405180a2386c41d81159b9239ec08a8e870ece1d7c4f7c7410e563142447c5bd239920ee6628d0300a2386c08a81cd037603cc07489f68cf7168c2d084cb253a00742e29250822b0f0c74387c30b46168408a84e109d213bc0868e611ce639ec921929d099614bc6e085bd23e6005c20581eb07ca340c71b8cc51c9e0ef40278077090a1e6c42c88d88a97168c2d085a513de12cc4f840519d0e13c467c8e870bc60f4c42188c500a219d42a586a305b2352a2a5c7c31d0e014433a85e307a620f443580f91af212f2028cdc31d0e178c1e98843118a20f440488470f8631fc2d185990b4239841e492431b8219dc3e485e307760b1441d80f70d4a1a8c0e881530cf60a7c14e85730a960d8c0938889111e206441587cd271e014498847a990f61ea26bcc6d70a3e35e26e4c7670ebe168423b858d0b1e063c3a14dc38b42) (q (ReplayFast.packedGroup 6 0x1348b5524d8bea2a0c3f6c7ed0c15490e14a8ebca47f29e42908c4ca46301742838406a4430ce415752198ef21a6437351d78d7e049c92649bb802626ea572d1d715ca0c1457f5205866e2832901c51f163d47f61628fc0a3f7060c05b51f98106060c05f51e7809e38a28f0c30d142d477e0188eaea3af0c241898adea387063c05e51c1a51a019a8dbcad5163a1a6458d518b804202da8b9ca2709a12a3608b8a8c814f1bd429b40a3814e000c051516b806a019c88bd24111953e2623a922c95e709dc3314ae795ce0da41a98af295cf2b9c1ae8b009e2b3e2422a8f869e1b117c2338f349d8b021405d4e1b902a386a595c69d0d362caa743c2eb1d0703fc1564e7d9ce6019a73dc1dd0321395e01f84f10cee48fa722c6771c7303dc14f4e2f82060ab2716c82f079d389e07b88d09c3723343734e0b811a090a701c2770481019601980649077138441d4dfd8bc24fba1c7c67d071d0f6e22883da9bf3187c96a42a58b9a0a926b1c6cb1ac537a62eb8df89923076c6484de78bba38ba325c2cd0c952ee602d8bb89bc70b148ef4c37a57230da52cc5e714b1323e01c8c8e884700f42114dcf8bb24b42380c39b0e01126e0f2849a99cf175467347fd8baa1ff22a4c56d0a91361e2f38d86995f04d46574dc986d64af26e0c03307d517de02085f69b7b1b2c9d44bd18b0e2f426d6c1d525d5367e2c292e29ae3161c98348e78776239a472c3bb11c9226e0f2889a8d6f168435b4421884235c26c3c041079d35fe0f881ef1aef0e1c6b9c38d02c60d3a6b7c5d9119535b6021847324f935ae2f384ed14b1264627089909ad3139c1e84d658a9e111a6b1c5cf0b9a294c01583fb0a29358621980db0929357636993649ab71afc1724d5782ca15826a9c2cd05a23af26a5c76b0eca1a4495b4d038e2e340a201c05d0805343e0de81b50325340e0b284c30b0e158267cc61f089133ae2c384ce99bb17ec2024cd580b2073a657c21705fd32a616982bd1fe932461d1923711bd31f60ee80d3039d31c616082d921bd31be16082d921dd0196a05806498b74c741574c398b4a035c0e74ab98b3a316a508ca11022e2ae261bca7b0a3a316a5d4c6270122162c2c4844694d319642e84a59808236f2506c085048927fe3ae87650e8127d63c286f893e3077c1dc49ed861a27fa4c8c03d05b220ea48cce551b72367a468c677053921de16c82c51a2d1f362f493d0883b1a1420e454b8d0a1aba279c03d19b904363b8875f021a19c43368c4c88470b340fe4421821a0b8c2118d6109e617641e8883f237a10846b58d4b253d12de19b838a88471f346b4854b021a0b8c6488031096e35942ea8422896f32440e681bb038634147208d6d03263354079817d19d5108e02783bd018a168c2d085a5090a264461b8c3916aa12dc429884b0022108c3ef47cd821a10846b582e30392168c3b685a10b4a0f242589243060232dc94e84cb1cf617240108303089235942428c3717521b040978d6f09f51086210810d0f9a32422a5c5a30b4203e407b8d691266355a279c0411a1d12d69ed8dc8884310846b282e30b4a3c7c336848518851086171851907ce1084682840c88430b8c28c83e7021a10346b681bb0386390466a819302fa2ad2086c10d096a108465b84f305a60b342a58e091b96135c7348e0e8a9732dc27384ed09be395c72d8deb1ab23752279c421196e12d42ed82e30b46152c27384df09e6395a2a5c421196e12d401e85db021a382426b8e0f03fa24643f191bd0bb603143064421896a00f408682e3018a168c2d085a50a96388416c84e11c12132c94e80f5004219cc2e484491c061084651454b896a176c08682e30b46168427884e7254a39dc1e492431b8a0b04279c9e918dd10862ed81e5077a013c0fe87e110921e4c3ee842116a912d608684b51a4e13c46a844b5896a12f665b8d38896b043417184df09ae383c1f385a3072b1044297410d821a16f42f4929d072a35442708d38872b0b8c08685bd253a17a452c8dc91a0a0e542708e551a12096470543958bb633c471f84851bc612f2086c3cb05c607342d181bb0b4216944f891f11a0a465c1ca8cb70996005c8e68f1f089603cc25a810d19a6234469944b5a32e32346438caf199a07942ed825907b6126a1cacd050ee21d7c1ca8c8d196a321c2708ccd13da112c338825914d10e568cb8d05079607340dd810d19a634cc2a58d38821b013c2b383bd018a07942ed810d17364a443d587b50f321b5c42488b30fc62d541ca860b03fa146c35e877f05b20b4c166810f0dce1e4c469887709e612d43ee84211caa49ac6f4410d8bb607940628145022e04340fe87e10fc61e4c8de860d0dae4a7c722807719ed27c64fa8a0d14b227c426d8d39196a176c019804f18e201a40a18e691ba927c64fa8a591a8a176c4f88c718f6a22cc67349f19cd227c252cca591d02138472d4a5989de136c7334a0d8786168c2d085a5248632dc265929d004217242248a5909de35446668dc51caa176c01982c1090a28340fe4a599a8a3a0465f8e491b7612147168a0d96aa214642887e893eb27d465b8a0d1d0213a47364a0d89de139473b49f593ea280e27284db1cad27d672d84d71cd927c66ed8cbf11db00c471c48d181d2121433689f48a9703cc2a547cd828a2962171c2e30b651d160a28a6c8b67) (ReplayFast.packedGroup 6 0x537e805824d212d5376856824d2049536e2ed804f0f4539f60178e7ca9b3094c12d8fda9d1b53647464f619ec23f8c1298f3ca9b3094c12c8ea69f4b119c2288fa4a9af127462254d588e25142530c07f14c1534e2f294baa30f135c272918680a7014c92754d1a076138482454cf8bc6412aa66c4770e81532e3ed92fd1b0d53263a193db0e8d531e26f84f29e3b142c2b24f059e0a13c426f8f1c9e0b3c242708f04a98b137c81f54c38cee1a92a60c45f266552fe33a86a4a03f407c270902680cb013403254a7981e147452d435786ae529aa5ec659243e519a486cc3712193a36746824d1d1152ee02687a29ec309347b054b9809a52da13bc277288952de2f087a2a96b050c80347a380661e8c0fe499d89160302486c90d13394956465803524a951fe0f8947ea967013c0268f4ca5bf096496f547d8d1e51f2a58c5e103f952be42488a919cd52b62429034a9573b1c1268eaaa11b42341268ffea9530c5c5324dcd9b9a28628cdd19b1829529e0a88b36a8cb519455f51e19b9a478451254a584b2402aa51d4a3186550ee5f8943b149d528e532852118495286336949f9f1e096480c490da7062432a4ec7730ee2526e51384caa933006401180be974b077407949ed974a27b460b54978bce4942a3cd47914b552563c183aa90e7179c4395493976e0c2c53c519ba3362fe2660c1ed04412a8e6608aa306aa2a3a660c36b06ae2bc24f6c7810dae1afc4f68cc0a5734e0c95c8a6ca92302ac0588a448143092c050548f836a0714079548d882251aea35841689f31af427c444fa91a11742279126a91b44d4226912ca917522c1ac836f1545522e5e98357158151d63b2816728ea0d3a973c5fb25cd38be1a68e2f0691433680382c121990fa61f48d5a90570e4c35f83090522229c40e882b16db356c0d2c1a506612d665b6846f16b12d465a89218902f47ac44f420f80a6083a1f4c3e9102d4aa695485d0a9130fcc28b5487a1e2115487a4b438192031c5a15485893e310aa41cb5126e5520686482c11ff951fea3a802aa59b1dcc3b8945f259a0872a3ec107099d51ee1ff8060a817502c0345479982e1484603547787ee01829ecc7650ed64f62a3ac7730ee203fc97254738a6e0092a38caa5177e0d8c5f9546f89fe1042a36c5fb081151ae1f98530a8d31a14156546781ae1252539c78117dd28465398a10a8cb1274559546381a60182102c6bd040951862f0864aa8bf016ca2050e7a1ce410a5b5ca2b0049091e310824694a329445b5545d81a604d403054558b7251529bdc01f0036004c10b8a4500c129ce9bd811914e128de34d8a3714e5516e52d8317182d516665782a4a7e34f349f84c1b8f06306aa2bcbef17ca12745ef54558b76198aa29c57b0ae630ba999c5df22d50e9e0ea836726660e9aa20c7730eca1dc43ae9440a8a3187c222544f810602040e7544d808602da907c7730ee250e49ee920ea897004c00a80e2a893040c19c82a8a88f016420254458c42090aa21c08d039d510694d821ca87f283c08c8a3aa87b004c00d80be805300a401382a7256d50ee2908be6a87318841204b7f8c6a18dc5bf5335824e4cd2a1bc7650eba1d0aa1ac1f106012b7e1838ade874f07541b383a6a86717142e48662a8630c445cb542f8b1627faa15c6af0571382e1a48e0b069550a6a148300840b0c5c99e869904094fbe59293ef162d50a60de834ea84307b40f882faa83b1884737541b910e2292a0cc0330f463702534c65d14d1505e3bc86970dcd503609c940d113d2a1e1ba8a86961305bc1c44b059612286c2908b04a81b1a3c18053cd87920f142874dcd9b9a4f32a04c1f107921a3c2e84909920e24242e84945928625142e8493f927a24fc2e85403830a02fa9fdc2d720894fde1628ff4943f2a1450a8a09943e046450453f194a614529f7c52114414fae34186b2a7c7038c0e753e187021d0a9efc46f1f294d9628a93650a1d4f760448242a7b315940de8516946f1a5c34c8a36a7ab1a745cb53c981f213ca9e1c58b0e8d4f060b285870ac54ef62c492e8a7670cdc12053af9682127c5a153a980420074071538f82720c02097c12f09f52a369c78a8d15394e3e0888ab782262e32546c117156d2a169c78a8d15094e3e088811315a931be637938f20954e9602793b92487398c0334295852a490a9c7c2c505b23fe29bec37f055d4dee0888a109873077461c53658266133a9a8c16103254d360de83008f33049c6ad47978f321e5a99ac28f1ab53fc62b1855d02d24a4a638cc711fe14c6e9628410a62317cca09530780820f4a97fc04f238250b2975c341039d1ba635f830f0dd1336e0198cdaa5cf0fcc33152e58206073a971c31106162b2a96ac16f02ce133a965c8a9236216da159c5b7056607f2963c13905fd4af61c0874690e701044394007916a22f48e287eb000e07ea2dbc5f90b6d480e9018b24a0b70b0482d50e78582439a910c103244121ce9038d86814300e443980a0a3ef00e443980a2853319dc14c4ec185823b0214ac29505823b7a76ed1f708552ff601e81fa97ab0b0476e4a5985b213c452c4a5794ae2f5418b8bfc97eb063c1c64a5194a20c545fa52ab88ee0f7a7f8d02f058a3fc28fdc08323f54a1e0c78478a4ff309c31a8c28a4db16143a0523fa47e319a92bc16f069d4956920806ca4a3))))) (q (q (q (ReplayFast.packedGroup 6 0x21948e78883084a149c2718e468b7f12ec2f5849b0b0216fc36d85191572224c3158c169573167c2ce8c3f157232b632a8c8b8f1619c2315c4bb0bd6126c2c08519084e16ec31548938f161b1c37c462b8b3e10541f9922d183e114465645bf89361464336859f0b3a305462c9509188516062c08cb90cda109c2e085bf0b76167c315844b08e6129442f91cf084a32b2315c66d008618ac9f28ca710b7102c1ef462b8086167c2cd859d109e21344388863094a118c2288cbd195a0f7c0438f891a6a4674659802b0cea03d426045818cda1604a5793e48b0332e4653840b1829149e2ce862a884f167c2cd885b19a219b423384a510be219442491cf1106225c9f284271a5634c42938bf908e2350c395817d0b01149e2ce840b191634f436d81450a4d216e2de85d310b619b44498017012e321467782d9252653cc3f087e3109246f49f2861119d21b6c27f8cf4912719b42cf82d911260f7c22584a510d21faca798c849127321401994b10fc21f8c42491bd27ca184467486db081633d242dc5d3094f167c336846704b21294434886110ce1fac45b88b1242619042d485ad0d32181a24dc4bb10b634046a4849b08ce167c3f48867094e03a466148918b36161c608485b8bd635242e984bb0b3e166c0218891089611dc2398e791c9a1cac212885b10ae473c44b8861116a160425391dd02e6039412686471b3522462f580431a9216ec25d859b1cca05cc7428d4f1cf21cac449858100de021c4488e4d239e10aa6a7c18f1a9e37d43968c349127167c2cd872b0b02224c430922f094d3a160b9846308a239e47268d35031e397c6fa872d132139962f580430b3e166c05f806f010e393430c845107e2215c4308e65094d39fe3368e189ceb138425c45238b3a1b6c27485229ccb039405e485190a24f92729c0e9194138ee04380ba9c3f167c22f95349bc30b64a794d758d3618426a7c59b0b1230ba213c59f0b36109a683c54f1c9a113446595331079332e2cd8c4a8a4b166c292488189ba0f4493084b98b36167433a84b88a4b1cac2be44bb9aea12ec22f8e1e897712ec6ba844b08ce4c0468344bb99963a146ba844b1bc2399425d8e75081654c471d88530a4a013c3da91cd0086341c074952a8a4b174ca948d4e897716740a284d70a4a12ec43588809bc335d46f085bb08ce118c2288d071cfe34d47294de19aea112c6f093d11a0d37862338d759d0a35d46f0953710d21fac6a7953b8baa108aa9cc081010e47426bacd752a7110962cf859b084954e674295378b3e54d633684a49aeb54d410f8d74aa6b3a1443388b10bea377a9f2c59f0b3a4f92213c077084d12ee2cd859d01f212eaa99c59f0b36473c212c619084954c62ce840b19964ee471d52a987860f54954552f90c622b2a89c59f2a2505568e2807d046605543c9429d8cfa0a72a96c6e10c2110ae30c842aaa5700bc033552990a621243f588a91b8218dca16463f8e5a177431f552789422e1a9fed3fd17f15496a1c867923a1548e35486ab14d154861ce86c90ee90cb6048832caa37017ca8d551f8d8e1beaa8ec019004602ea8ccd1990439545e16c9516aa37180c20255198d9e14529b6c33f26d9545e1628feeaa2b4c7415553d58d2e4f52343c68b0d0e1dd28e5d1cb285911ae2358d6eaa27361c25288631081520e340867f0ee949be0ed878129060eaa0c0c1d306ee02640c04dd98e2a0d3a5c2c1db06da0ea2067c0cf24dd2e0e2d185a10b4a2e0c5c284b31701375e6ec8dd7039d544636286c30ba1320e64186faaa1f1b1ca86c3f3242a071424c550b8d7a1e041d5883510f6233c9cc84e10dcd54261f98414a5130a3407086612511541e389870f0ec614ac4fa86ab26ca0fe491955058f0a1d02a81c3f3271554061628fd6a9ff008c22354fd8d5227d2a7dc6b70b9e009c949406d86de2cda035c06d000201aa51ac46d146953e62ff8774a9c707b413d5289892e4a0c13d51e583b60ea28abc8bf07512f6e01e81fd23ca046a5ded15f09b6455a5bcc1db251203b25aec68309912be657c8b5d15aa0d4c5774b5d86ca0d545ae4af995f22ef45b34b63a9c6458a57acb6315a22bd41b48b0a96c72f6c5b1836d16f12f6e1b2837317b534ee38381a087d3094480c42e5959a34ec56e419f833e06741f441a5906a20c440c8821034a0b929c0c21f060106861aa82250f061934a7c82650342069c9c054f990062004411883106660674958410d821a0142a77c1e5009a5002a45c3c529dd51c6a459470a9ef317c6348573157d53d660c8bd906de2aaa6b4c0311ad126462f28990977303fc5dc4af38c422bca539c77f14e51e661878798a81b1b4ca064e038c42380aa79c0331119323e2f08c8ea77b1c4c9de52c78da64b1a6dec1331b792f4638d8bd0a6f30e049bc51b9878a46e2a78c46708a23dea901d203144153be2fd85d09f27117c23384511f2553b622f84671eed53ae12c8fd8a9d318f490683cca70711448804c37986e313c9c18a6ca4fb11d493e54d9893a264a7aecf5d04b2094c7ee4f5d9eba093479a4f2da9b2096c12882571e595366a6c8f33049a3d6aa6cc25929b1539e27391be97ff12745ff5271829649c41d14895912a2102a72c57118954ffe2f3804127fd538e26f9188a9c310ec2c754c589e253125d9c12702522eca579c5fd15e5) (ReplayFast.packedGroup 6 0x312c2cd859f188214940a5859d18ae109c25d85bf185e148c62f84a313fa035c24c876b297a523c28a45238b3e166c620859d18ae1954a8785228b7f166c2cf8c410a4a167462b89a3079235842df8a5307ae103a2dfd519242a1dac3658493086217420a5c4bb0b361674477814b0b7e315a425c493092a1dac256c1c50a2d052e0a5849b097612b44258883109e124c24a8765037e1592441c4ad02963034249814b095a303460194670792109c32a88830b0a26bc2618a69135223fc2518986935f16744d78c58981b212c477849b0976102c70c8cc30bc613ac6838e78935f1674a338c0313f616142518c2c9107212c25688ef084e12ec2ce888318ba1a745c848838792130c2958a6913561a5c4d7484b895a052c4258c0d0792109c3e58981110530362ce849309fe303a425c4ad029630345b988ef084e12ec60c858507ba212c5fc4cb3956204645be4c0d8a5e052c60684bb084e23bc256869d109a0f14659895510d132ce0a58c0d11de1d94653cc9319432aac0898a5a989f2afc0898a789857270c08989bc981b109c0a584ad079214bc27f84c3092626045344c03892612543b2935496e715742af876526b112b62cf84bb11de12b4623869d170d2ae61ed9212933705bc97d444d87ba1132256c59f029623bc9de84ac91df109c0a58881180e167c2cd8c3b132e312c4cd83f310d24f64441c4c314d122062ce8c4890db1faca58444d9c9a113470c48698926474427f83fd037e1c5c2b2484da7b2124a38bc7170e36174226ec65523a1052e26e814b093612ec73c884d1c3211742758c24909b126c213884d0296126c73c84dd097611942778c24909b464c68044dd909a10bc0a5849b0976167c26e8c3a90cb035c24c484d8296126c25d859b189613762778e788297166c2ce814b09ba315c2cf859d19d1137624d84bb09ba21342a78e5f109e38d42cf859d198612ac02784b9282a0fb2427c40b1986386472f80350bc62202426c14b0f7d13760a5859b0b3a30342a7814b084e0f7426e484b88be138470344dd893612ec2ce8e5f1c32137460147cb8b3a303a374c76b0916145a0a5c14b0976166c62585bf982214ac291cc610d362e4a253c30f23fe2ed20a5c4bb0936052c2a784a70976126c0a5852308be3092291c54f0b3e10bc2538c3a8297126c0a584711c31052e2a7849b0976052c255c4e11cbd052e2a7849b084e052c29584aa8297167c61d85190936109c25d81a3035a1d3c627853707e629b444f938b175e2d1447786e9061e080c46988cd0f9620540a58d5b058a148c8f88d491a02179407487a28a4716747038dfb0972505442a44ad9566044c53544ab87ba3862253c4dd1cbd126e25d859b0cda347c29185bf0936129c63d84ab089611442338e0119c2021c34a8e07095a212c282884d109e0fcc21c8c10909f112c2cf859927fa310c29588e318764cac34b8c46909b141c63d85991f12487c2468555039e062c05e484b9c02212c7c4848b0b3a312462c8ab90ce21a5c3c38c5c9097167c2ce87bf087230fa3dfc59b0b3a315a34ac4ff0a9e35942e484c8895b19b4072859f1cea21b443084ac8957129c24d85bf0a4612ec68f84ab19c21604700953710be21ac65c84ff185516063368cb28957129c25d8d1f0cda167c2c08e01084a215c4308e530955160625384bb1a3e19b42cf84a510d2219c3df88b1194222e46c186270122377c2fa8b731abd129e24d85bf0a4612ec213840b23e20f7422584710b0219b42eb8cb3094e34c22c0c5d7190a33bc668449b8b7e148c21385810816126c225846308ce478c67d449b893612ec2eb88831979126e33684bb0b3e129443288970935160625d8d1f1c2612ec231872b0cda175c2cf85808b7f12ec68f866d0b3e16fc34a8e131bf6118c9f285278a4e129234ac66d0b7e12ec2eb84270b3e181c252885f10924f946538cef1a55181e225846308ce47340218cfa8b7f12ec68f85d7084e181c6fd85bf094e34aa303c66d196612ec68f85d7084e167c1de85f327ca213c4268849109621c443188a9094a181c23386950b7e32e673a8e068d2b175c2df8e0119c2153c69a947d1996184c6d4869503d61f7a2dfd1f10b7d220e6778d428a4719b465c84bb0db6175c2918883115e184265cc4bb1a3e109c7068cb908c6119c73591f119e932e665c84bb0bae33bc69e4d1f88be387c430883f23e930ae2cd859d08ea153c6154ce9885e30fa42dc3f31891214620a83dc8b7f32146748cd110a23782293c863109914962cf859b0b3a315c1f98c4089c7097c9fc449b89de1492213c5eb0b76174c25d849b084e19b42718527196616fc42d8d31243e34d469b8d4f1a3e1cb46ba858909c231426baccb31ada34c26a7c18f1ad9216e2e984270a4e37843368cb3084e010c2e9859f0fc21fa43f1884910ce46f49f284ad0c22039436d8e3b1c4a216c72145bf8cda32cc2df85270086167c6a18e47010e37843f48867245e12b2677c66d0b3e1294434886110ce1fac45b88b129e6184430586990b5a18f2659c59f08a21094252862b90c2215a2dfc66d0b3e118c3958581894a218443388b7116248a2293c66d0b3e112c23b8473094a217c434886510ce473c3f58897116210946988e4729e635d429244e3893612ec2f5866d084e167c2c085bf089611dc23984a510be)) (q (ReplayFast.packedGroup 6 0x31340da8137094629b44fb80f3265e0ff655a811117150f2633f86850b32520c47791d5073a00246d78c7318ea2f2c5d7832905be31e46ac8c76878f220412389ab078e0f244cb884d14d221a421c842f0ba21b3c1fe884e909b091c0a588810bd2301c255c3f308210f26440824702960f242f4933b180d0f2644089ab078e091c2cc899709550f1e1e483c7078a2132255ca6907fe12ac38b85d1087247440e5886f0ee926ae1238cca87c3091c2cd8c4b1102091c1f08c0307e6301a1f0c881048e052c2cc842f07c206fc0e5848f091a520c1fe87630ac214044cb89ab18490f8621784391102091c0a5884f16e61d8c3b2868109320fcc5e780190b82261c1f08c12979f0f1c0a585d10bd2304c6124b738b32052c4408b73109e10bc21c83c7048e2f3c2e885e9182e30925e7c247132d2dce3418561037a070437494829103091c4404a75863e27c2487c6810d06355a3e9c633185914562b3842f0b0e11ec55d80950fa60d441b18bcf02de266c26685148fa71f4c93c489182322e42303c5e90c0d21860b785158e3e0d2a123c2470b3a29d4123859d022e2e42260c04307ea0f8a25dc6c70a564852123c4c10a2a091c0e58599029612eca4183fd10de124c1e38b730a0222444c088610955224612384bb0a2a0ff45b9850110de124c2a784390d9e1b1c0e585990296520c48788910bd21032487c465121e26ae1e3814b198612aa487c9ab0a42243a232c14b1cd611742328e0d19ea17a48c94b738976091c28a83fd10de124c21c83c70d9e1b1c0e585990296520c06b8b7319421ab42e886b719f5328642c814a96e719c44f0cbf913c2128c60a486f8ec6142429243fd839607142cc877510de0f141fe848d07e6260438b87cb17f121be28b85570925215e0a585e90cda215c70c4515897610bc24983f3048e06fc6cf844b039616640a594830a2a51e435685370bd2215c7064515897610bc24983fd07e60f1412381cb0b32052ca4181c50d8e1dd438d886f0a2a144c2a884788a2b0fcc21784ff16e6161c65044bb848e035c0e2814b0ed61d94248848f0a2a145c1e48683197214ac25d8bf914b635c46774cb98ed6091c0e284910a2e052c3418515037e32e46cf86ad0bd2104429b4cb98ed6091c0e284910a2e052c34183c9091e035c32c865d029612ec25cc4b917f112ee32a87cb14d226a425188fe8973261c65c42478296213c260824709720fcc24a924b078e10bc21c898714ca12ec3418cb990b2174225dc11315621adc92444b9848e130425c84bb23a1329e3368c30897313043b284b9048e32e427f848b194d341e5468a7899f7243c089892099df044c5554ce9a9262fba65cc495097710bc5fc42478972091c29584ba848f32e426084b90a6e052c1f984950932091c2e085cf0d65091e1e3814b048e1ba4341854f14d2330e2f48c16848f10ec1e383f327161c4c0a5859d037a140c09c945f14a6158435b802d0e7e091c22f8dfb1bca357c42a88531a4a1fac16994b0848f052c39f85e923261acc3429299048e32f67968a1e997312e40a584bb0a561ac263dc5c10b9e1ab260bc463197112ee22584c10972052c44184bb182e1bac63d8c138b32118c60987750aa632e622f8e1298f7052c22588830caa148c60a4c178a6e12e2609c45f18f5303622f9512910717a41ee486f8bd20f8c00c85d090b317a4208484f8cba0ff424c44c18b36113653b8117172510960a586830d0a16f4339842508961132212c59b0b3a39346df8e5f01fa13044378859084912e60a5859b097230344418683135e213a441c76b279a19640a5936507e6122c44185e907c60064a4548838caa166c4418a690f96215c73f8c12981b12e42cd8499135f0fcc60848838b36268a25cc14b0b3212e48e88499078e10bc21c83f307fa218444188efa9061a0c33f81c70a2522461e38683130e1742430c14b0bd219c443048718cda305225cc14b0caa12e42f48581085e122c2068861982a216e5fc852388be39fa25cc14b09721a0c3b593cd0cb2197429185d08b03052c2f487cb10ae38042c08e1890af215c2128e4d1a6219b4a894857a39e20f442b88611c3e361c6a447cb829617a425d44b98ed612e442745238032148c22591cd26762602291c7650a4606f44c3842f1e3a1252291c76b242a260225dc45108be380224dc75d0eb654321ffc5c50b8e0ff4255414b82961f2c1ff849b0b3a216c20a449b8976052c24d85228f97167c24d814b187612ec291c4e91ce1109e0b4802a87ff167c60085230296109c25d85990e9e0ffc1e487cb098626046038a69095614241fe87170ba210e424b91d1167a06fc0e580d70ac61dd44f08871182a128c5fc88911b3e306434b8c170f1a2f64a7a91e5106218a4400931290e31664471878b18321a5c60b44ab94d2124c24c8439038a54642e843ff8b3a0ffc24d84bb095631221ffc5230296213c1ff876b09731d9424593a70a250ffe29188ef038a474421d81330296213c1ff83c50936109c25d8e5f095612e44388843135e126c25d8e191302178c1e8802d005526be21783dc91df052c42783fd078a148c21385130ec61b2c29291d10872220e4c085d08a4b06fc24685648a47052c2cf859b0b3a148c62b8c410a4a213e288850f038a1dac24c45258a4a30422dfd4ff0ba1148e2cd8c110b36) (q (ReplayFast.packedGroup 6 0xa2c67e807708ae091c46583c724ed0a2e65f83c7084e0ffc23c828a878f0134086428b87fe38542138e4908aa4ffc65f82571be20f1c145933301ca4d4c16089e71b75109e6dc83c687ff0a2c65b8e5b0bd2096467e804307fe38c465f83e3081639b40a284d714d90ffe145825919fa390472485e1090a32fc0278cb71cb617a43258ddb07fe39b437a8b8326ae0b046dd43ff8b4616940a284f685170a2c1e3c24d1b2d0a2e74080511b7239241df828b0bca079406286190fba22a46ef424781f203dc123428b8cee19d4123cdbb1b1a396a0d6c0f909c219d425f40b988e6010c05c41a58bb6370498b8a12833f0c2414886bf0e0e1de434c82471022233416d86e50baa067c4128331065e06a4126882b0cce17bc01e8a4103f5067e34c87070ef20a44184824711b61cc435f88cd0dca486427281a5033e237440c87991ab606b4415866717ce0a1c53c419f86120a440cf4247902a20845b641af910e21e20b6c39f0cbe1dd20a5c16d084d01b6036859f02960f1a0d1c78d0dfd052e036859f035e052c20b8c008297167c0368c01035e167c036859b1882068c2c38c1f0b12091c2ce8c3f029614ac35685c90d021a0c649922d08ce117c67041af80da167c2cd8c410346161c2c482470b3a30fc0a58883239a00540d7852b0d5a17243408683088a324a0d7c06d0b3e166c62081a30b0e052c9ed8c1f14d6119c642814519e9068e0a5806d0b3e166c620859d187e264c4ca8247034606bc487816505160f8c5d093ab256e0fb628a86708517264c4ca828b121e2f442e886cf07ae0fe41f693f1086e11f21f6c90f0a561aca145cbd1121e11cc02180ad277a294c1f186ad0a564aa20d7c1a30b3e01b42328c1e834701b42cf828b0902052c036859f0b3605cc12387530352068c0d7809507da112c0598b1313e611e41ff85e1049a095c25c8bc925060ccc6ca8d8310521f0407684ed119622542bf44b98b3e166c620890f187612e41c086b4897337bc2768de487ff112c0b9859b1a863494276803f0afe225446b43ed8b3e01b4145cc17183d091e036814b0bd20a2c60b82470cda39e46a48e191b0e210c44b859b0b3e2c4c31a84ed0af9091e2c0806d0b3e166c620814b0bd20a2c60b8c1f086e120412389951326167461f8c43094a217c42483ff016a10946ab84c50056011c1fd83ed1bf6544c69544258eb24cda1ffc59f078f2acc535811318750a2e2c0814b0bd216ec036859f0b363104349875303461d3c2b38f89078e119c60f85870b0a2acc1458c4717ca0dbc8ab428b829617a42dd858100da3e241e3859f0b363104559828b18860ffc62385850a46307a1ffc06d0b3e052c2f485bb0b023e241e38ab30516310c31a8b1285170a2c6bc89f2878f34046688ce10cda3032123c06d0b3e3002036c14b03521d3c1238759084a12e4036849b078e17a41ff87870f1e2f64303935b0f96159c5fc8d7108f62aaca7a8095166d181e0a583c707fe12e4123806d09361e3c5ec878b0bd2109434981a3085e2fe460b854f23d251e44f643ff89720f1c0a585e9048e01b424d8425182a0ffc217885a87ff12e41e3824700da126c60a87cb10ad0f1e25c82470eb601b49e6849b084a0f1c3ae83ff0c0e1b9c4c085d10872474406b89e08dcf091c1e385150295181e1238425078e052c9ae87390d6901b621282470eb216740368d7115762244624406d80da16744cf89a1084a0f1c123875d029630b428a8c59094627ec60780d725e114563c587870d5901b62ce8247029617a43a781a303521d4c212806d185a305c39c86e718b901b63ac869326ba10bc6b885670e7211ec55d8c5d012a145462c878f00da2faa25cc425048e1d743ac814b0de212e421784930a4a13fc29844b98296091c37883c70d66091c3ae859d0c0e30b437484ff084a124c21c814b13120f1c2dc84b88dd3052c123875b0eba1bc41e446e78c762c7a303c14b048e1bc421283c70eba1d6c30387390d5a1f2c2a783c98a6e14c41f983c88c0f305c232c6070295109637383030b36167462b842508ca2ed4253d1ff28fa47a2212c247084a1b9c25393e888cb166c12384250dce0c345f6878908ca318a253c59b0b3a315c181875d0eb60fcc1e48a7728fa129a373c4250dae0f1c123814b0d261d542cd81a30e9e167462b8c1107e6126c28c86e710b22354356883907561e245f64465848e166c3c78c5f0c6a2c82212c2470f7e1d740a5859b18c21bc4a878c10878f0f1c0a58683048e1d743ad859b0b3a315c4d783c8878f052c34182470eba1d643ad859d0a4a10942b08d57037a0f1c374851308ca312455d857709ae3962374c3c7048e1d643ae814b0d06149421784250ac206fc24c867f182d0f1e12387590eba052c3418525085e10942b081bd037e12643ad859d185a0f1c289467f8816220a2e6caab095b296c0888b74884b091c0a587390eb21d743418525085e1094256878b0d611496249852523a112b62ce8c590fa63172212c24702961a0c3ae87590eb60f241f9852523a210bc0a587390d621e2c1f0cc15183218cc5fc43c78de20f1a1e4c4ad09310f1e1f98536848f052c1238881078e1a0434183c910960fcc665852523a21954626866d08490f26123859b189610bc21d814b078e1a0c2e785cd07c222041238c2507921dcc32a848f0dd2) (ReplayFast.packedGroup 6 0xd1c4d387038e0605342cd91d6900b245473f89b512960894931880510321e6414889589cff0c8c3c689f11cf324544ac8111124d39b67368929129e0d844ac4e6d9cda0d741b9892e9cdb251c1ad896e9297252c14089a904fe39b273acdd907092e163be8b849ce31e1c3384e6d91fe252c2bf8e6b8942264a4d2c359125d1f4e735892313661f4c4d24e6b8f0639ac49389a702a62cda735c635122e1f4c49d4e65958e14ca731c93112f20d844b3457f81c219842bf4e618e1a056c475c1d70efe475a0d7c1af11d5397e14480b691df07c4477901a9c2705bc7094e5b85420d3a72cc3c30f7602bc9964e538cc25142726c38324c939261a583471c8f18947374e4382c637341a6868d0eb20ab418e89f09c6b0f0c3c592c299930e443c086bd199213e2719c6eb0de21dd2718c5ad1e21304660c8aab0ae63042712c4ed09be446270fc381032933ce01f8cf29c331dac3ae86f89ab700fc07c8cf399e60f426a4d153237e35246ad48bf8efa22fc1d240538bf2014a70ac56d0af2318a709c1f103de1c7c1a74e0d83aa074c47d4e078aca157c38985968937126c91149838f760642360d007049a424a1e1c3c3130504be360812e9c0b1e2c37d4e018d920bfa470c0c711c206026ffc37d13e137ee36486fa9beb1a6c189926e9abf00d46af4df184ae0e3a434c1530ae20dac4344defa566454422d8f9a8f2f1e5c0344de58d7a506c4754ddb83b252521e2d0bd049a4102097c4b3025d0f0e1e183c5082137361be8d849b7f0eb47964dbba6fa4a526d4c4d709ce44a26d3c1c30ee9366e12c90149b2f09647bf4d958d920bea6c2c163068d360e07c8bda87e3004442e83f091934fb44644b538bce2d4a6bcc45f220935d601985e11b0935c62ef82530c8248344654d5fa22e01a2107c5f9041d356e26f91829aab1bec6a7c7630e85352628c94e69a8b0b644774d43a0920b048764d3d83be0e0c94a4d37837a06d40ca4d3589be46123a5c74b214a093480b474b84ae1d2a698c655092534ae07091d29a4b0a041214d23a6fe486a68fcd9123d6040c8ed4d018d161322449c52b112533fe980819299fb15e45584cfba04e0b348854cf599ea0b544774cf5857a0b5c7fd4cef811e1122333d5170ccd3386a2793e2990b179c6424cdf85e64baa668c7850dfd332e22f84512039330e08391e8997f04cc6064cb98ed61d7437f443d81b610f2650c5e10bbe17548124c9f8d521aac2e84c858082481c1e84c79a0861b74822431f8f1a0c7a63bd34909ce13a48984c758266144a597c789165d31ce121823f0c4a0d2a417c3cd0bea20ba62ec5ff0d8e1022621c4671e95304e22f8c12982f119c22f8f98982711448a74c0d8d8e144a5f6c75b06012fae15e8ff8979f127c5f24bc7807e0f3a5dac0d701a21112263c3c507f204cc26349d3a75e274a263c513098e17425d0c5d90bea38b25c1d00b0db6403221ec43d23a12dce8f591fe96db1954a36409787be025c1ee4b1181ae1372575c58b09012b1e369938e958b38cc6b746678cce409a55dc54f28f91fee3fd8a9495731c741a74a7586ba0a449b3939726c1299e301821f23fe0872509d28d0c19154e3118553088d27b60488627048526be34384ce9357398c5cd49a18a720cb24cfc5e90d6926564248b5493131a0c495c54f099d23be16082d321b123768a484f122591fde3fb927291b7205c8ff48d58f120e0c9e148d1847e036ca9248cd8b76172435a48b9832a4f6c0c848958bea3262448c6830d69082640481e70cee03dc3ee879304122342443c5c9099d220614890c890f3168c98f486fa63a0ac2434c09d166d217e09c86d304220c0242dc67501f24f2a42cc50d0811215e9bc834b0e321ad2427c1dd0329213630c84510c89205653c8a65093a29aa408c81109de13948224811a09213a482047d38efa054c2b98b368f971c5493247bf90ee35423cdc3f328cd1de62ec8e288eab16e42e286b4833f0d740cf47538f1a29d23a7c23f0112510a18fc31f0d921bfa2cec5e10b391cc6a3e889e853b52a4a188a6681fb03f414e46e98dba3e8a373c25b1e611b963728b1106b22baa372c36d06aa2f1a22bc4571b99199ea8b82c121b9181e2ec94ce8b3b00e412c8ab88b0318dc31d8c548aff07bca71457d873a04c497285238d920bf227bd32d032108ae691852309ee06e46ff80390afa369ca0282d9045515f6004839d058215f456581e7052e0a44101892b280115f61ce839f158a0a4456344f789ee06e2115c39d07364f4c70283c11a46002411580391bfe03e4a778c9e8a4706e427b8d2307362b341608cfe89ef096469144c5806e05ec05244b98bc222746474465a362082a22bc3a123c1109e0ec81db13790ffe30d8644878f4c846aa4247848e3512145c7b51166377a029c1e700a5091e028828b078e385465f8dc10fca482c1238e410ffa39221e3c247078e16842d2844b24763982123ccbf19fa0ffc74085e5048e3924145803903f61fa43de8db91172365a050c0e90141091e1ff8e810bca33f403b83bf084e00e414581e503f61f84123879287ff0ffc213c5a30b4a01340278cde87ff33f42338cfd084e39246dc8d9700ea32dc72d83c107fd109e67e83bf00ee0ffe1238039051607943cd87b9242d0f1e439828b83ca0ffc70a83bb0082179c65f84271c92)))) (q (q (ReplayFast.packedGroup 6 0x181a05cc08701710fc636194fc868f02149b643338cb210f206ec3c304be252c06e42e1a97a219215cc621241d0a963669458800f178400342058d9a0a92101c57729c9078e2749186835317f4966415581be51da013c5cf004e4a4c6a4897e82a312042c3844881f7177c31e40cb929606a449e822502a205540f7828911fe032c4c3951d01363d6a065c0fb02a21e1c0f180ca833b162c23e4151927a0544065819d0166032c10191a7174a05420cec155040607bc4a581a9044a42947ed81f1210a07b4826819d02a203942f08ec9009a118c10287a28407032c0d4815501f6252c2e780270b8207bc00c858b0b1247342678997127a089485084df213506760aa85cf03e2009c2e081ed158e1d5c0ce820309a20ae48f886b30a6224346a490d5202a0b044a842b9819603ec0f681f1264634dc1804203819653ec07d419d83de3cb449e41518352055406580fb129607c40f781510f1234f49128203122a06744b189db12ad080e10180cb01f605443c492251a7a06a40aa894b03e207bc48a819d044a421414b895f0522254a14bc15b26e1080e07d80cb02a234f44a589010c9a0c8c101877f1205080e0d480cb01f61e2491288fd0e1a166c69e81550646245448188f9105623da0f1c58b267106a60f881ef01f64aec4b4415583e207bc07d92bb127a05541aa896882ab25d41428154834f53644c341a181ae47420aac15503420d4c1aa8928834306844ba415582aa0a1c0f881ef01f64aec4b3892f06ca253a0d0c28702ab07c40f780fb257625a407d80cb02a234f43c4922502aa0d6c0cec94b072e173c2e085cb0b8e0c8c18e88f5128224ec4a28909125a031c326859b1cc1055606580fb02a21e249128d3d12960e5c47b895712a6031c326859b02b61c34191831d172e242c475894c819724f406581f103de03ec95d894b044a25a2065c0cb127905464a5825f0519032e0f881ef01f64aec4b48151050a24841af815112960a244ba88f31352372432681a110621c2c384880104ca033406581ef1fb607c484281ed209a078c8538ec90bea176c01987d90fbe1e843f7829726dd05460f7880a81f7008c0f7801902aa03ec40282890cfa055431a89a881f706a44ba894b02aa0b8411281ef0d5e0d1c79680b30cfa0544394862f012a07c484287070572080c41b88310f8220044108d19270a0ccc0d3819d01f605640f78fdb03c6268c47988ff132603b42178033009a0fc484f434782aa07bc79683472a390b86170896882a30b844b481510d5e05544a581ef044a42940f786af129605541128fdb03e242140b9867d0b9e009c796863901ee0b041a3951d08ee33ac84d94c721410d1e0f781550cfa18ec796863501660606144898a82a30b8433e81550352252c01181ef0032054448f891d0e0e06844918e5f1e59054617086af0cfa05540d4894b03de1dec4b3822502a24e6c8528829104e1f4440381810c6a23ec4bb8703068d1dee170867d02aa252c6d6883110424e6c4b4470382aa07bc00c8b1124fa3cb21a3cd1912e10b860f881ef068e058c709867d05c21c0c49042e183e207bc1a381630ef6025440e82e11c261abc14487d2903b05540f881ef068e058c405c0230032201605b8f2c8e0715cc4d142e183e207bc1a3814d02c61c0c70986af0cfa05540d4894b072e008c0f6801912e6256c48f859b0ae6201447d80b71c1a02644708f4905c23da2402c1a90cfa0554144863512ed1dee0aa81ef1e591abe33e8155035207c40f7836d06ee398c6c2891e8cfb05540d481f103de25e433e835506d625bc6c289268cfb05544a585cf03e217040f789590cfa25bc11290851fb60a44161896521521d5c357467d83e207bc1a381631cf108be14489b2840b0a444ae4203a3ca23fa0aac155122e24a408c893682ab06a44a3867d12621df4402892f0ef60c0c1d28831104224a4383877d11e207c40f68155125a2b1c3ab89391286241c28f820482ab252c0f881e303da07bc14890851fda415c86b83311dae08bc1018dc1006605543f0477b900a24bc0d489470cfa24c40f881ed12521dec4058d951259202e1828880900b07c40f78d848cfb24c40f881ef0cfa0dbc1a38163122d1dee2e781f10b8250aa3abc1f103da0c846ca467d934a24c21c7c67d10160e3a381c1f103da07bc1a483470ec64d32195d04d049a3f1215cc94b03da07bc1128361209906a61428915100a06a414389630c6a24b20d4c9550352173c0f885c1004607bc00c82b90d5e1e344f883b903660d1c05b8e6d1e5a52041838906835320144a5839706462414326877b11de23dc5cb890b018e1afc0eb89110e06253c383891303521d5c4538807103a498c19587989227252c32680c703ae1c0c4a7936312511c0e4a5839703e207bc7098349068e1c0c4a94911900a244448d8377125124460f881ef122123be19185c10b9e1abc0f88cf511dd24466e68e6c91df201419185c10b9e1abc48281f103de23bc6e68911033e18d44974911929607c40f7896d05224214112894291df23bc34c89250222244a482c905050e255a482c1f103de0a1c48889b1033e25ac6e6811112452016482891512ca0a1c40289b2922b07c40f6831d05f60be43ad81b50771201648a81d71cfe26d44a580c7134e25bc4028946934f1dfc4a5864d072e07c40f78e130692) (q (ReplayFast.packedGroup 6 0x43449d8d3909ae3234018804d028a23f43d887c51ba204720bbc0e902ed150608683030eda072410082ff060612f406482470a821cfc65b85a10b2205cc0c782cd056e334c69c8d17006e1a1435a82ab0bd20cdc6938d1309be094c51a4541859a0b446a8411f81ee0adc08f453f849a0ffa25ec4bd059a0b4c6e344bd9a360b24690441f8bce0b3420f438f860e2e7a194c329071d121e2d085a310ee24cc49c444d8bca0b0ca6143fd8cea19dc1fe8d3885ab186430d8d331b72344a0fcc2d504ae07e43f387e5118a482c35285b524b1107e6a6930687fb363468b4331993a05146f642a58bb20f32116d1f5007e25f2087c22d0bce4bf498340c9821e03240adc3fd14d904b602688fc825724b461d410f89b6043c65b812b09da3822095c10f0bd203240958cb7128e280c65a812d19e211cc0218e3f07c612142058e2a825b07340dd809502fa03a407989c2821f2514064812d021e3142096c5a11c2a04b42b58ac0825b168470a8abc825704ac2b685a10b4a3102095c5a51565043e0648ab50b4238da064c10f0cf62e2c064810f0256395416c8d328257043c33d80c9128e159c0e181bb032625640b9844b1b72394472085c9253a04b4095815b01f209346c7412b821e19ec6a8872b0255056e01f85e7260e211c3e4812105b2093448c412d9c423824693872b1321043e0648567038606ec0c98cb7021e136c2768e3f1c823822087c10f025703244a38567038606ec0c980b312ae05cc22585a10b4a27dc61d8c4b18a2160c1c08897179622ec386815b094204b46998e511c82184c07d8d26821f159c0e181bb0326255c06489590e4623347288d33049a2e2c6c5920512a10326064812b0ace1d9c3af85a11716312c29d810f0f7e27bc733412b89b612f433d410f8192106465b894e8193168409580c90ad61132064c12b128e159c0e181bb032602cc04a89570192043c5cc811714f9043e1c18b69022e293a064c3510b42169415281db019231046238b8707020b341608bc91a460e8a064c4e50ee2168c2d084a10192315c5c98c5f1bea322c63040c9890e121406484e509b60efc3b885a30b3214fc2a0841f021e2e444018cc919162e5a087c1db072200f40f282cd021e045c1d188370f8206c4076804b0f2d0a964eb8117137904ae2d08c4b0256251c2b381c30376064c05989570a7e1504096c35113ee2e2c62882cd05820e041c18bcb17ce0cc40ed937f074504ae01e81e5077e251c2b381c30376064c05980b5015a25644ab81730b4616642d085a513ee2e2c61d8c4b18920b3429d841f0a820a945f387a5025204b40958b6f02390a962d18c490b42312c1be8bcb14ea2ebc18e82a5253a375233dc567038606ec0c989470b46168427784db09da399c7108d8d099219ec2398dc50ce638f472a8ccd03d60ef402780510c3212142ea80c5120d1e961c880c9170a076c3d24959962e33142b589470ace1dc40dd81c30b4a064c05989cd16262c9c2508e711645255e2b381bb038606524a9c30b174d25461608db0929f34cc29d8d38853b0a745f08a4d062a2d923dfc5a30b4236345ae87be929b0a249fe493f927e30ba4a3c463128525162b38d9292872df44a0ca65022e309249fcc350ad6309249dcdb7058234fa49cce6705b234e243bc8771b8a0b046a842e3809a013c171493780264872498c5d70bb63542497c3df07ba004c2dc8404925b128462649098a42311242dc1890c8d1446168814310b504ce48481330a2124a623a91c2924b05bc38f88c7069627b44c6899a900712845ca432f90060cbc3c787590f0e18ba197d223065d1c4e389926c924337043f087e311ff46c48de8b2d05ba3502401ccc10196252c12f83a88e9b2b1c19243a9875a0a32197c32f124a26a41438974865f24944d489931242032c47f895512520e044a581db06a2173c2e085cb0b8e24fc4b48225075234643a6878110060cd44118757065e0a444b0492987421094317492192aa248408c89968753032c1a8894b044a193c1d44927850e0e32492ce6b11fd245e2c38165122d248e58b8a210a3a2c7a48fc05d19a9247647a81929237058c70f491783ba497a48ac4470c461d1a489c04f249d2446842824d1fd9243680d82c51fd9242e06f802a9213143c6ae86cb055923262f282cf119237a2000c001001a047a483cddd07dd12fe07c84be920b1c4c3a1490391b6546c96349018ed61d7437d4611858e07e2307c0ab01e5169e30885a70c1d23f60188cce91f717eca7c41af835e04ba47cc31316a24eb21e1c3c3193d16fe1e185be8e2f0f0c38b414b8786052a27bc3c309ed23de1e1932e91eb0f0c99648f38786541a478c3c32a2123be1e1952291d70f0ca3f48a787865242440c3c326f521661e18a6890570f0c6a5482787864e8232dc3c30cb520761e192b690170f0c9294805878648e20cdc3c303351fbe1e192328fbf0f0c52247d98786294a015c3c3005517461e185d08fa7331c5cb47d183e207b43e88fd50582417a3e8c1f103da0b648fe47a1849a09647a2477b9e56094c7df472983b249c20a8c15108f51c2e363852b11451c260e08da68e0f1024381c53108291abe1a88cf48cfb017c53346398bb6496a15cc26d05710a962e782a4800f0934003462f9afe032a102c5cf0409181e0b38e5a89a317fc42c443d8bce) (ReplayFast.packedGroup 6 0x1d8c19d830099eb13f433d4ca3a8460ab239bc737194533c66d581b719e133ce7f884c899e34f742e1867a99d71b342434ce3a01a0b147f54ce18822105c295946c826726340994cdf89e24aba084c10900550e3e5b4838f149d335638c85d090f321e436785d092bb25749fb90449907320c29b49fb8a3a27ea669c3f90c09333e7398068999b0f0c4804cc98e3a1742663c2a7069e1c7c2644cc5873e200c91e4cb78d0e32d62cc929299471cf42434c9f831a078264ed38b1b49325e19e81830711323664684ed09de442a646d10709e2448a643c4f109de456a63ec4e709d213948b04c619006101262dd12309c24462366c6d10d9a17423dbc7b71379315e768824d1d7530ae38b8be18296158a5e4c50525892e9e3118486974b46cc37e4b9f8dda1bcc2434b6f804204ea5b2c33d07092d7619e81ce96a30c94588c6ef0dee121a51ac1431469143602e850c94eb02240714a6794ce29d48a586df228529d636e86e1228929a678788ac94cf43fc87e86db21f1294e2088507082d29263218f92948b0214724823e816f020c05b4a35828e3bea513cee1028a43e2501c1431d9d27be041940293d3080400481cf0fbe19ea4edc7850e8527560df9386938f1d8c3ac86fa9383062c0c281ce9373139c0a28d6919e6211c00687b511f9206e40d92f8936b0b349da49b389e20b646bd49b185b243fa4d7c8f1097926a610e867b02c650f24d3d013090a40424d2c5d91c59268e16c8f90932f01342fa8caa93270b4480d49918ebe02ea4c5c4fd0439261e07880ef039d22462f4889092ff30ac4dc89d5022227024bec5e10baa3d024bcc7ef0e810c364e489c7061a273a4bbc2cd05a241124bac0ff027525ce19c8170828317940a0497187b6323a4b7c2590c3212e24b6c6191db925ae16c903092cf0b648a249658b460ab24adc95b049a09647af49638c4611222acc5590e11258639785a892bf1c5c2b141cd80ee0732499d1eb25b624ca21bc14b086e024a4aec2d9058243a24adcf3704a63f7a4accfe504a63cfa4abc24d200125460b58167005514362869344929f04c40844949904e03ca1a4cd730691251e0ee85a0928b03a4780490d9a8a243249dd2a108f5179e2f393069273037413d493184d227b2496c5d705861e8a02dc05b00ae073a48fc5d7235d24661a081ce920f127458948fb8bc64b42471c2c51c4d22ee04681ce90ef111422186230ac121be363852b0dfd202e4058145028e3aaa405d4b51d6d0146028891e9007014447d47c580a238ca3e1c0512a291efe0288ce08f6301444d747a980a2337a3a7c0510e9d1dd6028886e82db01440b6457d80a215f23b8c05129351db60288c5a8ebf0144a27468780a21a1a380c051290519ee02891988bf30144a9045b380a231f22d2c0510e01168e028931c8b430144984459980a2289a2a0c05111c513f6028929a897b014440544b580a24802243c0510ee9073e02881ce88430144343917287fb125c9a3433180a2247c20242d580a24a0c4f68627012207bc0218473243e35b47628643176a4e8c0b781dd23724e2a148c5ad0851091e9958c32839b484c01c93c4838717e43ee41bb8fc646f4a1640c58066504a028c051018a3c7c0bbc66d172904362e286b2819301bc12140c5821a121c0e182d51aa20a4402889310dae13840648247039a06ec2d280c51a4e12d46828cd3191a03cc0bb8d32818b0314270934f1b9d0a4694f829085ab0b6408680c9048e0b546828e55096a34240e18487039a06ec2d285a101e61f0a16ac10d0a82014419892a51b9e20fc8de80c50522168c4f4928083870a44198810d097a070c2d185a505aa1664962842100a2168406282d909fa150495288e5107a20fc8d891bd165a4a041d682dd27750b56086848707820a442d185a51aa20ff469685b309c20144646893105aa20f44728d271e46102c2dc87a885ab03140f382d50fb9166608682d91c790a462cc82908b43043416c8ccc8b3304343af85a30eda1be461b4541821a0b6471042e3806615049ca4291821a39dc16c8d3e821b12f40e180c9048e32dc6ac810d0522014469c8d3f1a4e137c01f85d907a2211c3da8c8d05c623f2148c4bd0192091c39f81c31ab232dc14887710ebe17a435a80510d0a19c46da8db70cda135c626410d821a01442ed84bd0192091c39f81c31ab20a442f486b50d0a36dc2cc8c96821b043402885a1097a032412381c31ab2176c33d8767190e33dc0a28d690a8349042a0476784b211b4439467b9946338c7078145191e1e742a045a18192091c2d084bd0e7e063c2c844bd897a32741698c8c897b19ec3b384bd0386168c16989491bd91d9e25e81c30b46252469f467b80a217542ccc05105c603142d188fd2572284a25ec4bd1aa20b4c6fb44bd85ae12f22a0c0331c4512f616c8d20866312c465b84868393008412241c386621db43af86fb0a82168c0e681c90376070c61b85311bad0cc62a082911b46032412381c90eda16842d28685021a080417f82ab055a008425e8d1b0e7e0cdc6be8d2f0b7617a42248dcb1ba61154126887285230af414785410ece070c16285991b8e0d2c6fb8cb71bd632740188051021a03140268e691bda0cc426b80690f5646c49b78291149116662cc85410582346a2ccc2c101ee0a3c06482470b4221dc6ac8cb70e7e))) (q (ReplayFast.packedGroup 6 0x12846234bad824e2eb2101c203156946be24e8c3aa07340e42709044970f12745c34d9b84b6366a19fc33f070d46a642481149417046408b8a0aa34f2db4338451d8a3a30928cec2eb0672073a8ccc66d2049243612c8fbc8d5f1abc486451d985a147453251879fb640628c2c66128d945ce1fa84310ba135c60de8d70a2bb125c962515b831a061c0e75159829615928abc7170ac11f6e16987daa2ab06240c181ce9a831dac6a051538e6214c2791c2af28661db2742c0ff1d09181632986049cf339e42778f22a19f54047f44ff3a0160b048674c5998b231326b2d037058a3fca220cba708812c0639a86b4925735942e4892a8ab315645805151a8d21a146fbc10301fe37dc155512d974e111a546ca8d14dd42f63c286fa9fe342f47f8512987861642891cbd916ea0c4452d51198d6a445ea198700974f187c5d350ff92c633e42fc46238c3e188c588454f8a9e132a876cb952a4e275a874c3172861435e35584bca1ab18943108b9ea193119c2288fa6a10b42144f650bd89e213b48c84ceb873a33aa852d451088a110c38d8b9ea14316240cc508b86824fd4158493b8b8616ec2e4893aa10f10c420446798cf242169c5864298b329e428e8c58a0b327ac60f84a1186141363b187590df140c633c847aa04f216424c501d8eca12627f8d16309de457a7edc2d30582435a7d1c2c1210d36be81a82c121c135c60da81908f4b00cca0742d59b5e0b522cfc59f0f49144627085109ab7137c6ad4aa788da35c227bc0cb09ed146e0ec851a950f2a9c5434c8789d2321a678c27519e114fe2f0853e8c1f03443074e758d1a39d27cdc04325553e36020939489a301742684e4385120cba470c54f08e216ec22380210b7a133a27ec20109f9074e0e988e09ae3186c6b8485782c6215a28dc51b2a1530fe1be8e428f530e743d447fb84a61fea25cc2590971147e24f932b14d6147c61f4f898aea2b027b4c57b156929262258a489eb74efc4f685a1031611e27accc7d22b613bc8ae4ecf88c63b3a78fc2c120b1358e144832f1ac515562aa847a86eb3c7c1ba836906de2a6a366c2fd28421f7a17cc6cd03da0be2791c4db09da45621bacb6906ea2a9278fcac117e60d9c5cc4e0d97be2ac45e28e0d18653c7618a8be894870c4c1888a70871f0e3c78e8a3b060a290a78ec30b06222d5a4a9c95314c93c561858bae9dbb11548894ecf88be441a742c103039d15ee2bb857b18a132a6654901505824352740c749120a163a59acb4d166a2d2c599819f167139fe3ec85129ac720746b141cd88b6073273cd2af19be4552580c5990f612b9e3638cd095232884592831715f521e643c848685cb2b9c1724a8795222a1c5804e778f0e1d1a413c82703e20d3a73ac33b055539ce04784429cdb02a4057802a928f0e344a383869cd71c546c24e698eca1d1a733c35915e1398e0ee80b301e52a461b483671521398627884e12251397e021847713dd396e1ea84109cb339d41c64e57a746133438f44fd801213f272ac7f10d5638d2728c183130d3906338922319f134ce0218d329c7f1c7c01484ca9c7b15ac5904e378bae265a719c3f907f630aa716c14b0abd093e79f824f1fc9095612a82491ec538ae0658e5903292a5e1af8a969a9313346a44e27a1e63b847fe94db21f9388e8528f8d0496405a710c39d0fbe00ac0e781030601387e0598e158f763412708c2ad1aed316e2778c5a9c1f30bc612856d156138363c083569c13229ca474cd394a614c2367c531082d0e263678cd282d7024c47a816b071137de1cd81ce9beb44bc8a58e5721ad37b606583c30e8537ae0288ce106610fa61f4825707d209348534de98f0e19c43b294c88fdb17d43f68b2c9b6336c41268257209937762ed89969baf422c1268ffc9bab1f640218a528ea31d6c3a84dd3a972419a6e8c5c30811373e2288fa89b9b01045d04dcb849a09647b24dc99b923a9c1288eac9b93093412b8ec887d30fa47f34dc783060ce41c44dc59e7a095c7c54d9788ce365a6dccf5904a23dd26dbc5b9259d155622485550901144601885109b6b0b6485c4dab8c3a36aa6d8cfbf04a23f126d6c5df09d61caca744dab80fe1214a0f8e109b4f18941204053877a014a6d1c625090d365e242862b91b218ac2544d939d2209647554d8f84ae09647ba4d239a463c5269cc39b068234e26c6c2592085362e7a082531fcd348e22d91a89a43096c129908a867b34841ce8d17067a348a690c39d04821d3c3128d2092330e7409c891923fd2f8e5f1825329d52f8e798824d1eb12eee6cb90068dcb1b945dd836117c536163c38742954f0d941b88373154d35fe59b8a9a9afb07148e846cd8d9a0bf26bdc33705561724506422d89e208b2187c30f062a2d5a6b1c6290ba1209e2e882a7104d131e6b184c71b7935ce38086b299930d3c38c8cc89aa335245364d4da72638546254cd598e2199c8f382949987330c8ff44b5896a33526a5c719069d35063b18d4096bb2d743a74d458c021bec364821c91ef02a447b4d178c4a345a6a0c6290d9934fe53c8111157d34e60e780ff12c91c7e38f92569a671d7c05f4d2d82ce073c07f834e96df006c5b74d27887a199a691c1cf1a430bc42434d1b83061d7c3df80130175345e19f82409a2710cc8e84b7396e647a2684c5050a6134160ee819299ef) (q (ReplayFast.packedGroup 6 0x722095c12b13ed4bc6330929b87ee344a711d06f203e52ec78243f787ee4bc212acb23139a1284589424f84aa093c7114fbb837a071494d4fad9f7613847d64e7d81d239f2999c21504f52a7e1b88aa306b62a7a997c21f13ca0a3298ed217090d12ae2558530a40f0ab490382aa954b2a941b8836715f52a965478365154947be8ff8530839307242434acd959a2c3a5c6d31d05192d6e15682ab02064a12567c21105192a5e5518b5b152e2b3a54cc21f158d21a654c8ad5171a2dec5b38b890f0621a213cc27927b92b66139828c95af383c5c541af96be2e4c5c881af16ad2b364e684a31645095612a8e2295972b3456b8ad315aa2b648f78acaa65b4cac20b5105a20a2e2a995d5030a6126c680b82cf2291264e4d882cd0592264a4d8c9b105a60b5c806476f8eb61dba91cd2391ff946968d290fa9f3f087411041a59f3e3ee479f81a51d3d4c8610c8220a63f10449fc8220a59b3a141544f17986e259e4b382d327f5143e973850e9d3b514c96640559e2e015474e531da47a4b1413d531389d2135c81f5309a02e0b648a4416187ea1974249409382c2024a4a2c9451f21259e4b39014a60f474424a865d080d36e66dc91eaa5fb3a2416c8ea2a56f39d4a248cf4a48b21648e85181a442064a89fc4d709d244fa833d015228a419ca698efa9ccb463427091808ab33994192443d8bc210f492245018a0614042ac4817864a4adc40b8530a5f70bb419d8486a5e3036c24c513185b244c2975c39b05514b960a592729a2700ac06d8d12a5a30b0486d43af875e1e42967c1451de522064408e20a59b30d42b88c62a58714c4a068324a57f022495cc05901c545761929153255d445e0ef84f693fb27dc502856b13f9349e8ae84108aef445c35942038aee080a66acd2719a9416627f92c49037206c9b049f393e6416295bc321255d4ace2769130a55f1d3429852ab837e06dc0c84be58a4228a21a2c2eb05da0d1438481ce979f12845f24a01937a29ac2508a7893e72f3c4f9849d140131a62458410921728142518c6881b7036c48552a580ae12623bace850ee94a7e5638df723d14a7675980e91e711136462844ca537024c3ec529981d23222346c68d22790d160e7834524094a3e3ef83008d0f13fc34351ef8ad206ba602cc0b155215cc60251d781d23cca8dad1ef1aad383e8da8b7c97a7475c1aec35d06d20d4c5e942038406383a8ebd1d716d115de70785690aee2af293ecac10ad62af27b4cf69184949e638a87c2a3cf3a144b251b58ad22e4a6fbd47d118e47aa559c2d72095270e26494330d0d083e8da820e90f32afc4e184a115651dbe3b1876b0ede21e258acdf705592bde5be91e717292bb658a8af706b22bb293bc2010012062c0c2805b1783062c0c287be939f273c320437786be0ddc5e04b63a57e2d8a0e4c625068607243ba52738e2e15928c5c787084a1d0a893c45f08a2449a63ac04d0bea31d267eccfd1869427e30d8619213d340e5e88d030ba13c3e31d86a497d31fbc3a14bcd850239ba45dc089117507de2d4922b03ed2d1e78787e48baf005c8c545118dba175c28848d7968e08945e644eb89d61cac46b4bb197620c2c5f45271803a038c7424459a43e1162937d2630b4949b64808c8aa4c70a2419786510ca63332574d15b0b2d254e4a98bde86ab2c9c5f9835517a52a26544836315d104de09b9262a35b186c44e48d7a35a235a931c0df28f5368e9e78da31419498630d88c09dbb516c5ec4bf18c3609346ba49cfa41a0f3a4dbc9c9139e0c5c4db4a7b9dba2fc453d8a4e97e30c541888bf0a4bf0a044f64e73a50a231c7394edd972e2da418b8a3a94f70c4c53d445988b211a476e46e58dca2c3a718c3cf1c6226928d6d20d01f53f0e8008fd91f8636ac8014dd7a35a375a880c5df1e22497263ad28f0c150ac615893d318e911668838459220122762f0889d03fd496e16c8ef08d0f1a1c26447b78f6e2f7a92cd4a7180d495e30d8d74a20b2e5c2908a3a9af335e4882525388be4e0a882d10510e6401a927d0f110e63ff250ec4a114392a2e5458b0d02322b4a920d4a51f051006a8d8400a4773a141565239990a43c2919c5e927ad3ece82082591f6548be30d84b8a3fb0ecc68b8486847708ec13d50a38c6a31422acc559039d100e33685a688034b1c20084030bfe0bfa7cac2591f29279633089e4853703dc14d4fe39fc6095c12690a293cb038413d4963810e258a28fc51f13c91b5624388030da93fa67a182531fd146b612882571fb136e696d947c950318d45404d219a4236e26c7c3b30762345c2299439235a121c17b8b5c98333a1415846e78c6a3062353c3d701620112350d1fd1b1e1b9a2d5c6a70b561a82916cd3d0d6148764cf8416a437021490bc26d28893f8e7f182512029485642c81a0a41f1cac776520782060d324d8c9b11ff9481674282aea4031e344f851fd9eea09647fe4cbf855a263465f51e78946275a8f0c85909254776a4a83ab14e6319a8ebcb5f06b22e62869c2c121a5433e86782c105b24222872d0e5058241026c6cd8d1f6937167cc825920492efe52d811115550d765df835d17e5366e6cd8dc4a3a719b48a14f9788be3e5a5e7c4a329091ede5e789dc8a3f147c3db4f9788c6119c7cb51bf8ce2488ca28501fa98a407a2a3c5db0bea151a8dccc69140a) (ReplayFast.packedGroup 6 0x386458a92cd0b92249490f8593157a06849848b8687c30c941f082eb1a650f8620b83e082ab461c31881f1051237d405580b111020c8437b86ef043e09fc07780f1266e2c5474292cd1c421c640158137069a06f40aa852e910337d405880ab230e18c40f88325233e0bac176898701de03c40468881183630ec74c8bbe9877467c1ba9069087a30ea834c40b16e937d614492489877039454eca9d15b528c62dc85bd194518c614291870d5e18c40728375043e09fc8338c3b146237d41924a3181ca1abc833844b0dae41a421e841718ee0f349678a30a0d3413407286af20ce02ac23b8b8b20d20cac97a856909d24522195cdc90656013427284e9267941a63578ada987703941ba906718760c846facac70fa530ee14483251c322e1c0d08d6d082e2b42318c631063a0c8455bc21f255d2a766e4832b29760134a60900e8c63461c35782890c620a1419283750dae37d43368a3d156e2a725bfc28915b62dfc5ca4631a30e1abc14480e51ada30ec2258477050a087c13f837515b62dd420590690ad221845ca93bf0c62372261dc043287a482405f8083050a0c944c3813b0a564c02484c90918754bce20b919aa4ff0daca2b4fab8166260a6e9c0b1015607c46e99479186e10543ec83fb0056040c4c34dd381ca087c6e94e998a622ed61fd8bb49bc7418ca5d8ef29a7752b4816498383ba260a617c84f1576144a537c28904b24d0475d904b1ff2378c0a284e90c6a29ba5eec4e91f790ae668b82b9090d26762fd899c87c30a241f04bc585124ce2496c45108ce3d3c7b58fab1f523a644968f3896832f146178b4125e62c3a5e1c05d02752cfe6148b0d17ba309c59f8d3b178516062c0927ea71f19b44cb46318c6219b49c7902d1fa63f9c6d59034a71f0934a5d9052839b07347da53879ae21d3c6b885a0a70b0bac04681ce9427256c6c58a131d193746638829518de284e2f9804f00ce17545094c1f983e34645a04c4f92b6362c9d28e8c988b1b1c4fa4b4b988a34645a54bb58fb2518a427c0d301ae37445da444f909e46ac2274a8d989e2a329c1c53128de14da65ac503196915462c69383133615448ea898d05720d3a546c28915194e0e5d38bb4a38347043064b7793da3d82568cad116ee18dc5b8492d809a24b296fc5e125be323a9bfc66d2085302637e8cd10d6907360e6904297ff200c2034bf798122ffc5fb537d958e4e7c20441cd839a45e29bdd14d1ec11c2639e83ae8ab7535c633408f811e156c3844b2b80ee10aa398c73123fd2b769ea8b2b15b930162ea866d14d2339a5ebce6f148a172458a4aa997ae2aa46028b36a6e315b463250a9849a42a29b2c45f0ccd42ae811824d21554d661ba86af26b14d8e0f6805f00554d6e13f931ea12b42541269008a6b34aec54b5355a8c6306a834d30920d23bf4a5c9016a477411c12690c2a20f3894883520d84b63ab22adc55b088d04362dc810c811b02341a08207240947d63b78516a1a71a145ad4e219d0a48ea60dd4351c412c2e5398c1a955b1774322920d23e92a86946806a9513434c807437788d22d4a1b0ca8906ee2ab41b08aa095132a24585523ba47650cc43b5187850a0e327ccc2891f312fae7ed8beb230d4d3e1b58a9a9f33491c8cd446f88de3e642348fb888df11bc236915ea69307040df9348a69b011c01553499d0a51a254fca9f152d4d164558220a68317542ee904aa67b3c9ca5b9048970f2df45c38b948ae315c45be42498c3609226e9cefb1ba6405238dd3a32506091438d855c9b97096c7a04d8b9b96362a99dc45114c14ce6587890716453ca679482d91d75331e0e78e85198d4bae91d93dd240d469689b9019039a3e3a2b8ca9b0ae22e4a4eec427234a075c4ee52c393da3cb27b3c24d1ecd49f69a992aaa34b109c527509b849a426a4f1c0c713c50e263298388826735740994e3f8bda10225f7c0bd031626425e7c04d04150f361e693ff108620fc46291bd179e412c9d88ff8979f18342d785f50d463f52177d2c30a620c94177851696db27745e78bee96370c842984aef94da31246288baf27224cf2570ce79131a13243578e57070d25964fb8e3f184921de97589648adf31442b78c4a8abf21dc2af41358ed62b1c180813516d9067e5708b1b163a2b540cf8aee82bf057c0ca46d18102038a0b6c6d102d9440e26d9102935726ac9dc51459f6e3db41618f3ca19313f410e508b881612525d1c3071745042647a81089d3b36dc9eb9272957b3a745588ac10ade2af2739c9f71c7f127c61d4a7584ea29d26a6cd4d24f926c68a284e122710b2e8d289b105960b1c8244e2b87ea409a631c0f909b613ca5d5c5db124115d62508baa8ad32e2c5cc856b17250aee2b4857518c507e639681f88493092415d4deb8c8639ca663c08d21151e9623190c88bcb13b46634105899a041228dc5e50f49073612c81cc84770c5c28d40df81be4d0206cc0d904752cbe1bf8b2e99e306fc67842798c4209e2117c22f065d06060c0832e930b0cbc144898482d7006c0b547738ee637aa104c2c50411209e0df8826898f16f426349a9873626a20e9c39703a537b60ee8e2a93d3133471f491583da27a20fcc5dd03f10ca6043891485770aec1944dad8f0a37b266fc4691b59331e1e58cde820b0414663527da4fa2ad2590cb27164215cc5475337a42e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x284a0aac1a70dae0e3470a948f128e035c06981b7070e1eec0aa816703de317411284170dee1542112d48f128e06dc7cc4155834e1b5c1c68e15291e251c06b80d3060605540f78c5d125e102c82686f90eee08944c68c2f19ad0896144948f128e035c1a880e51aee27b41119457074a20c4400892d183d07be144948f128e035c1c3919701ca374419b8a132671069e1c68e15291e251c06b80d3036e0e1c3dd828901ca0c9467b862f03de245c38482ef129201141eb82250a6e31840d38d5d160e0cdc9bd42ef8542253c56389c2844b0c94a47822526fa318415083d7129108968ae841516e907be1c3948f064a33dc317894701ae034c0db80e503de01144a482a10c0e4df45248411034e2dc20f7c289070e523c1928cf7071a38544a380d701a61c240f7937d18c20cdc2059339102a3a340a28f6083df0a24a47894701ae06dc1c3919701ca4ce47cc8415255e14c419b84f5189d069e8cb937d052a31bc63881818baa36ca0aac289291e251c06b8b86804f009c0ee8155050a087c13f80ef0302069c19282ef0f0a1abc96081ef044a06143a44225887a077407781a705de1abc06580a9015e03944c387d9065507be3c292c1015e02cc14491cd0b7650dc90f81a1170d069e06580ef015202bc3ef89c10e910606077827f043e0a1401381550e4602a405780b303ba03940c783811ca24efc0d386d706421e149668181087a089414a8c6f0cce07bc20b8a5308221bbc5e185990d6e39e489688e51c5220f4421883f009a21ac46291bd2376350c83d905f166241fa0f7c6d701ca0f3428681ef13e90f3614a8667006a31bc21e8cd518e2045c9484225887a0774072822514a610445e185990d1108961448ad083df141c297418181de0e040ee92cd031e08940f783cd052a1b5c0728180844b063c05981ef044a0f362058349a09a5412112c28913fe21945c341ef831e060c05981dd19fd069e19287df05d6252c4aa8969219e089449e4155804e0a1410f827f02aa069c19081ee86571dc434441ef83ba03bc0f782efa59a2c540b1871917ae0d32117ca4502c64efa0f7c6af01662dfa0d3c0cb01de0a2405980a9015e077419287df130e27042d088f502ca4efca2e81a703de47ac9028e790b922be42278b3e83df07743578ac706021d6c3b584211cf22e2a0d3c1a7111e48120d3c6af158e1f4c56d86d91fc50556077827f050a009c05480af016607741448947031e055419081a703de07c44c68e85236a1f6473c8bc305c210445fb41ef82aa069c07780a901660a240f78d17283a4d1c5a892f283df0e1c0c7818301de251c14480b31a962ae41a4871f243e1d9482681a10a32059c8cd94570822294c1f38ae115dd069e07780af016607740f781a7111e2c520f7cced1cdd069e36b838703060a2405980e515720d2438f921f0eca41340d08167052a466c2058181806237420b3c289170d05561c380ef128e02a405780b3064a1f7c2e385cb0b82173c3178e130b7e1d940d08bc5034e060431d822e804f03940aa802705de1b5c14283210f0a087c13f80ef01e20cac2259437015602c422e81ef23ce10f406586af02ce4d6401580470ae107be72389da82cf1abc2cc81ef26b22a5c0b38a4483df1abc21e81ef1c460f32195c7851d010bbe01380cb02aa0a1410f827f01de03c4192832b270a3a1417582ed130e1d7c17780b100564d5422e87d10c62259c94f8c368fa318c420b8b748c6314c41fd85368ae307bc8b593ff1d59117623b874885df0cac192938505d61d7c0a68095051202fc021857105de105c5558bd90fa22fe4585833d08ba2cda177c32505d61d7c05f8043012a0a24177816f0a6218c43e8841107e6515c1b293388fa32f641b38aaa8c63163c101930885df053419282ed01960a248f592050b8a16f417785370a622fa43a483f30eee159ca2b8aa3166e51947064571829a22040b785710c621f4456d4881887a039454b8a9c8fa34d3c5b4433da262403a195c32501ca1abc56392af0fa6419c9ac8a451c8e06f45f6874283df378c807402782aa009c14283210f0a0e1438a821f04fe03bc07881ef03e20ce47428b15130e21dc1f8832b015602c4a6688eb0fb201441ca432b87e250f44ba852b0b9907be07880ef070a1c543c281ef13ea1b1c19594cd06790cae1c2832b00860cf620b8b7524b225720f7c3850e2a1e14588941d28ea376438f808303de02c4a66843d08961b5c072833d0a565274344829518de199c562916b0bea011c3e8802a8d13388c5c5433d887a03945ba82950cce26049a6916a83df0e1438a8b11283a1c7c3c2858f0e81009e0aa8285043e09fc07780f1070a0c948ce8325158e0e1438a92af0d1207bc3ad876b255a0cf423b8475082e17ac0138d4083df0c04a1481ef114d1a261c2832b0086105c8a6895d16e918c61448b9714e635fc5b4432ba3f20caa1f0c085268d0cae05f80851bb1055614291870c6207c404a837502aa087c13f80ef01e23a141f080ab01622204190904d1c32263458a92cd10ee172434489250eee39bc73f834d029a0cac20b8c7715510cae23b832b1a9a4c22195c0e520ce2e2c1958922910318c48c3815501de03c474283e1015607c4058802b043e0dd44408bb51e2e374a440cb7528f2259a1f0c631230e055407880ef04fe0dd414483e10642) (ReplayFast.packedGroup 6 0xa441f74aa98eca355c67c4aa386b60a5a54ec1eb19610bee96282fa91ff20f447f883e952f4c8c2df84bc952b38f45934121807e048493483d2951b3d047b88f8f1be23eba51cc163147129be58789cd093e2c4a535c45b242201dc6864279892609e424a4a4384d2088251cd151069d1326943847a820b132408285c927b918063aa8600838306f40e08b5c862f0a2440a9457062e156e2ad8c32868b168c1a24a1384b2095c7a4414b8296133a484c90914d52486336900a91f719b4884479d807209649e28c8e896f12dc4c9459b93262e5a1c9c3930b3503662e8865b01b11e6639f90bc8e1b2dbc45d459b8e1a166c6f2466f926e2f0405e4063801a018c5ed460d8bd2393a254c4f111f50c267f084a90612087c82844a9a16e4244072824b1d990c6633e88aa849754ec0a1824a86133b3485b8033009a03942fa85db2976019c3d587b5236222cc596860d05ba1b5c1849091050a0c92186c17b151d092e3ce806a818b0a341d6822080eb3fec03a905f21de3b7c02680c51ee603a412c9418818b01d482f8edf009a3fec87785db0c96434406285f50d5e0eb4490824b061a182c92688a904be46c4146936f05ba0c943c58671049a5074844430d8cda43ba062c04d0bb6192c2fa94f31cba03143f087e3028a46c48de936f0c161e6435f866f1c35092e0728ffb21de176c03a905f1dbe00cc9c74231aa5e12a205cc46101d2525a03ad0ef063209a4844825f1ff6176c76f821f21a209f413f821101723dcc03a824b18fe1f843f191c5237a08c42d6860d0dae0c3205cc31904fe087c8688edf04d23fec0199089028654ec1668a390fd205cc42280bd089635bc86e80b914260934336889c903f176c0dd8dc08637176c027844e86333b7c8778ffb06361abca7987e3237a1f9c40f87e90f661f84424803321b2176c521931921be087c9fc90d105ba050c50a836b0631297636490bc94873b7c8778a390286087c8684a399ff600f42ed94f317b61fa400687b300d10c6e10f90d121de3fec76f83510bb654ec16681430fd21f9c3d9881f11da437c9fc867d05ba28e418c831b0d7a1e04370864b00d6012c98591e480eb01dc03a90e3126242223fcc0e9271d0c36074830c8f73177c22f89ce8c13323c25c87e30b5a18221ffc47323c50d8e03a87f90f72482c54a80a506c60ffa509c61b0c3242e2504d1eb158d270e24387c5267e066a253c519094e30da4d1ca6d1346290c78e49a3972e0c5c5b349819ffe137c8024969a1960b048014427884e0eaa4aec75b1a9d255e22f910081db076c076495585a60cf24a7c04d089d24f6a3c9472925f30dc2988024925b255c847491d865e005c00e9353123924964729353055d23ae38a92bc91cb46040cc48a78b8616ec99f8978911f4d4c09d488184260a32438c24d209d209e146881b84de088240bc65b05191f4665a81ce8f874e041924741938e1d02200c401113d1dde01c93e718fd1dc61468729864634f238cced70e5a3b7a36fcb830dc21b7c825470985ea0872377c37514cd0d161a28b148db319b44e74689931a4e8c9b44631840200240f690d68c5f0f5c20b420785520aac01082068c4b4db498e42338c3608ca311c47b0c0f27b45f145cb86221ca20eccbdf03b229922e3cbdf14ca0c445be45718ae246522dfc75d1cd115dea2a85768ae311a49ef455189da11a4087450d890e0bb43e1444f8066502a221c2c51c8910862c58198879b4fe4952821c866327b438f432b8b161d22177d33718e508963128242834f268c79941558d5e2e1a013c02702aa05de1428177034d07363c2943724f2276a0d3c983039905de4c18aa5034d05560aa802702ee07bc2c58e1483df07bc0e68a0f022e2ad20f7c1cd0222046453641cd94762a6c0898b8a82ef009c142817704fe05541a8948f232e0c0c14481cd03ba38549a5838101e6162499c881528ae1d3c06881d907463a3422188311042051413f821f050a03947b08b411f26102c40b86d7142507360e681ef044a059a15ccb771f49089614486371a7d07be0e68ab1022229920e6cb7d05122e5431b8ada82ef2dd4013817715562fe41448b070c6e044452e417783ba3e620aac027050a05544c1837502ee260c0d3c28902ce52845464177850a260c1ba827f01ca2b6c79689ed02ee46920b3ca8514110556013827f043e0a14a478947071a0e1c0db80d101a6035c0d3832102aa059c0f787bb08f605442e18623082e0cc40e641ef887a245c0728b751716105c2088ce11c461bdc3434167871a38540aa844b034e1b5ca478947036e0e1c18180e508e2059c0f783d7044a0f9c205904d1c3218bc4a482b905de0cdc637866d0b4e22c443384ae85df0a2431482a71b163d84954866d18b10ae61c3828905720cdc637866d16450ae631783871aee18a4153828f2552248c58f881b15c5089636b919701ca374419b8a13162e045c51041efa91e251c06b838705120734a2385b90b8a0f8c00b82ad10e231ba0e6c6d7232e03946e8833714262c1a0b3c155071a385423881a70dae0e1c193948f128e06dc8cb80e516ea059c205904d1c3207bc19b8adb171607341128177851205da112ca6f17b9073614480e5172a19b40e641ef87ae0f544a383870c52209c2f68b8b15b6362c7b0941309d23fa20b3c6d7082a1bbc37b8adb0572)) (q (ReplayFast.packedGroup 6 0x1d7a380c0090e0119ee004867a8b6700242d945a38012168a2ccc0090b3115060048540897b002425e480580122012243c009090d073e00481ce93173cb412a494d801232da3e8c0090fa124ce52188cd1cdd24ae20a8e4e923f002410e867b01e226ea473c40b08f1238e0048f23004249c2470cb5b2575230e00482ab28d21c5400e84870cb6262a25ac763096922e64a6919a83ab075452648a582e6229452f8a0b14652296088811316f5226e00b82a10d9920a60049118904b181ca784823a2e649123b4c8f511711d861938e388e4f4fe48f492c484f34e2c4f682788dcb11cc71d46d995f24c5c64745d988be19b46e6446d849a4cc2013c009004d0e7e4988220873b0e7412d825920350e767a182571f210e6e0048b82873344ac3b3901486c71b7c63c900685172dfc612424984922e745364249976229c2115ccc326c5072e9928410838f54ec3f388c5059a1b74277872b0b5502e63f191bd0cda370a004cd67017232240048d470bea00c402680e50516019a05cc0090402071c1cd81cb0732359c072803d044202e44a38bd31be6326c3368ddc81730e746b38399064a08ac3b4839b0172276c6109504817308ac05c80430ed20e6c0e58761073217a49ed91cd0e8e398c1c2422ba46a359a0dcc471049102e60dc80b904561d9c64440b9837200241158201073a0e6405c836301ca11b436b832504410d8e1158da106c602e42ec800904020e7c06245d9801217d401a86651742265c305809b11661fac6e09298817302e4004446d809a00d42ec85f523810d8e1b181b904b6096468e4363837208ac1cd839f06c6184c30d82410ece34421b1c22b08da00ec1b186458bb21b621b1c22b07360e7c1cc8df3192a177c6a3804104ae07ec3f2920b0e4e191439181b90dca02541b190311b311c9e115846d037102e605c8d46823703dc08d47258e661ce427e46a589fe501a351c52b08291a563c586568a9f036c24a44438d0a267a173c04d11fa1b6c946891e845b1724223417589fe153a090c4f1007e0eec33b80f708da1a94473822d02421c9c392883d108607440ba8809118a238c22193b1024e4c3c35f88251052208c40c81b1114a0b9c038861504110f461e8883f237a210c46286a30b5e4a022a7c54f00421a5243ad20b237a48a2094c129175921b673092a290d7077c0c841e3962a078c27784db230521867ac8c8718fa13b48c6482f8bb220ba428c9ef130e2fba352c5dd0d4a4a9c473482da50627b44308c9c877b0cb4430928283870ef40e147a3809a00d44cb863722d519e695593868b2b165412b909a8b2b3f74128900e8a73483474442678c9a099a25fc3211cea2c42258c6191809107623b91c2835b119c7a081a10896118c7dc81ad1f5e092647091cd002a005c49541ad88c63ee42f081a1089603e40d68fbd0bd2220c8d980171d4209247da885109ae05144da8f830962362c4a78f55097e0b0420e8f70897f3a8401e8595296112c601e8643065a0fd429c92a10ce61a1425f8f7110ea0b0443642499d4217a4258803d0bc219fc7d0804f0c963e0c6ac86f51f1e4d5c7b88a8d04920c9c33c8f648b2b03e43f087e910d61f1c790814502863ed47c186f51ab24d5c7c78f71049228b44d08f64835b00f42318fb90bc2068422582d9035a138429c832d1b16226c3f487e70f8e23148f68595297d09262f082488c7f4ce41448a6e893b24c46c5437b810a263a1bcc1331265068622881a086131624a3e41a18896304c5f493010896304c5f4846322fa06849ed917f0bba1e8c1848173226e0b5c3968043206a00f412b81ff0fce1f94416920b06f60de41d08327118645e4205849d1216199431f8ec50c3642da50ac18b196a270224ec28928ce2bb424e8b2891872fa40d084e916391e8e5f4846322fa063c184cbe908c645f40d08308835b0b642ee867509c206b443a886b0fd6230c787889a8613112c2cb41a188a2118c8be8c131cbe2c2c225830903420a2407293db22fe177472589870f461cdc89b903504ae4ce23d1cf1309a245a481a804f05b21e8a184d3db22fe010ca1b818f206a0b6405f8085061209345428a1496171144609846322fa4f6c2258b0b238650da585c043089639c45854be988ce373a21bc023086d131e2e484c681b3008c06c4a9d87822a722b9c5e10ae507060df81c087ef0e6c696401f803e0fda112c22525e91f2e1bf87ca97bb06cc9a44a7580ae29d20b5c01502d51dce2fd877297af175471849cf8bbe273a5e2c5e91ae523de1cc91fc8b9f077447b4437803610da263c5cf098d0fde00983f689d711a4275420f81962fa208ac20f02292efe79888731eed2ed61e19504886b174421a8d62970722ec1214b7fa35e31325becfad09de136c7d84b77a9a213bc26d903e96e30afc2e8821905592dbe961847a96cf159c23e8abc968305144a74b3f8cda35d259bc78b234d2cc667e8f689607093484c49fd85b2458a4afc481160513060b2842f08f2257c23e84c1180515ae09591b90ad627f462084a118bd2c560f18e6492db00cc0fd8e1d0fc212848d4457388b601dc647896d0c32116c12c87770ae64b7a585c0bb2a7227ca57cc5db0cda119c8ec84b8846747141194aef81d24942570c0e91c6d2b4600a808725c92b160df81b703252ae60cc8a8e8523473c424804f090a) (q (ReplayFast.packedGroup 6 0xbfc7388ace8b4b0c242d2873313aa06643b28453084216ec73885ce8b4b114c18484210b7616942df8e77033227542e7ca0d1c2d169622983090d0a0aac17682af026200842dd858b0e72121c93e89c1048a3cb456686550c7d108634282ab03be1e2418e83b8866b1954071430988a616ec34287150b9e0c240ef827d063a2e72184c5cf2652114c2f48121064a0cd43548237010a0c2421091e9113e14dc1f98a4912850cd62e7812108a60c9417685e90b7614c461b85a5066a245a2d2c715265239dc14085a50b1639bc32a865c922f293c5f3811716d10cd60908c370a622774181869323ba20d44678335082e29cc9b98c0e8d531aa409084530bd24e0c435c4170ee3296c5ba8117180d0c2638a83091cee0a32354c5cf02420c9415081f123d2227c29b83f307f600ac99484530bd216ec0228e6f016a0a044f945cf8e2a4ca422985e90242173a32ecd9b0c7d173e2dd8d3d148608841468e6f13da28c43c3842105ea121c32a8f93053a1a8431f445382424d5a13ac0ef0b9d048635486ab02421cfc229891d111e21ac13a89850ee207744bd93510cba297c48b8cf8930b0a24197881c84eb04841c0891d04361cd435486ab04ea194c6b142758d561aa448e888f02421dc4229827490d71aac354891d0ed621ac604497ba69603024a5d1b3002e501a49ac86518f9247648e81210e6a338c3a889af08a621ac39f83830d521aac5ba8e151982209c20a90ed10462bda48ec45310d6048439a89af0f0a338c3a885f90d8e0e0c48e892318b20e3c3369240923b0e049e3838321ce19b467490cc88a704843c287350d561aa4229888f198621ac4d7827f0bf2338c363825f129623c40c181890e7e0884521881b00b618a4546813b2326105c48e84312755114e090818303121cd43c28453135e17e44da822088a704841c186a90d5624d41978452926b21ac05780b30d56473420b8cd512f624d431b898490d7048439a83810d521aac3c286f50dd61f14931888f0ee221ac0ee80af015203bc0c18b1511d7088436689b4911f097c4a5865a90d71bd409087350f8a498c3b882758e7e385210dc26d2871048635486ab0f0a032c09087152652086c37a86eb138649bc32d941d0ee2077433c421b8f0a0484475858b26524de438a821b010a062c90b89af090e17e411086c522a209d44d4421b82421aa40b1871501961aac4358e7b043626bc32d8453903a0a3210dc12102c639ec3c2932901961aac6688cb911e208e4338877082431e149128121043610844478ae719a2088436493c715963cb452184529597248c6548aca911f04843c286ab0d5234f410d81990e66032c4e1865b103a260c146421b99da048410d8d3d01961aac6618827051a2b3c6108881042a2a5c318858b13821b1c447421b82421aa40ee80ef162a09fc67a827f015202bc0ee86eb04361b342df8185035133d63c28cd124f64c8c36481851369086e06586ab0f0a1bac4e184bd0e66086c6f64ced8242088266ac8ef11710486191812119aa2bb45064cd599861bd4355817319aa02cc9e88ca1082e2c1c7f18dc91372165266ac6ed01961aa43558785051a30bc32d8cd513a904860cc80cb0d521aac2c58733135e23bc32d94391e5a18fa036c06d0241074e03681d2914301b445047d780da1f5a3eac06d0fa906c603681b099c71cec39a848699ab1ccc24345b18e2a16c23a0c7850e8123fe2fa88fe999b1c549f048dd871a0dd446e84ef256523761c6837511b9331e3ac87871aed330e3c58289065e1aa43558cb7903a19c21a2c3450d5d32d6205930c8fb709346e045e384ae1f6a1e8c5e307a132c61668d6a9887117c6214c9d8b422c5264dc4671d21325677188731d5526c689f89b0991310943d34c8782c60df40ca4c7da7160a3263cd49d2752132a638c7650aa64742630c25f18a5317e191920087e30fc472a4c5d9256104a629c27f16892e3e3368bd695ab2b541b2836d171d2b5658e836915a9263e666898e955f22945574c4f9e2a29b2620cb55009e490a61dca131e5520b64168f2c98730cdc28644b1a226443c25891209867314c9b88ac2985f0cbc146865b1c2d3086138828c9837482c3fe4c1999c6304e16c82c100e9197e32f9332897f00fc8124009801212fa428c00910a128560048a1497ff002460c4bf7801230e2386c0090e192a5e0048a968cdf002433748bb801222ea5f7c0091a35270e00489c297db00246c746258012189233cc0090cf10bbe00482ee839b00240e64be980124ada286c0090a192f160048bfe978300249c2434580120d125d8c009233915de0048576811b00240464bad801238825d3c00925992e7e00492fa973b00249754b838012331a5aec009266d072600481c88a030024280468780121a1a574c00915d11dd6004877496a300245e049c1801227024c8c00913212ca60048bc48dab002436a4b1580124812588c00922592c2e0048e8495f300248ad45cf8012173a576c00921a92a360049154950b00245d344418012110252fc009214929360048b5c94670024728473780121cda516c00916a1282e0048c60936b002467a49af80122e7a4d0c0091621263e00489ae80b7002402d49878012261a028c00900a1200e00488028f8b00243e247bf80121efa3d8c0090f611d3e004874e8edb00243b6475f8012) (ReplayFast.packedGroup 6 0x61405780a90fbe261a359c7330e72121a354d23717091a963e787d68d4730ec12d8fc48c2f10e431445af8db600f416c814128261f9c2d788c50c2d15862b091db0eaa1c5a32ec2cd05a241221fbc3f7015202bc89e85a10fbe38422d2c0b5015a169232dd0c9044117e620985e918b9173e02b86d08b4b226c01545778ec61b1c5e245719d12095c749452f93260a743508ad28a4b401c5dd8d748a1b447c80384b58bc205043958b4689630a241978d1288d3121c38b8b10856347a4158442188d22302200c7e70b6a1e7a184c655085e149427f8d3085ff03a47c042ed85120cbc1c384b51aed09161ba913d17a5080e47a87be83e30bdc0e741039782454206cd4651561029e14280c10d0a03641018325233e0bac05380f101de07c458a85a126ae174c50f80e50b2a37246d887a307d1029e101827f020627b419282eb05da036414480c1267e0e6c0ee847b1f26528c5878d9b014e4e0c298948905162ac408988148207030479682450d0a0abc0818e7b143d091638a87bb0699080e06086850dda1e14190820281b3030434293750f0a1bb406c8203855a2d6c0108b5c83e303c4077808d130d036619093748183030406c841701b2030434292210e7e07c42f483090d66080c74182ad131a1a246068017004200748d9898708fa108467188f10d8a421c20a42038d0a072e10186b281b31a1406081cb0d560364101c6c90642302206cc1cb0242030434292211d064f1c19b820305fe036412242ff943e261c7b0420383961a14060898d1d06303492c41cb81821a140e593c706fe51e4359832516d5072e0e58ce305da0bd411041cb84060c2406c827b0396030434292210e7e13348ed82ff055e0084210847f16b22fe217fc337229a09167b08a1e84071cec0e580c10e7e09fc142914d05121a1491086b30aee17a476e893d05d62fdc4c38d810ae23d844af41cb81821cfc39d87350d0a07c436991e91aba338c08391eb1006229c26792db0916072c144827f0cc5072e3698ce3018235748f491eb0e7e1a1408384cf25b6122c39a873b1416006ca2886b30bd2036424040c1818214dc34282450e761cfc06085a503e2143439a852f0da6338c32d885902720a2437a8e010802240c27e81070b9e133a060c2450a1a1a1491080c1130e0bcc17582208183091439f82890a1a1a1491081f101820abc68f8d05002e008400e820303960bfc39f873b0a62229c36992e719c50bfe141838484071cfc39d87350bf223bc17f8ce108fa46ca060c50d0d0a0a8406086a525261a8c0e540c1848a0e041bf948f0e761cfc144850d0d0a488439a81f10e46476c32e85f90dea21bc4778e0104e213f496280c108fa080c258881516fe045c5c344b188fa171c258465d8e7e1a140e5840b09023e5c1c08cb307021cfc34281cb081612047cb8aae8b9f030496d45a58d5614da122c50d0b4a091439f827b070a0c2406c8f970902173c1438af726ee0c5453245cf84fa1cec39a868503e21aac2fc828710b20ec447142458e7e09ec2d28685055e008418480d90e761cd40f885cf048a16ec31089c28b9f0e142408f97075a2f8c54545a586121cfc06c827b09023e5c19b872315163d7401f8b8f1b1514369e3837f273a143419b85a517c60e0450f45a5a78e0dfc9ce873b0d0a07c451586ab0dd6230c110450d8d0a3a0c910898701b10fb628286d48613036439f868503e217a418482af0556347c00b80210d6646cc17f847c861317a434281f1061220742f483ec86131a1418482a1002e0dfc19b85e901b21cd40f8850d19c61acc8d9819b0dda18a42188255071e2f8a286c68506fe17a40f8881686131a142f4873b03e232dc342837f0bd207c440b873f0d0a0ab42f4873b0e6a07c42fc88a719d5036639d873504f61a14184837f0bae0ab419a8acf051a05b428685e901b25132286c27b0612175c1bf8685055a0cd45678337051a279405e873f08f2021c9d584170d0a0ab4910873f0e7608842088b9f0d4a476c67c43358d0a09ec2eb80bd24421cfc39d81f10ea2338c40e85e908f2021c72091db0b9a1044352841686131a1413d85d7055d0bfe39d87350bf223bc87f427b8d0a07c4090830907061cec39f83811a3e0abc1558021003a04c417f827b151a0cd467182f50ea24a24286427b86120e0417f8685055e008439f8d1f0e7604840f8827b0a1b229c224427b86120e0c1c086850e7e23940db8d1f055e008417f842125060aac67182f504f60a3439d922288431a140f88df919f217a442c42ff86121a141c082af055604c400e80210e7e1cec39a838305fe0bb42868625066a2a348cb8421185e4cbc2f4847f13e5108634281f10e46199440e86550bd212045ac863f1b162f5c7ae433584e60cd456c42ff8d0a0c241c082ab055e04c400e80210e760e0c2108a8d0b4a338c17f827115b2488c07145a586120e0434282af00420aac0988421151a114c9a9873f03e235042f4847888a709ac11f442186121a1439f8121264e0c241c0873f0e760e0c090868505560abc0988021002e47ac0f886b3114e46cc1228b59053a24f44978be30cb90c26090868508a616ec2f4830923d60abc1558021026210842d282450b9e162c9a98f2d152224f4497865d8da6522431f45cf8b761adc01081310b9e066423c93528b9f111c2c593230b7e)))) (q (q (ReplayFast.packedGroup 6 0xc7c3eb49c39972322c01281451dde3ba433684d7184d26d64488ae712951f5e3eb82208ae30214a2645398ae2096429c49a98042021449c496b92d632124cdcc1b0fc925ae27380248c6318c485e492f94a243a451e831314fd1c9636287252179246e2bd8f891ed1244e1ea840c9133017c202454fa8ce0cbc2a7403b80762262455c5e90d0a261244cc03d006e3cd227bc015003613da279d1b311220054a288cd684ef13cc208806123661ac41108f2d002a09dc73844f38ea21bd4208806123663cb400a8d250a8218b21bdc02504ae52ac77088ab12260dec771885309ce043a1bdc03d29621fa444c80850bc2010c1bd944d1d8a3bb40b9844b09ca160c279872b01ea03dc77889e71da9244ea5582571dc222ac01e94b10fd2211404280ef01e209fc73781c124ba170c7718043122a0882455c13105823b52429c45f1dc51016202852b081108ae963822b27e10dee23b837a8fe700d42ef87f32362211445483cf0c6e370a428c7ab107a54ac04d83ce8aef1e1445585770c62547a3fec7810efe2bf23fccadd236d1f562b3817d157118262f086088f53421479647a39fc6366c23b8ec48edb21e40898a00886310c48f0459b8dfa299c2cd46c1a712452a35bd481059a0adc7f6468da93e1a2e12b8dca8ba71a1406086b4859f0b3c36e931087a31b741e845c18faa201c132452583324ad4558450d875a35da20dd32f17190ffe29b81cba8f20096775911d0cda00946529061200e1b647bf81cb22221864228861d1aea424c12b808504d243e411f833706324434a578292839724c41ff86c11af100960129111082e0ffc7bf86d9200d009630c841b194a41840128417082a114433690070a4a187402190931d8a10b413484770b924fe488d81cb0a190ffe01286e508360ffa2afc02f0baa1fe224cc5f51bbe4c0c3fe441ba23a3bac20a84170442401c13f805f27f21b647bf80f101de1e8c888861d212602141f0823f0f520bea1fbd1071c4a440a1d7c03f007a477a127c199157a093a19dc95b1d1a362c1468b551b7e214c5f187b511d90b8605487df15190aa637b83ae830b0aa434682ac80c3010c8d98060817f121c19d876c80c30b8405f93d10b7a0554021818500c2133c010801d1bda02ea030c0bf27a216ec90f930102aa0b840c289d521161d2469b85c10b7a010c04b83f70932065447a8061085a106a24cc74901e23b1420dc5690e9618fa1fbc9d51a6e264c3578c9d01e23b144f98751084a145c58d9206830b0b8405f93d10b76487c2e085bd0ba605549808043012e060c0c4892f038a1f44845841b030a12642af83f7122512664978b77059a1a2c1fbc63f049a0b6486241858306062449781c50fa2487c23183f716ee499c26d82cd09321a2c0c2896b22ed1a2e5068085068e04c490b82af0fbe28b460c449989b613bc8c441858c3218740c28c050d3a42ea1fbc463125e071490f855f184630741fb853b090a06148b643f788c62c340c4868b1aca34ec81b8b15067619b4395891b055e0fdc24c468b849a36d220dd3d10b76487c2e9841b16ee499c7078033008652c43f191bd0d162b4c12686b7085a0f7c76246b7a476339c859468b88a206846739166883705cc90f8b7b17122e0456b841b20664f248ba42e1817e025c05e82e105122e1c40a811101b1055605f81550b1d0d161a2899282ab02fc8f885bb243e17042dc91f3008646cc04b818b031e16346f4943710a2124c0e289f301521f642988dad0e2a2c540aa455f9d8a3184737449993f23154614849f1a6230f20c2cf0b2052459430e90b0817f010c04b80bf236647c48f985bb0b82157c0c58185031e1a2c07780a90d6e261c50a87d90a62266c05484450932009c480499b8512519c4cd8bff02a91a2e05f80430d1607144284991876e1e424bdcc25121618cc626468b8dca02fc2af91f3142a4c04845868b1925157e05e8043017e27bc05f804323e2482407880ef0b8247cc3e8855f00b600ac0438e068abf010c8d983de817f02fc04b93d10b7a157c3728c0325d21a2e21289f28abf059407780f101521f446ab901d0abd02fe0219499017a02fca1e8d6d01de03c40418be11c5a1a2c3e8495fa04e157a489ceb9006240ec824904720663f948e3902b078203e433a85f300fe07a4489492f946606244c8471b807a095c16993f28cff024438d832c87bf009c11043dd849a46b204bc40b0cfe4c041ee83df012e465c2dc8013080e13fc4978f3b1d6a40f423380e90cda2fec14489de925f24bc4af86d91d35257e33686d91f62378416c87e30a8e46f47a885a70dba087c7be492f9f5e3c6c48ec2590bfd240e110827f0a111bbe4c986ef172d142696285090e4d239601c8ddc9187128461e48c1952a2c5a453cda516cd21be095852127191b9602186e490b7175c3238938903b11ec7c98ab0878f0f1c99847778bc209643bb4817a8120be23ebc27d21910abe0ef8c8682630cdc50680851af6172422982af24422c5400b8131130e216a30ec61d049a114459f47cf95f2468201dc03b006a010474447ad8f5a0b3492d47ad9aa63aaa3d1c4730086021c02f860303da35b405d827511ea03c4427827f122917fe07485e118fe1eb43f4800b1a510bee8ff84090bfe0bea3cfc305142d1b1e36381210606297469e838e8d8f0c0c69e8a7a8d6f) (q (ReplayFast.packedGroup 6 0xd0c9ed818b225e175c22f94691dfe2c543fa88ca868702148a38463068644bca2685e904f634ba1a1d147079613b42f3883d23622c6423c9283068626bc58a832496334d4ca348b159dfe0b745e7437789da0dda587c02517c6480a586cff904b23dc257fce710c592bf691188b886830d043a74aef9a2a2abc9ab4ae7865e2f8497489ba95c3051463a47f38b5a26923f3c7f3150518ee2908f8c889b13c40a0810f0fce18ec22645c1872e170256ec28127f12ae62058ab8928b19f496246b78a6225120eac41503aa088215ec6b705920b4c15e8fea95af1bb437985e90d661c0446687550ba12b4e8168fe71b563f4a568d31320712a6680f82d310da407c837843d07be3c1401e8b63018a199408b8c748c4b0dd40b18bd2846f08dc31246e78dce2c1a1aac35506da399a053c027064a029c54c470d8e1a18924a3c4cf03c5193e1448a5b17b22cf460a8c010c9e376a2b9d17b231a3edc2b9904485070a243588abd050603544a34acb9b36051429c4abd8de620a23fec95b1d1a31046c547a18f061ff457f477b8f421dea55cc2211572180c962849704392ae602f8414956b17a42e94aaf991622ac3f843198c5a2bb449942c5aa36125c18c406d858a01b254ac46708c63e02446d03308b63cfa002c00511192656a1692ff1152127c4ca4a8b84fe4fe2540c9ff12711c66243899d0ac516ae8e493b10e3216aa0e4c26d039118ce3198a7885af0b4c16b8ebc8f2f03dc3cb4a7f8b921a043428e0a94e7394c4ce4a6f808602ea501c147140523be47784bc94cf50fc08981171535297e7548e8f0b3a3b6a0edc1db1399295e7f193bf1b35294612b8eae8ed3032c021876892e347d42984821a1da21e40888a00884f0b0476c4353807225c20ffd22b03fd056e5c584271796295c625815b14a204846268a3d17ce27dc0ed8353256220c441093670d962eba52bca510f0a056c0908589244d29466288c4d0c6a2c5a520c8ef19c5109e51e828d0256109c36480e10cc226b41088321148236541a1848694832c5c62687852145109e60384271892540c095442794da2ebc6268a3d17ce1e0c5c58311084e20d440c9361051e313458b8111156a4de48514a3d82b6313458b83231a7a428a51ac3f3085e300a4c8c2d90a8d084e10985368e533f3c75b904315c2411237bc6f7132116c61da81e08aef1e146aa42f996ee09645be42138e5204843c282f9275627842c585b1051a4a24330938b042a084c10f857685f328cc2c582f894674d0c45c478f87e610de21b84148f031e3c91143a788e6124a189c78106260e9a348c6c30d2111862308aee9463366c5068fe2944f3fa412c8f668b33119c7c2414b839e16640a54a25946a289a4bcc63f24fe03624a2cc370049246e22f8e9492070ec4146407598320b4403a48cf92362cc2450ca7f15022892411c5811632160458e8633161915762ed855c83a7054c0e946f982421e142c592ad0df1181620583d50c0a17421a7c0430ae202dc1a74817810a189221bc0610821083e107818f12f10bee46788a084070cbc10142f9824232220f6c5d518e903460f68417082a0f541eb805f0c060344055847326c609fc07780f10b32087439382052429034620a860300be105c1eb83d503da523c13f821d05f20bec48192c50e4e08ac5b9947d102e034411e843685f31eeca47805f03da035c41185c9040a0be401092dd0546380c689485f90be0c92472cf91128a41b4780901b11ca452a50bc5f30bea41da50ad12f20c63bcc4f7c5f51755279e2d08ba692b3256412682591ec5279646087f923190e661cc8f8a93c7117c5d049df91da4a34a1649a993da3ea2186c25b06191f5e9f780248dd31ba47d0435d86a244f41ae436786ce0d9454747d5812a1f520aac47702a91dde22d87768d970c8452e44b18caa12c2236c5e108d9171601a8ba08387079c0e1402380461f5a2dcc26917d9023e542808e8a1316e42e24437802a10da263c6cb098d114e00a89a884ef0e0413b41d597921422044c08908a507460e881d49137008444d49c38bd24faa0e0c1b3038102360df808c803f007400f49b583da2dc221ace430869132e0c48bee82d7008c0b54105820a132a260c587098126ae63d8e9c8a1f1dac287494d9a721dd2452c02f15c11f5e00d8ad08b8f00d43dc45c58b8a38aa280c501129902360d9808c8aff15fc97840bf90ee0bd405f407580ea0adc60c4561977a13b469a455d948254ea207c0d707e64b6496b840f1ada523a297c8a5156109de9bc828904f639aa0ecc2ed2946076401282870aba0bb420a8a5683b30a1c0ec82810aba0a2417680610a62088427a820104ee0d44587852f044609e414e89d30f6e0e8c4188801019e278c130452fa32e13cc6c5895b13563a3213bc2ed0aba14dc03082870a5e1ac43c3922304ee18fa177c62505dd157604b828705da29eca51802489e73a340a18be285db2fe42e38061012e14ac17687bb09e62194a33934b0ed61d7448085e92366252c00a8019162223bc2cb856089e70a2419dcb87102a045c14542ed86762fe42e3852b0ea21e2c6568c8b084a3814329865124c622ac2f491b3129613cc00a91bf0aba24fc1438d2514de0bb43a5433b8b8e025c03089f309064e2c56682790675171e53286fd17f210544da927b0442017c4e185c70f1a) (ReplayFast.packedGroup 6 0x3a4c01c80070a72071c04685db066a0f6c14089ed1ded03ee00380fb038e040c046866d0bb6010c762921b0ae20534372844b08ee322c0b98ef71dfa186425a8f010bd24f5c77c8c630582152c76b41c7838e040c046800701f619b459185390086021476285710dca112c23b8ef713aa3bf430c84b507fa3c041e08a0d0b922bb499243c18d824b6c2b542e9851a0abc9df41c78206023400380fb0cda071c5918a430a720a340218ec50ae24efc23b82ae838f3b84046800701f619b411089311dee186422884b903b23a4c23b81c682070a24046800701f619b4591808d0cda14e407780f105d2087c76183df02063b5c01e82c10a8d0ba6078808500863b8413f82211cde170c48a8e5f038f071c77e40fb9de60104003808d0cda176422f925d1d86211c41f884104d21fac8de920b05d214e4737861301f61c8c10f8ee1080618e436b862d1e010ba6779845f10e5001e0468ec9000e3bcc0208dc90cda186c3dc40079d92372430d8007011a176c336864101fb22f43f58bfc800f3b2430d808d0bb60794225846308ce114477e8e931dee06e49ed80611df23c0477d83c10cea135436d88c91dc2001c44a8ec2800f3c0404685db000e0b741748ed7058616ac07e40079e0202346e48ec90c3614a47798007089601842d78efa800f186c33685db0c82509c00384e31de914a602084e588be191219ac5db1b8231fc74943138cda1f9443a87e2838f0234166803d29621f8c8de87e9110a071c2a88f011de6010c046830319ce3bd465a8efb144a13943708528857f3efc7f38ea70b8a3f720a6c771066a0a2433780bd08ee26ec3c392231ce233843378335051202f42c2814d08ee39c43c386572446105c14489bb0da2298c05e84770bd6175c1978531057e0eb42d8938314a620ac1318973039d0afe14480bd08ee26ec14385eb130a0a241979383044220ac15f8384829b10946c28cc3029a19bc1448335017a11dc20b414d8cde39c490d814d050e287c53d8dd6829b19bc1448335017a14c42128d8508ee294c738921b0f0e195c4dd92230da2175c2c285b1043e073c3af814d02e229fc71782dd0cde0a2419a8e71243602f423b844b0ace02541438803109a2a3c592831315f5213633285951b9236c42e28aa50119200e650866515b637246d887ed07d119be19a87870512162c0c7828110062134911866f11d6018466948eb866a063c4268de9082d213619a858b1465200e661918a866b0cd42df8e70866b322439a8787066a0a2405e884d11d60a2449b828110062bf491184170996141c20448eb8f0e10dc57e484d866a1f3464445ef80622b8219ac5ef066a1dc23a3c2c103ed0cd63c3828105121d442128e7119120a1c3a3921b066a213405680b50312060c475484d9cb20e140de834f05fa4c7a2f7c5ef0f0e0a243b884251ce23224143821f0e8e0cd41928135958e04d438145ef99861094a824263815a07843af40cd88f2258c24040c784c2098c06380cd0bde32aa3eac9ed1cb11d167c081431d3d1b069bc838104f61d22315c66d0b4e175453446078766320a2f3cc4f17cd166e33689e28a4f181c23e434380be180c20242e1815e0b82112c6d91f1506061a1808d0baa060480a8ead23ae19b41128ffd02922a84a964225811a0d0c7998ead0abe08921a1c3430302405480b8ead090b13943a24343a7b6406c0468181202a3ab42cd82e7044b087c7e241819d5a06047998061089611cc1a1840b044a02321a1c1811e66018423b90170c1a406c277872b08ba302a112c66d202640444d38527052506060c0808d012a3ab42af8fc50686404c2389017126208921a1c08d1d5a157c7e2866d012a475c0c0844b1b2e4044205951b090618aa0c0c097012a3ab48eb808d202200bc0c042259e5a1f520c5d2db044a369c9af408d9dfe12141a18eff20d601340c590190bc200cc04681fb0fd21ecc360847300c2179a360d0190bc20d0c77f8033011a07ec3f2920b20d6062c89b81a1242221344b6913311fa102c30681550d8123f680c85e106863bfc019808d03f61fa43d9906b009a179e47e9142811b062c0218b150bce0fa404686e51d8a15c490d847713aa4744876434383162c5477f85e7090a010c1a18b1907d10d0e0c58eff090a010c58a85e706862c660428ec504d2191c23b828d055e08fa1a1d0190bc23bfc01981fb0fca482c3f487b30fc212140c590a7239e3bfc10f90fd163244dc0d0807f14c2484414884a1068644cc035840b0292450a58cc5e70dc9121680c84851f1d2c560c58b151dfe179c57f866520320a0458c90a707d2495a58cc6652032179c4f691370c3235d4346822f0ae12c5677f8281162a186430d913713da429a58ac5e715fe40642f08665006635d41f4868d011a486c0428d251bd207f46458a6f0b761f9423b920b228e18f4395854b22952bfe0d686e503411fd62728a6c8bcf40642f08eff00661fd41f4808d29621fa43d98eff01ca01aca5d85e68feb178477f80e519b638742f3c14320d6087c87e44858d1a17fa0c5d12f08be4064439818b27fd0d0e24184852a3644ca0c5c3e9011b1a3480c8beb059a0b6404690fd22961a140c58e87130d062e16690fd05b2452c0c592c915da4cfa0c5d21b010a040c1da818b1c8e090c14689af15fd062e08183b52436178412f826920d6))) (q (ReplayFast.packedGroup 6 0x25240ee80b314f602ac22594f129c22a5204eccc101a20054010894903ba09fc055844b0512027408494f1152a27b46908b2329c2241a04eccc101a20054010894903ba02ac225809d01ae46cc1ef40d79982034400a80211292077404e80ab08963e4ca708f9681a3034406b80ab089618fc14284210d410276055844b0c7e0a1414480d912f202742108f7481af034413f87bb291e3304055844b01ae4d2c9a3850901e212ec0828f9707be17a44a59157152e040c1278a8e820b330406b85090156112c2c78c71020a196430b41059b5a165a078c27f01ae4d1c9a587bb0156112c142828902123484a788a9516461e8454785530ace0d3457d8af108ce0d5a068c0ab050a00640688a7b29d9034600c80b3269609fc06b9347050a03442078a7b161d034613f80190166035c9a3934b0906465c055844b01ca025c3fe8a1e816709fc055844b050a0c5c412863e803309fc3dd948f198202ac2258285044202cc00c852327f210540a78a951a0a03440788105148210820a7c22104fe523c00c852327f2105405980ab08960a240a7873f00ea0f7c5c3414fa91e02ac225828915d203ec06b8488803302cc00c8ab50df90066059852b099a006407880c10e8103c63dd8d050156112c14488cf01f6053c1ef881481a31eec68282850dd64ab41c64019844209fc00c87850e4a1e6439f8dfb043a1dac00e80be803302ac22582890b2e00642c6934b138e324c31f88150c8613ca059d48f0156112c9ad8f931f2e105c20886c90f3214ac4278ae881570a140598a7b015502ce0558285071e03443ab80f101561b1c0ee86c9195e0a140599123070e226c28b40f181a21d5c7048523050a02cc1c680c10d95034605980d1050a03c436482ed0eae2fe499084170442104444c81cb071a290436541cb81ae0b849a540f181560a1414e40d1850a254c05540b381e202cc7d580b303ba0a1406580ab053a108436480d7269632bc2be8e6c8167034407880b301560a1453d828501961b243658caf0d564c844c784bd11de2a5c6708621084211dc65e40d1850a448c05540b381660a140558289011a0344336892e81a302cc04680d109061b5c33680e50462169a068c0b3000e0a1405580e50842023408482212246092c068852b03024c6a084c28514f503c6142838f015502ce142837481630fec13a40ab816602ac13f828501622c1c5f182230c9d02c69a581ee815702cc0588043015624f41f140ab816202cc055828505da03bc7318f9b00864c3408240b3816202cc07780f105da398c0f741058e820e32078c0b301e202c402180ab04fe04140128c37082a0fe41fd83f31982088410e81d50cfa0bcc3af822a820b03bc078804304fe0394030840b0c1e398c2148cc109ea1f645268a1f295624b401893a529bd02ce055827f01620a1414487bb01660f045f189ed1a2e0884082840b04f214c4579810919e203cc0ee81ee82131b4c39884870ac61cf43c8410584fe0f045f189ed044602cc0558351050a009461b879b051250ec91f8783074a20c44848801169634645f28c528167088466080b105da0f5c3dd948f015609fc14280d10a560f042938be308e2345c0f793c103ba16cc731858b0c1e1d3c0828d9d021102ae05880ab05da14a405981ee815702ac29b81cb015709fc05882210a5203c407780ab004a10549f78c3727f2375c09c83db92321d3a055c52901de03c4065827f050a03940308155081602cc05584291baa261c50f8dd70e9e24645c182bd1c4e0f6c31245298d420f02058c28901622c8c490887311f502c629480ef050a03c413f82211942330414480e50ade14d4a55908d22d6011c027892d15160b840588ab10af6248461840b199820b8430180b1015624544a883848af7039492a811127fd14d607780f104fe088466081c1085a29341f093bf00b6170c29a821d1c1222e22b7c0ef01e209fc6eb83e1277e1dc429ac27f04424c7c48c931a8a5309fc14483c10c46329c92045178c1e1a9c01544e3941a18846d144d596064032244c075170d10a6381853488430a245c388150622515a1fecfff05b2442a1efc6fd1202102c43243db8e924c8c4e1851687830a2459189210cda3e0c2ff8eee857718dc61241538bb62b8207dc2bb0b2e006644181530a56252c37882bb19b216341e091b30032005403085e90d6a1d54380927329aa03ec9a58af7022e25ea1e0c335057646cc00c801500c217a444181530de214ac4a5858d19b21ad43aa870124e6535407d934b0c66242a0a9c2bb0bd21ab43408db70a9618b49eb91b3003200540098061012e335c222938b02a635648f78f9e82a735c40a942bb85760cd635886f505d90aee19a8d1505750cd603086b10dea0cd40818a0e857717a403081990ba6343c5628e152366006400a8013012e220c0a986eb0de214ac291894b05762c4424a89f30d2a109432d4335a366006400a80610bd2025c441814f119e2b1468781530a56252c0e382bb82ca243c4af41c7857615ba0a9c5e927ae18b44b84103820615ec17641038b2e0bb4081814f88ce1d12081c2ed0b2e1144081809d12b20e7c7d3410385da165c36b8103029e025c65c414f85da322c511410388ce069207dc78b237d01ee2768420800f001c75640398072053c03d86a480731864215842902a61224352400781f6) (q (ReplayFast.packedGroup 6 0x13343fc80551f6e23a4860416b871a00ac06d8af9066605ac072843b0bd22792180c655198e0c044f68d7c879354e402186e50d4a18e4015863308ee474415086b913a90c2625583090ea232b432a840b1a6206e41e444ab995a12aa184ccad061212ac205924b1a621a945624309884a19547388cad0e8a35342988309119d1d163a88cad0caa287c29883c907e64e0c69882790d4a256239ecaf9039e2c242c846cf88ce246a33fcfd704a63cba164c67f20120b2480b467f85a60b3487d465f88ce3dbc1608f3e8a0315f43c7833a89bb28a453b8aa31495038606c821f017a063c07086c1075a09fc19d42e982424cfa070c2e901b20aa406c83a9075a02f40c7818901c20cea231ca8d0cbe294c20440e18cc2188407084970a0219fa174c2e9082e03641d6804306ae188419d42e98afa03660a68517075a10943a880d90f16322c57e9223102e194c6bb843719c2101455740d9884a02f40c78189029a0eb406c82e900c2010c37286a506ae020426e846314720e1a231c0430d4a0f8638b828927a2183c2de894685d31dc405e818f029a105c35882e908be30949c185e485d302f40c783e105d2408a1f0c14d0d62199410f80bd031e00f4174916120e226448af42e9829a1dc420b86b1017a063c2318c25270639e206cc7710a2e0a04174867501021b9406c42e9875a05341c38425017a06241408a8d176204e46bb808507c21b9436788b88033006417442638032098a1a7c019069d084e00c82128d830064360472580322bfa38bc01915cd1c1e00c876c804f009c56b41db8032076a373c01910411b9600c8a6e8dc3006495c415b8032056a2d8c0190b61083e013820e8297009c0a546d18032240a1d4c0190751080e00c82028c0b009c30246ab8032262a115c027045510c601384308ae300642b846a780321e8a352c0190dc91a5600c886e8837006420d467d8032216a2d2c0270b4919d600c86d08b9f00642e7427b803209ea337c01918f10fc601383f08cb700646104659804e263a32bc019257d193e00c88e28c8f009c5da441d80321072322c019159d15ae00c856a8c730064a2644c1804e1302062c0190189132e00c84ca8c6f00644134633804e4a3a318c0191101188e00c89248c430064997461780322772307c01912c9180e00c8b6c8bff009c7dd45d780322b622e8c02717c11736013929a8b8b006456645b3804e45622d7c0191ce516ae00c8a748a3f006428f458f803227ea2bec01913c115ee0138d128adf006493b40db804e036a2b1c01915ed156e00c8a008aa7009c3b7453f8032175a29ac0271a0514a601391728a4f00644db452380322d42290c0271991145e00c89368a13009c93944bd804e4782244c01913a5091e00c824688d300644dd4439803246e2214c0272251108600c90ec881f006443c412b803204aa1fcc0271cfd0f8e00c87b687bf009c6a043c3804e38ca1e0c019193d0e960138c2a816f006405b438f803225fa1abc0191d890cbe00c8928862f009c71a42e180321efa12ac01904a90b2e01392a8851b009c38b428b804e23d2144c01926a50a1601388f28507009c478427f80324a2213ac0192895093e01393f08477009c42c4231803247ea0ffc0192385078600c93aa83bb00649bb41d5803226fa0e5c0271009066e013819a82ef009c3f7414f8032191a089c0270fbd042601387d88177006405d40bd803202f2071c01901c5041600c828c820700640f040f38032275a015c027005503c600c89cc81df00644e440e5804e174206bc01913a1035600c89c481a700644fc40d1803227aa065c01913b102c600c89f6815f00644de40ab8032281a053c0191395027600c8a04804f0cbc00cc09d003207bc4c180a701a6112c0724019814e034c22580e503de0064a47934b004e1bd409080d10505029e05580af01ae02ac05780d3089607bc0ee801905124d2c07988150516156c31f80d5004e14840538531057102ae065801902ee009c069844b03de1f3421b80ab016214c206bc0d30896006401387cd014e14c405540d3813a035c00c802701a61bd407785e9082d034e0f782850032009c73180d3260a029c086870681df006401381ef1cc60354982828902422af206bc1ef00320a2406b80ef004e09fc09086f50de6034441440ef81ae07bc0ee924701cb006401387cd0dea02aa06bc28501ae07bc0ee8019248e009c3e680d9a8d610da06bc0190512515c5328c250ab608ec6168027014f006405386b081a317a405540b3849a07fc29f40af875a0062055c417013902a650f8d4d0b22256204ec289182a027445c86e70b9a162c70f409d813a2fe498285cc803300643b8409d8c6e2c1a00cc0ab0896006421b809d050a02a41f98531186e29ec01240a98156112c0548289102a03640898b7e81530064055844b086e077413f8019015202bc660822101de180c02f88f51229027600c80ab089610dc04e81dd015e02a413f822101de4fe42be9362813b02ac2258019013a010c0308ba4813b0064055844b086e09fc11093f90d92180ca1e8cc1082e101404e80b307862972059c0ab08960a140728597071a233c1ba8ecf000e02341259016813b0884055844b050a0a242dd85c90666196490a84690c62165c21c86f1071a233c46e82cb10d1006604e8019050a034466080150042) (ReplayFast.packedGroup 6 0x18b214cc51b05860a62148c4d71d423d043b880551b16190c7d48281050e1a3422d81d10ea213a4586851109c20cd42058fbd1f42146c14887e089c306b4750821f1eaa01343b880551b16190c7d483bf1e8213846c64511a6f2150412044e9a76615046ce44e18066079423044d788b606b46c5821f0ee2015432181d102e609641e390351fa601dc02680e9013f00bc04f4461828a1e5a22dc77100aa11346c58643034111362c4877083a31134140877100aa19940e880a708aa03a475d84b90166186c78986431da111563328ea11e8235d430d861913523d920e8c287156207445ef81ad05021dc402a83031b161a2c11183a31062200460f444d8e4a305a223c1cd06e90f1e75d82591d4106b60d68770873f127429341ad873e0f1c0d6839f078e1a940d0439f878e305c223822100aa0f1c20b839f20b20a0496285cf14a616bc4e08560888f0f1c05e8c168803442480587671f050f1e1e3877100aa08840ec841708220a1c1a1863f053a49021e3c77100aa08840ec814d082e0a1c21b931b06860a740df439f886e1dc21bdc24501190dde75d8f410cca119c074806706a71ebc43184ae85db102c230902483fb19940fe82ed0a8e40bc75888a51e6d0bb683a8fc90b3a3d320fed42d115222cc42487eb277221540fe8ea485ab19943bd8d8b12b621542ea91ca828f3f8c0a38dd6849f001c04690fb2292144489d41f981161b820bdc553049d02ce2f083528123116c595403786ee3b8c22680b31dde19b47558037002a010c90b8e911b2605ec3048b230dae39c43584037812202cc75583771dc63bbc3368037089a00f40fc8723241e3bc417684b91d220d1c16a921b1dce0c341bd87c50d610c362ea899b03f50bb60598619073e3b9a0fcc09101663aac1bb8ee31dde19b422681f90c323b9c40686a51daa364c3a341f99d560ddc7718eef0cda1754226863d117a1fac25c8bfd02823014748837b1de232d4772417b806e3bc49078eed089a1eb4277840081670ddc77194ab1d563b1c30d844d007a02cc2f48eef0cda22741608b231daa22ac645935681673aac01e85e11d8e00dc2268ef10f5a483c0594091889a00dc048817b1dde19b477680070e5e3aac12b8b23029a2c9a0bdc47d0a490246003803706ee3b8c226809108e60c3474840918d4a149201bc44d06ee3b8c0fc93db1d223bbc2ea866d006e1154003825b02f60f1c5358ec71dce02443138471088e0bb455890a10d6111561bb8ee303f2113439f84551dce11c40dc8335184a3ba426b802488ab0ddc77181f90bd2174c76a93db1d223aac160859c83f33bc422a844d06ee3b8c23b806103fe00940038eab09d207e222ace911de211341bb8ee31d561eb42ce8ee708e206e477484e1184911361bb8ee308a2326c3528ee686ef0f2c7718eab06ee364c42982572956001c1108269277e0cdc76a82c1089a154477884551dd90dde3698eab1dc6178c1bb8eec8bc73aac77185e30dde3bc22f1cee308be115677187491dc6177c5e388470fd63aac2f180070e7e1d1422a47499dde19b4626814d1d562d4c3a2c93329551156771874509da3bb43a4844b08aa137c1448ee713123ba23a4cee329960b4c08c8007031e2a3a3a2cee309e23bc2377c45f14b11b4e7718e910ece3aaa186c1990619162602a863e85cf3d047a18e8905ce3caa2bbc1210df9110e0d78b7484ff110c7ae41af839a06bc1c181ee835f07bc295851902421e1466686cb035e27fc3a0821f191609fc210428597162d5c5c9812f172106be2b38589035d073609087850aee0c8448289db0e92257438a856713ea14643698285035e15dc0908321039a1aba0d7c1af17151b4e2bb81210642073432ac6af16e915de09085768c571864228862a824304840f74633850e28f223fca8d15f211fa306ca03145d177606090d2838f071c49f42e985d22332218c5bb086114a61c187892449132e37e86ee896f00d4428406d8bba01b2258c4b700e90f1e12983c687db0fb42434435851a10d2255c4cb017908ae369822a8863172421844018bc2484c20092e089372be423e444389e2289a1edcf9b0c1a1d2204ec0f306d202721e6c75b2445080e0ef8d3704050f268018a611fb10d06635863518cd0cce266901e86130eb400343018302403a0c5c9ed03150bfe07980b1022e02ba15cc27b26f107b63408b00837f10440df8add027247fc1438055020607b450f813905022f8c32b83da83db0a1c081805f05020b841a08dc71bae287a0dfc0550442105c2088a5320b208841438425050207b40df86e10b9e022c2b282b883db32841408221084a07b44988c93057215bc7ad83f70c1d0ae6929847b127e163406882ff1dd907b60b981ed29da2f8c5df8b17192a03a48fb898083db15bc5468ecf227a375c172924e82d719947468d8b03da1dea02ac309082e0154184849b0f0232b461b80251522195400f8cad0612126c20a83f500aa0a041108c37079a10943a8816b057207641ea84b10042226c10288d10a52358a15cc44b057254e4372416b87ae010c15c81d880ab0c2424d8cad186e087c1848781082e32b43a886551ce2007c19283c900aa366c56d8ca90886259a02ac655003e39c43a883090f02105c10f8cad064a0f24140841507ea126c3388387064e0c0415082eb1b3a0a8c7b0816b0d62))))) (q (q (q (ReplayFast.packedGroup 6 0x28ac10c8065082e410c39383d707aa129ca04822b087e0f0a032c03d0ee2411c008900b050e0154110840b20b2409481e84d9134500f6032801100ee112c33285e10c3201c404680731bfa093401e807b02e602b405a818303120884140805b005603d405180a1212d028e02d80b5015a10b49df85c3043a24542d283cd0b9d0286768814317b501ee03b844b002219940328071011a01ec01ec077089619940328619002201c4046896f0bc23e0c14384230fca482c31e8723071a17843328077089601944b780111f06108c3f487c7007a18640398dfd1b1601c404682811a2e10640b993c11d42050c6c1811b1f5e51f47b840738cca01dc225801100ca0b34039407b829a249a039c071011a25bc7c18073049a425c0988ff280e718646ba803680e3186412b8d751bfa0b1c01b406580e2023412b85e1002201dc225866500e644541638611007a37f43f487e507ba184c3de920b216e043c046807708963ea403284c480e301c4039d25f0bc2004403b844b0cca01cc23884731b1601ec30d84b91bfa0b347c1407b9b1601dc22590c31eca05f48fb80e91da101ce92f85e100ee112c332807308ea362c01d81fb0fca482c9988873215901ce008807708961994039824d2476425c85682cd0aa101ce2f0807301fa11b2039d097218632c485640718bc2004488a807104b209347d490b7050e0a040a693bf192e39bc19383370b8636bc87084230fc2202414d82dd05be41e448f81890cf501c600891150bc201dc2258665059a00f42118dfd07ba1f842da8613216e202414093b304821d84870406580de3492008c0770896199403d80a300ca11cc0218281084a1c5c1438011206a45f47898073011a01c45f890b680e7095c39782d303ed004603d807700ca0a1c10f80a3050201cc75d9047084a11cc0218717029a00c4008808d0e5e028405b816325de0fa459340a1a08e02340bf872f0062109423980430e2e053459383e91cde507452285bb19162fcc2a583652682412ca3e883b207900467e9804d03ce0efc021814d089608c40388fe7071a01fc056818915a6014401580f50022217499d842b090614ec1708101207901ce03b8065050e10943a88281029a028c22586650c3201cc7928d7504ae48ec0468e6f277e50742748327066a43ac8c880f7053101ce039871b011901ce30c807b00ee0194143842508e6028c021871705020534225866500e21ae42868327014201cc2f48aee814309343fb846c80e712d48634071884a1d440a68e6f283a13a419a8c6f0ad1019605980c904b2028c03b847d019202cc05180770896199414089ed043e055c07480d50bc2323c25c879d014247dc3f085ad0c2a01cc03890c320a605e48d885c100ca049c9b740c980ee112c0648fa9050211544f68d8a8193028c97b80768147028c03d807708ee02ce7a08ebb043e3f4c026802f06ed028e03d807708e211dc0518ea1078e02cc78940a38146178403d8077050e087c3a8828108e211dc01980c91b1609642748fa91eaa2c341df861901de04947de941104121f82092c07b00ee11dc14080a30192362c12c821f1eaa1d4414384e9161a03bc02684711f520efc01981e51ab211847da40ef801e01bca22823f19160c9c14c926b1f7903262f0807b00ee0a042388477089619941488d75016603a405086130f3a032485b40a38bc201ec03b828708e211dc2258665011a1a341488c7f01661fa43f28f130f7a482c07480a30b520dbc077410f80ee112c3329331242219044b08613021e11d45e690b6821f2f34861407b821e068403b844b10e6049408781a100ee199425f807b208e11d481a86190b8e3aea03dc07708961994276807b24c2184c5e68fe6821f06840928ca1029a01dc2258665021e087c14382811d7600d40d686b917ea0e3482381731372410c0e88e6f057e186c2758d152095074633286130ca21c7419a84eb209506b60d08125021e3aec01a8281029a199404683e91cde184c4ab872d0632412a087c12504ae023412681a119420534140810f050e315c5fa838d247605cc2a889b905b242fc68a90c6821f04941a380850342053403b844b1cde511411f8337066a31bc0878ff1050e2fd20d0c125029a40940d08257049a0234856828124360d1c9df8f071cde0c9c19b90db01ee0a6419a91628343409465080fd194201dc225866526624844856925f229d049603b812508f5055e03b844b0cca48bc768412580ee112c10f8281194227b46c58291024a1dc4439841708223aec1768fd2824b01dc2258665215a48bc81240a78c5a39ba03bc44d035a01dc07080a700860d5c1f440a7835a01dc070808d014e095c81240a780ee32840d680e1075e1dc4140828700aa023433283e90c8639bc0d0861317be0f3c1b68f1080ef1dc402a80a71b16190c0e8845b0cca0a1c650803b0d1a37141e78841241601dc7a08fa927fe186431e87231b3a02461608b0c80ef1dc41e78841241620f48e783bb050e2f7c0d6821f00aa362c32186650ece3aec7e9903503ce494402680770c32024446c8d5f0f2618f40ab81250b3d029e0e8845b014e0a441c09025123a3c1a1c0c87301d23aea0e8c77103a21622148c28108a907460d681d11b161a341408d1709ae3d047508291001e01bc90b8d25047e0c9c1c08337161a0a647de8335935e) (ReplayFast.packedGroup 6 0x1dc402a8281128a1d3411040598ee20154307863f007a10943a88281007e005401091cd236616f43f888931c0a4a4c205832105f20ab42c68cd706620e1c3d4403f99160154307863f084a485ca288f2d1aee22ac44984cd19ae0be201dc77100aa105c208803b263614c459b82211916006c37a8651242e00fc31f827f0c1d00fe2aa815102061dca01dc771082e10446508003007a0a0400884ff0a5600fc10f803b08f627b433286b1064a0b7401887ed20de2c5a01dc03f043e0c0c3b884170a5600ec6508617122e000c02a82810022199431f8489048e32044188801064a0b7401887ed0446031a01fc771082e14ac01e8221000b29ec0df400380b200f400180070a722c9c57d836915b5000e02c877100aa00f41a8800307c6015431f8e8d04460a040028c3501a21aa460f400585fe2d0c24f809b16f21df46234003807a0e1c1938059007e05cc0018771084a112c1ea80051d1a35dc5938b171a5e2b6c8cb869d00e64bf2002c003007a0e1c02c803f02e60a0400889ed066e02840f5800517160a5416082b70d62267c75980370dae19cc2ea83bf0c32087c64c85f51d49001601f817300b20a044f6803d070e0cdc05080110ee211f40c68567084a4f0400183d508960c9c1a88665000a1a4c35888cd133e224436b8d250ce6169c03788a91012473c03b811700f629f2050cea91db61ddc747407b8582045c15b8eb31d6a293c45f8543085501de71c8a5e800b015421282810022175414a8b9914be001475e93d519160c5c449866f0d21016601f8003007a0a040218059283a39bc9df8357191619c42dd85c917a211dc28a8077066e0a545cc8b8b172e15a434b8f2680ef0d5c7378bd1000e08bca3e926715aa2f9a02cc03f007a109402c80071b9244f4172405980061a9401f8425031e00f41a88043012a1dc402a82811aee0e1c02c83d51a5e36e49338b8b17ce1eb41818077151a030c30b83a3106e1f0407680b080ef02b4091810905d603fc5e184150a32172c5364059895603845dc8220807f00f401f40058022199436c8ea30cee001445985a71b861b74745821f006d001640787eb000a0a7a01fc38d06ea001a001c0030ee210446508055007a109400886650dae322c67085a70036017402c88b11166485c1d788450fd600fc3678e8d079e0fac757403f88d22a3403b400381421dc420884171942015401e82810022199422f807b000627b47598619007e2f5c272859b1d4a087c4a280a7006e4ecc059893b0539029e003872d0a72029c75e400388be32843b88055007a0a0400886651d4e186c06480b3000e37245938afb0c82273c1ac88b5000608ca064c03b1d1a1392059c45f071a10440c18189075e014417089a514a638fa03dc45f0a3200443328873008201ec6e693ff1b0e1d9c12b8bd7000e20fc1c3838d237a100c34c80b30d623b4a059c28113da0cdc26489450442038474540a18ee2105c28c84111942015401e82810022199475786d91d2a01ec7658e6f0b86028428b863f0812294452984ab000d028614089ed1e063abc008803d075e0c34528800709920e3203dc24d0c362c9c31f8b2515f6112c0ed8dfd08da23e445b86bb197501de122800680e71fec769403d8ee21e1c911803d0c7e00f473886530f0e488c3a88541029a1094039812111261b2c1f892630c8e07340d783c1043e465c307870d022e05aa039ce71029a004403986c704ee086c5f1821f064a175416e803080e700f43c392230ea21504738814d084a0a040398351153e462c7968deb1c1622ac524881d06d62f7a039c03d0f0e488c3a885411ce20534212828100e6462c796852f0c8650e47c988ab1c1501ce039803d1ce219243c3922305020884100838f14f6122464883e280e700442ea8e71029a087c19282dd0062360409a40318cca00c2032c5d517c6289c746895b0dba4a4201ec7511ce2112c2a08787029a1c8c0088665007a1b5c09088930d960fc493181cd0b4e1754a1781af043e16c445888ad232e1c34422920b079e01cc7ae80650ce61812039c6650b51019633280110b4e22bc46285d5029a1c8c513816b022e1a7a01ec7511ce210943c392230a820534140803d08fa12043d38e771156270c0328d0f1552006c3e1822105fa4322032c7d5070a05bc677403d8b1607ba018c77b0fda3a32008c011044201dc3b8828100aa01cc329865100622514962803d09fe50241ea8416807b00c43b8801100aa0884962870b00ca01dc14093f9128a0bcc0398651007a3aec14386650e4e102c812807b1fce497c216847a80f700d430d8aa712ae3d04391807a806301cc03b8771007a3aec008900b050e1094208902d07aa2614050926d02421a0c342903d1ff200c490b8d7706f500c6027806f11da00c454e87aa814328ac381889f09861cc2039c011044200f403b877120160a1c6458a2b0432085c03984110e060f5c1ea889f23fe1cc409c81070d1e14d40158435020622ea039c03d002201dc3b8900b050e01546458a2b1ce23aec1108281128a0bcc0328073081601ec7a0847b01d20e7a03dc5cf0ade040c1ba873d011901ce03b87711916019401e801120160a1c02a8a2b1ce23aec11084250502105c821872708ee06e40a484a724663d049e086df03a901963b880550022088496280770502251401e900b050e)) (q (ReplayFast.packedGroup 6 0x142c01483d50a6a0fec1eb828b005a012c01f804680970f5c1ea86a5015a131c6b14047833200ea01fc031007a1094286402d93da195c0168a8d093500b6639834b0042221c120401780761dc400284150a160fec20b8055007a18fc00b85c90b7a130c9e891cd0b1a071c00a8d2512b1005e3b880550502122431f80310606185c48b8005082a105c001803d002219940258015002e00b402183d904ea00fc26786ad130a091c2ea86711902011c41a8831044608fc0c588191002031c3e787ed266a31d2025c63f084a0a0400891cd236616ec3f882470096011c4f686571a4a008426785d115d21a9c36d839c809746cc352852307c1011e51386db1ec100ee3b88005082a142c02a803d0502040c01d80bd0c7e165c46789590cae0e6c3a781cf0b924b5201dc1030ee2001420a850b07f600c410f8389082e015401e828107aa0f5c01d86e1098e052a01dc1030042098c45d803b098602a201dc435099d00c63b88005082a105c02a803d0ea20a0445182210e4e2514962850b246600c401d8029071a132a01dc0250ea2228c008863f03b2091c36d859909aa00e604286e480531a3c01440318ea200144518a7a805351f45e882ca800b00a43b88055007a0884018841126360d0c002403180620a043b88055005208842e78003007200f4212875108161a94021815500c21c5c2258047015a012c01d902b1fbe2304128818104622a340c4810902261c0c0d48c8a8097088449993bf1cde38140b185c30b9214c405187310312328c522403b8022199401d88c1125a0934857861d00e242741188189122a17b42ae4047884a00c4352804302aa1c5c3b8840b000600e401e80110ae23534815803ba2ce18748594039806200a43b880110cca0f9c2f9800308221a9401c85db006650b445488b1116621243d987eb05264edc5cd94f309ea1dc42088751122e1c0c1888c8b0f161bec455896880731a9400885f3007622a44248293007100ee00886650baa182a01cc0110cca400c2ea89de8063000c0148771007a0a0400886650062104401d85db0066011c01c85f3009e207ca168995115222c445981d910921ecc3f583d505260fbc5cd94f3009627b4279404b80663dec16782b5251634bc7b54039808e004401d85db0ee200c42088029007a0a043328f7919ca014c4f68f9d08a201c40ec847d0ace0b34a9d946104961f8402580eb00c6473c01c4053802219947af895b0fb6186c3f18d75237a112c2d380fb0dd1011e48e803b806200a4332803b01d2011c800846702860d4c0354047805200c401d80e9005e004433285d525fd00ee008866512fa3cc44ef8f3680631dc4205803a8053011c018802900f62ada023c03100520274001821f002219942ea832505ba1fb47e286d91e9100c6014809d0006087c3b8803d05020c9416e803100ee2ada018c0110cca17543f680310d6241b2018cfc5028206ec04d4029813a000c10f87710ea2004433286d719161bd42d38651115222c445988450fd600a490d8031008e014c80d84f10601014e6e08de12151011e00885d500aa2c5c30785af054a36c42ca830108161a94302909f049a378433981c3216900c6645802924361dc404a89170606027430b83a310661ffc4188801106a204c41b866500221b5c2d388af118a22cc3f588b10f6622a437a85d50ca21924190852b0f16000c10f803d084a1d441408387071a03645fa8d77064e05cc05680b51cae0a3c4c68e410992239c3028673054e00ac023803101422e2c5a2805305b6471c12e8de703d2285c4cc87dc80a70e44019806900ce04a407388df036209940858de100fa0574114805322e214f48b740a196ee00cca79811700d100c658b8dc116ed00a601e80a1071a199400886d70b4e22c43d98c8b0006465c0148047003601a490b803100b32c5c08b8ada80530a043b8803b00b20f5c050919702e600f41c383d50896102c48b8303013a185c1d1883510f620dc33280110dae169c45987eb1162219c3de87b3115e0c8437a852b0f16322c28c80a7031a11f44f680291cae00ac0378031118202940d24031807a02843b884251aee0a3c01d840b122e0c0c04e8617074620d440c80110baa087c018936105a9029e01d877107ae0a2c8cb8173007a0e1c19383d50896245c1c886170006087c21287510022199438681931aee00a44f483e50b0e25d401582850b4201bc25784a5018603a494594b300d22ecc0d8810b1bc2057494e85451e75028601d866500221b5c2d388b30fd61bd404e821f11ca05040c0409d80061dc402a803d084a1d4414080110cca0d4405086d719161e2c37a83210b4e194c48b8625048a22c445982ef13da507443387eb003600ec202919700b2112c04e84a501d24a2c39687950c564a72050c771014e14c427a803d00aa245c5e980a106a2000c10f842505020044332832506ea189412282dd069627b43f68ad50162102c8a9818b27820554123863f073a465c34d81fc8163087c9c1906e814f00f435840a18baa004204dcfc520ca26cc205906280ef109402a838706722fd406c838d016a02b40c4809b064a01dc38181f91761026e084832505c20fec20891530d4a1c5a03dc03d1b3a0e341c3821f0ee201543a88011064a0b74151803b0baa102c01891530c7e2f44302407781b22fd4473870280e7) (q (ReplayFast.packedGroup 6 0x102c00c80c901b311cc23b8d61092a275431c4019881601841ea8473008600641d38d61271612f406f8123018a0814a204019812a0064205810d013a0e0c0a84019881600641d6810c813f027c04e401980c20f543528043026600fc030809d003202b40a84019844209f431c81df00c211dc09b805b0306059400c80d90e9504de2e7863903be018423b80430516072c10189150a620ecc300413382c235849c584bd01be08147cf410d80e24e2c064c0a7013a045c050406b82262a3201fc071271600fc1108411086e290c07680430bd2032405b806b0197174c72c40c9844201c40768a4301920624035c06b1bad032611080d5008602b4015828b01ae17a4038821514861da458581cb0a420ba41c386590a6100fe208803f00e24e2c0aa8221148603b4086806b8192029c18580cb0aea01aa086c4d5212a13bc023403f80e24e2c20880430d4a01840aa874101ae0884521870307aa27fc4d6821501aa00fc6de802b04c6140c51584d518b60272082c1051871011e09a8635008d04269658ce681570aec09a40a584be01c2023c0470269027e04f85790149011622f80350fe6171a00dc04502424cfc08684750b0a1cfc099810902ae1acc00d84070a0a51e4055401b8e721ccc022858502424cfc0998109003611d439f805f026e14b48a680aa8037112400d8a0a82af122c6c48cdc829b19b475d4109808a11c420b8133024204240598d090d65042639f8739008a1614099847108ea1ccc20b812102124cac6d2410982420424330848d0e0226b41f64133808a11c423a873f0242104429b841101562c148a68133105902ae6cd8b06808b1ce439f8157244a02f40ab8121267e1ce439f873302b611140a686b30e02066c2f4815d0156030c00f83f31e5a1b5494183bd05420114015414d829a05763d480c282b710ec051415782424cfc196873f243e3cb4061400380060d020a9c0030a010066001801882a3000c383414d800629ca0a5c0030e31052600186e68283000c37b413580063132095c00302b504a60018d06824f000c411412580061b42091c0030751046e00188a0821f000c591410980061aaa082c00305510406001869481fb000c20d40f7800624d207ac0030cb503c60018c3281df000c32740ed80061912071c00329ed0366001856a818b000c06240d7800618da06ac0030c61034e001858081a3000c31040cf80062eb2064c0030c05031e00185d68187000c2e240b380062672058c0030a1d02ae001857c8153000c2b140a78006156a052c0030871028e001833a8143000c210409f8006103a04ec0030255026e0018ce8812b000c12a409380062bca045c00318b1021600181e080f7000c924407780060772039c0030cc501c6001810480df000c55f406b80062eda034c00314f1019e0018b9480bb000c5a74055800602aa029c0031691013e0018c648097000c5614049800631b2023c8c301a500fe0bb862901c900f61a88446807728248f440398116038a018c6db14e100b609083488047095c79a4017817a038454685072689000e1438002802316ac02d81f12191001623b80bc80071dc40028415000600f400886650062087c00b8023005a00e461b83250baa0b743f68f53123a3f3a01ccc8b166e006c90b402d80aa0a0420a865713da105c21285711cde507401c85c30b92322c18c8477186e1024679805d03c62a344b38b8a80471dc40028417000600f42128281005a010c01180bd016e11dc1c6803b143d00b600b80310606185c48b8771000a10541f38417000600f4140802d1ec23cb461b8425155e35da016c05500221994593877d0756248c41a883110f6200458f8ac9162603c497c80cf01d225f43f64023802e00c448b8771000a105420b800300aa00f421282810d4a010c0118477278200fc89e802d1182248c1aa9140807f0a043b88005082a01540188017082e010c01180ad0dc22a3402e8113166e0c9201dc34d005b295c242874a8047109428b863f01b22cdc145834d0a3e295a00bc031043e1dc400284170006015401e87510022199400b8513037a06d4011863f005a00ec01f80d9008606543538db10baa17ba01fc21f000a000c7b09197028a05aa01dc38d017a3cb2016c77100aa008c31f80050ea2005c28981bd082e000c01e8425050227b42b28039005a229c2c98fb3028a1e94532402d850227b401180050ea2005c28981b5037a00f42128cd70325008e0028751002e144c0da81230ee210541fd8031043e0c0c30b89170722105c001803d084a0a04008844b07ae0fe40378023044627b4042847d0b6616440b984f706a213a41d18837106220cc40087ff005a00ec12e8f3909323caa01dc0e9013e012402681b104c23f2c7e6854501ad00b6001891d0022176c8cb821f0ee2001420a80030cca01cc36b8c8b0b4e192445987eb29e600a4926899701ce0992014c2c11e8d008e00280170ea21dc420b83d707f20f542898031043e0e24001803d002200a41ba838d030200cc36c802d0d4a11dc0118d4d0e960c3489a402d8066199411281531e9100a60e281b5015a024c1f29350802f1dc4002841507f600c410f8389082e015421287510502142c01d801707aa0f5c0148535051600b401f84711ac61a0c3f887c2807f10943b88005082e00c410f83890076005c1408055082a) (ReplayFast.packedGroup 6 0xdf4311826f00ae34f40e282fd0eaa0872043c0a901b22a3404380ed0a2e0a240a9813a810f02a406c8a8d0a2e09f41d980870ec60bdc864408781520ecc10f8d3d010e034c0328b11090e155c04b927b0d61025e032821f1a7a025c35840d9843e24c406740d38152087c498818f019f13cc03f40a9843e24c46e48dd7028601fa04bc6f5024202f4352805507ee034a032c21f00ca055405480ed012e019a054c0650d4a02f4498805d082e057a04bc08705120cbc07080ce80cb24c46c58a2701c60b441818e8d232e13cc06c8065012e3d8437e80a92345038e10f8be281b3465c498849d144e3d7413f83d0819f01d41568689045903361d980bf80ce02fc03a407f8152299202ac05d00aa34f400186b10c66063c033801900fe47ac06682b7059a13b47f740cd856e0b347fb407f831e019c00c82cd252d01be336810e80bb01540c781831a7a019c00c800300ea47ac73c812700ba4bb404e405d80ce01540c78019000601d48f58e7900ba197409a8d3d2146230202ec01900aa063c001806700ea47ac73c818303be01741448623184a4dac2e4845880bb015405680b50006077c69e806700ea063c00c91eb1cf201740898a8d0c6601bc13782f50b9e14dca4486b680df019c03a800303be34f402a818f003247ac73c805d0c664b1c35b405d826a18cc03382ab040e2e9c0cf84d507660b642d18fd904e618d446b40559a7a48040ae404fa03e0b4c436404b9b9201260a280a6800701bc1be800314ce18ca001c15700de019c1bf837d017a058402581370f5a033413e8149009e0124590800301c50126033837f06fa01240b1404f81b214c2024c00300d204fc024404b826e055c0378067019a00641fe83af00ea0df41bf84b1017a112c234843d079e20f44238843238a473c3f58897009640347ec92d3009e186c23a90090e56337c55685830222052a027cfd906720c9c80183c9238e01fc241823504be0ec41d9867505c2033c5dc92c7264210247e1404b83f626cc26a404980d20c54024804b00aa01740e9804e82c7019c1be8166819b055c09b806f06fa0dfc03387ad0962287c08d802509aa03340a28a368237019c166880b06c6046a0b0c157026e019c29b947912ee0ffa0afcb0714b6056e405824d0c19012603483150091000e0a58315000504de1d6806f80de058c62f813702b60c7413e821f076e39244c686b102be0a2443b941d187d057e03382af08ee2a64603948d0139056e037827d02c637fc3ac834d1cde317c09b862d02a901be13e806f0a7e05540ad878d077206cc0da8e4900ce51a418f8e010432057ca0e8e470f89057e0e68155118e4c542148d4d05910576358815482b701bc0aa8157826e1ac20aac99300cd01be0338323026e059c037815180d2052e31a8a7c80df0444560863500dd04de3c4837f0e2a49943a182b906fe2cbc234827d026e4a540d98e49250a507473786b30442170c384413786fe29fc18e88e1267e39ba08ac3ad1b91036621783f31096124c2618e5b047502a603484a3015d02862c280a726ba10bc6cf87130b0a15340b48a35280d019e03380a9172e02842218150814302a45cb80a116ea0c8c3c686ff0aee1bf4361921c814302a45cb812b14ce028406c8b7515b6005431a8b9881e712ec0e292d8815303cc0548b750142045409b83d5098207ba09bc0a9014210bc23c858703dd04560508b75022a540c599864d072e2e4c054877f0dae2e2c09b8b69147644140f7814b17321c140aa830f16ae1afc17d941682ab2dd409b8b69022a02841f9831d0e6104de0508b75022a540c097c3a100e104565c980a116ea128436b8b91026e0e843e98b8b0966045456d80712716125c1f3841909f2152443f8a9b107200545c28b98822b12cc35e8889111621ec40384fb025e13e40d583e7271604541338b32826f2da45c88b9316ea02a43bf86d7171604dc34993d51732052c5978a9b16be15b4334839282a32e6431a8ada82970e0c46a858b06561c3c00a932508f104de5c98b910dae1f4c5c584b30d7a1dfc33686e311a621f49cc8a3a80e709c403941339506013466740f78ed609b4a1440cd94222e5a064c2d12095030e3368134816f0b345f14095a7160252047cadb15c60c1c510401f8d62005605b83830f1214a4047832b12ba50dc2208b11003e00540439116811f02dc294838303be006c72685bf0e1e023c06186a5016a03340af85cc818707349928aea811f0e0c99185bf0a521e240ef8329011e065a05bc0c3016e032206dc117014d030e5d486c1250502de06d80b700e2198407b950301a204cc20580c282671bf43638b0e8187034405b8aeb0d8e2f8c06140db80e2540c090827b26f24a0c0688132816f02dc06d86a50bd502de06d80b682671b1c35b40db8d4a01c4a818417024214c205bc0710cc203dc1fa820f0f0a1a949964061a71601c200cc0b700320184239808501b3125c03840b78032010c98680b7075a181a05bc0b700c211cc00c8477010a010c98680d901b627548e840db83be02143ae85fb092227c4918831d13ce195205bc06108e6006423b8085092e04cc021930d0a7e11a431c8571016e153c06d857b260e1dac3ae876509fe141c0a5875f18220ed41d8834d06c2093a099c043261a018423b83db13fe0e0ca9c863881bf102c086401980c2)))) (q (q (ReplayFast.packedGroup 6 0xe340428001044201c4070844b27fe01ac06881830312177c465883f237a20f48d8824d0796097c08684c900a2118c063800920a6100c4d986d7003e4152004c04d0bb2082c7d182dd00120c92020c001010a088402b8071000e02cc020824d016e0e340358c570b363afa035c0e1016a02b490d834704d601ac51640b7808209640008ea10b363a2a059cebb00023a941e583af0b35015e04280568143328481291992499025e1bf81cc812729f41af80af00d201fc14b80a114ed021604281ee810f0c2401b408584fa021402d8092810b09f4042844b00064efc00c80150002005c1d68323063a04541d785951b62019c650804d178e0eec92881e71abe20f407580e7022e042c09e8793010e2cd432682270b8205645e54087800236c441783e8810b250c1448003277e006400a8017075a0c8c18e8067030a1ac49b2401584260054043808500e20e0c4a18067012e006489382d31995025e04380710706024e0ef8030810f1dc400a84970146021600a858b08f2006423e4083802a0672040c11100cd01ee336924c80ef04cc836405d80ba3fd203ac90d209501ce0008539232e04cc50986a280cb00045098fc480c708dc11c828280bf3e54810405d84b23db202dc3ad002d015e033836506e62fca011c25b0045012e18082591f0d00c633c8f2c805700046c580110ef5005e0008220802301c412f85f50419000601880110056005c000806700ae01c407a821f01da09bc10a80e3056e0b440258a270d0a030473a8e83071a18a423f85e901c9015e01883ad00ce004401580170002038c15b82d10096289c34280c1133e11ea025c0b70cfd00c600880308047008c7c34011809609a410f801100ae0554342802b002e4c945b7404b84d2087c008805702aa1a1400b802b039a267c5b7401184d201c42dc8067066e0dfc1be81250766345c27e81c10cf6087c0158017000211ec23e8011058a0f542058591063e26ac258402b8056012c13480710b720dfc03d404b843e005c067402b802e3cb400b80a3005609a4038821f00be00044688067009606dc0ef934723a201fc010823d0eca04444c98e0b136a17a440e404b84d201c400b80a30d1a087c3508001252a0ee43ae878d23a201dc96486dd0c5a0e72015c02b04f2028a015c02b0063005c796402b802e01cc008c26904f2345c0e08071024a024c1d9801111ed005e018804b00b6005c00183ad0b7200ac05e81ff1a7a0154846909509da049a015c04b0056005c00180310002132423c873f0715005e038826f0096016c018800100ba02f4546801714a6349a00bc0171a5622e202ec0310096000402e84c9070901760258031000213240388269009600ac13780b30e3e00c40008a6308f1016e3b88031082d012e10f802b0096015c0018d91278e14fc3a9922c80af0af4033404b80e209a40008dd71b92125c0a180a68063000400c803100ae01c41348fe3092e012a02bc21f0062006401593db000609f49df8a57028e00fe3fa874a8063087c01587cd008608c401585e900324f6c000803100060ec42dc805b007e015c10c831f07be0e949ba91ff0d9a30dc0568025078a019c873866d00d20c5407840578bd200649fc892a807f09f4018c0430056000403880d501da206c134930d008608c42f480190bf2032c55c8189015a072a015c21f02aa087c000805700e203d406a80ed01ae0854134803f031e2a3401c80ff017e1d640188019005600e431485eb281239e4055402b816a02b4015403180ba2184018405d808600ac056815b00fd00fe02e8019043e015c07680710002125c0318a2b068600fc04240638002125c13484d5211a13c404e405d80ae087c02e40318dfa0924a5584d529be00940a2803080bb1bf4038826901da28aca6f866d0251015e10f800104fa000c1d9803900c6015c2e780811a8a019403a849100ba18e420888db0a663524603405d8072063c02e837903c610546034075843e00e413e83b300c6019417a80571a8a000c2d18075019a34f4083805d0562046c35b4075843e00e413e83b30762018c03282f5090e168c10c8081000202f429f86391b7617ac146859108f10196001942480c7087c01c83b10766000c13e8063039e0bcc0d4877480c7087c01c83b11616000c041818302e202f403185850715018e0c180bd010618e40008478807301d4033400d82aa0edc1da80968003019404384730002034c650806508e624c4a6e893100ca11cc23a90ab089619b40068423059a0934765866b0c96092c189857900c50036239800d1d5d00060698065010e11cc6508475089624c400084ed24762f1c42387eb08463ae4336800d828601a2000c065010e11cc65080d301860194239844b083e0ebc1e988470f6a1f244988ebb07d2050c476811f1abe40b47fc800d000200e408e80c902e602cc06080030715034e498821f00ca021c2398475212a423427680c329bd02ce06080ed071a02a60c491508073017c137848d0071025e1a2806680ab0c0c02a40879262038c18184f300d219b46c540659262019405e8073843e033a032c21f00ca021c3b580f50c3e17f413880730166077c69e91ab0cf6123c0e781390d62068c07d8394810f02a410f8065010e035c13780571a7a0ecc04b876321921b24358409781a6021c0db80650152087c06b83b30e02) (q (ReplayFast.packedGroup 6 0x1ac41cd85dc80ab36a408c81172256356c89c404b85a631da011c02100d2087c033808100e20ed4169898d00ce007c003804b17ba4f1c0018191073201540a2802305c6284a025c967028a3542010c069003e012c37a8d15267e02a4a3485dd0042090a054c08100d1029e0338055013f002429b4055951e044402a4081863a01c2025c21f00ce0b4c19e808d1366176483640238046012a034c01f002e019c166803705a643c40469239249e25ac08b84df09da112c18d90f70592521c0ba90f280ab006c50d401f90d601540608d1500aa1a1491080c100d21dc404c83b10766000c13e8d91071647ac0778289031e4bb4264801f18d2020204cc22101820e3406b80ed015101a603380690ee200240374069859a100202ac05510d5017e0578a1d00d1015602f805501c2112c3b880b3001221ca02ac09900be08840008c8510e6112c0ff80bd0bca32340c181890d1e015406b87d08133027c033405f8ee2105c3b8809900be002410f8067015610f46428b6110e61fa442280a7015a045c4a740ad89da41bc55d82d9210102ae3b392fc80bf02641d687710166019c05583af13fa087c05689ef00be01c40a2825f026502ce1d680670156002410f80ad13de27f2056c2d920e502ae16c8f08814f12a46f7409f85b233ea04cc067059a0b641fe87671f09024e4e18121112102261668ff281031bac3e28a850e4101ee1698a88807f0b0482b400d800208840b984ad001a00fc04c8081071a25f4038825f000230ec29c807b0d1902060b984ad001a00fc00483ad1b36016e191807e807f002420b801700b60eb405e80090ae211dc042803f1fc5016e29f80bd001201c420b83d70ae211dc2bf838d013e1d2a006c05b001a02042568009013205cc0448093005a0004110897d012e019c6c09145014301c442f8c368127022402d800d00e202042568009013205cc4be8093082a025c135826d0e6e2d942688103039d025e7468a271ec2362c36d802a812701c403384970012105c23881190155022604084ad001205cc05e80890eba1d94a668416811312b40048173017a003403880010c5e19f202dc00d010212b4004809902e6016c05e845d082d016e000839d0a7230ec6cd897d0d1a1b6c008400d80b602045978789095a00240b9890512ba50dc0498089001a3cb405e853f08ba1ec46a8400da86e2cbc006408980121e243a18711165e0514518400d81120032049c53909c63722043c009082d020625681730102005c1d6838502461cd4060873b0242002400085b1064a217c0b680f719c61c041788087264a104a043c123075a331407e8b65039d020604084ac810b3f8c0a28dc881030484004808100d2019c1b891d300ff105461b83f30202029a03ec27d00a5006e03e872300a601fc0348a21010a283c049801b012e292a042c0af0a52162c03387cb09b9006e03f872300a6024c525837f00061f2c597801b14fe4c9423d407d82a22882029c12f167601f40298b4d165e28a415c8081152501f65148ac91672021400b8303075a019c52b835b028a021a029cac90c6a014a03cc52b01e610cc1f9840d0862244c1eb817a80db26c41698ad080d7019c357898d009d019606d809c80af25dc01240478bfe3032020c5e103f500d60768220805f0b4c559401581d20532007c2eb01c21ae41c68123054202d406e8a8c80172b7c50c4009801200540f7400980020214110807104be0024005802f001e006475780a11f8d00be68a9340801f0024005800f010a01c412f802f01423aba017c0090016003c042807104be102c0178ebb1e8240b40268e7d0b6d00be03d81091d61003e0008fc71d4a3f4c795840b0baa00bc7e480e91b65002e00580090002088412c85e1001e00d40208f4b1d163d542058d1500663d347ab8ce7115222cc42487eb052650447a7880d1e8d01060428071001209642f0800f04be010474a807b1b89010600785e104b2002c0008085044201c412f840b00820f1c0568fa100660aca020c66d249a370c9658e96806b0214038825f0002362c746807b0ef5003e12685e1001600240008085044201c412f8019001e01b4856807b1d95003e00c8071000221c41368347020a3c7c033400b8012015c000830104b2002c7a4801920c5002e02b8007011a1754042807104be01ea004c057010a01c412f800100820024005808d0fce3f12005c0090082177c0008085044201c412f800b009a1f9c007826d071a0cfc0358a2d1e820b7423284b6801f0214038825f00820004110800900161f9c02685df01a2362c070844b119620f48d8820b05ba4e7482584f1008d002e2ef830300e2097c00085191fa60194070844b119620f4423883f238a1f248de806d1f7e186c685803500ce0e341c38bf502e60c9c7e8823509da002c007807d00f21de408e81d7027a06c446984030cda377c5eb85f1243101b6038806b071901960008f2b0ef601c413682530002342c181833f1b3a26847e0806d0d623f52004c04100020214110805700e2097c12c824d0012019405987e71e8a09b405b833f1b3a26847a382c30d623d5a05bc08500e2097c3f383cb0002310c9ff40b380ce02b60388d8b04da0cfc6ce89a1161a0b0c358807480cb02343f380648013010400080850442015c038825f001202343f389b31a2a41b2004c041010a) (ReplayFast.packedGroup 6 0x24c2f48027002604842c68cd90eaa102424585088063465c014800f01160054095858f015d00b60018199005a00c48d98755119a17a437986ed0026102407281ed090e243c24581c7111a147482040318256000c408402b80fe259a002c0050012287a002c00504fa006c1d680670056105c001818100aa259c0a282d68057019c00283ad001b0c8c0194005882e00140068043029e00ac018806702424dd4019c07f195100c600181810bd251c493a86b480570e3439a80c1069e0e12006c003043e00340c0803d003d0036002821f00e20e341c281210e6a1cec060832501ee2ca2002c003043e019c002818112ce00bc16b807106ce0dd412f804b028a01cc50c4005843e01c41c6800d000a14fc2b8804315010036033838d0b620e14038821f232e105400f800f064238643c28c4513ea1b1491e80fd129a018c14a800d07aa0514532402980060b9c79e400f8006003c79e40258cda011200ac0030029007e001807f1f9e410c75b855f1e79004600181451f9e157c821400f80064dfc394400d800600342338e88801b119c0018f431e5e3d0451f8f3c800f290c029400380ce000c003800f0111001e0018221000201ba001c067043e004413e83ad076a001c0068ca100ce003c03d803f009a007c0148003277e0092014c067001e01ec19180311e5a27b416980a71a462b2c6af401f809a113c08b8c84801b019c0078fdb0646019c007803f001a006400193bf003e009616982c11221007e00793ef195100361918067003e00c404f800d1596006a006caab001a0444057401f809a176c033844f003b045c58b4011843e019c012801d000e019c0078beb194200cc033800f00f600fc4f7877100220024654401d804a087c033801d006e01042ec802a803b0074070844b004a087c033800f00524b444398d87108e1ed400f8067001e1dc4004812d21cd00a600e80e108960094014808710e500a6033821f004a003c78f808713dd007610f8067003a001c033800f1fb600fc027802113dd0076012801d043e00a2008c07104be23fc008863b026500a6033800f005200ac3b380568057003c213402980ce003c015803b009200a402d80908053003c12c802880b701c412f85f7028a04ca024c0670bee32840fd87e90f6604b42fb81fb0fd221140078d691e3d00ae2fb8ca100ce003c6ac802b001207ec3f48845009227bc78f802910e611ac32f4049801e4b44237887280571bd40078558804b007401293db0032024c033802b006e19b478c81348057007401293db01261a9403884970032087c033804900e2097c00790e721ca1784336924d026a136c83e4025843e0094015804f80ce003c7ed8007007e27bc038825f159601ca01fc2d3001e00fa015c21f00ce003c01580370082013c647805785823a3a027c5db017101060078ec08057009400e85e9043e019c007803b008201c40fa80a10dae0484379802b00c60e1a020c0670082003c160891d1ee10106033800f13de1b64014403b80ce003c01d82c100b900ee033800f21ce27bc82d4037801e2f52012c01d043e003c37a92ae804300243b8400785a6001a00fc2c120b900760338c13001f003c00e801f00ce09f400191eb277e00dc166802102aa375c9ed8024804300dc00f800f003a0064033805505a6259c010805b14b500de00f800f000647ac13e801d0032019c1d883ad076603145f48001063e47a4901937500ad009600c82cd006e0094019814505a617840fd808d21ee43ec3f480f909a61f1c08e81731ada0c3487a400f801e007402a803a801f007401d85e90d0a007c06093750132003c37986ed00e239d44478486807700ec0aa803b003a007c00c821f00ce0b4c4b38007011a008401982d920da0294099403b803a007c00c86a500e200ec11086fd0002084422b8037004a051424b805e8077007c038801d083a04c400c8043043e0344020800f13fe24e4083803a8083007400f841d0262034400c898d0077078c04e401f808200ec00f8067075a013a00fc01f00831a14020801c80ab17a40114041933e0484992401f803e00ee03382d3034e1b64046401f80aa087c2f08067003e00ec79482d900ea463c5a090828077015410f8071003e01ac19082eb05ba01dc0208a27066e3604406826b00762be461b85728083465c03380410fc246c4034407785b2019a035d1970bc2019c03b8097021e01043f487b30cda0b64035401f80e200743b88009003d01de19b820680d7463c794812d210501a636c92fd165a3d5a02ac067009f0b3416c8f850db24492025c04308ba50dc22980ba80430514003401f8816025200ec02104be007c13e8069043e013c00e87710012012c19286f30dda07242ca8fe309ce16546d8808505c63722025c06703e60b4c4b38007011a0b640a28076803b013c034801f004209f44c6804b00d651a400e868500ce328419281cd273a1bcc3768755197e0724068840908262bd402a404b803e01a4010827d009e0c940e68067043e012c9ce84170101013e043804f082e2c1a027c0690152013c68a827b14cd013e05480690642007c0339383009d02a6034821f004209f40548087810e1dc2054c067003e32141698a148103321457a8a14809732144aa4023a6ae07346974021804600840348067003e012c34280a91d0601c41da8323267e))) (q (ReplayFast.packedGroup 4 0x4108810f001e019c0088ae50a56048406f80090bcd004600180051241003e002822100e2084400685770442000422b8221000215dc3eb400d8006019c0028071070e0884000821104e20034007852b162e037c00486eb0de21f148ea8d01011e2602007c00300e20004108810f000a2b94490400d80060884000880b144100260018333007100163b8800d0012019c002827d003a006a006c067000a0eb400784170bd2008c006400f800a0eb4033832300550016002800f043e004437a8d1504f64aba008c00300ce003c008801900120054295801f099a004a00fcc6f052a009433340158006006400493830027407c58b40118006019c007800500223c3420889410106120423d8d150282161c009806518d21a1c80f812a80275234032401180ce003c205806100c9003e033800f0022105c0388473092e0192008c00f082e000c070806700861f340c083570d5e00bc6fb806d0185003e20b841500260014033821f003e1be41ea83d7001e233404986f31a5e1ad43408701002211c40138015016209b40234027800634bc0c0885717a500560c3818d00a24614038401188fa06646ab848b1b4a1432007d1970052003c008808b026a01e406d4011800600540a68011015d004e002821f082a007c00983f30145004e01680312366) (q (ReplayFast.packedGroup 2 0x1f402c800c800300140018001002e2a443eb400180ce000c052857724f61dc40008035000e026c0058635001d001e004800706ba2a1a001c02100ce088400180ed0017002c971879e8007000c087400f801e0c445d1400f94aa0c14523400d84be006a001c003124100260018ffc8003003400280710442) (ReplayFast.packedGroup 0 0x1400b8001160e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36364 : (runProg 6 (evenMask 217) (s36364,get4 s36364 0) p36364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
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
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h10 h36 h40 h48 h54 h68 h76 h82 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R Z7229 u82 82),(R u1 Z3 1)⟩,⟨Z917,(R (R Z4898 u48 48) u112 112),Z917,Z917⟩,⟨Z1812,(R (R (R Z5764 u36 36) u48 48) u112 112),Z1812,Z1812⟩,⟨(R u113 Z2635 113),Z6539,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3725,Z7394,(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5056 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5943 u116 116),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2943 113),Z6700,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4038,Z7644,(R u65 Z447 65)⟩,⟨Z1393,(R Z5372 u86 86),Z1393,Z1393⟩,⟨Z2218,(R Z6091 u116 116),Z2218,Z2218⟩,⟨(R Z3123 u116 116),(R Z6838 u68 68),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z695,(R (R (R Z4574 u36 36) u48 48) u112 112),Z7833,Z695⟩,⟨Z1536,(R (R Z5559 u90 90) u106 106),Z1536,Z1536⟩,⟨(R Z2372 u48 48),Z6310,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3271 63),Z6978,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R Z7252 u82 82),(R u65 Z28 65)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨Z1887,(R Z5796 u106 106),Z1887,Z1887⟩,⟨(R u113 Z2739 113),Z6568,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z270,Z3767,Z7438,Z270⟩,⟨Z1273,(R Z5128 u36 36),Z1273,Z1273⟩,⟨(R u40 Z2040 40),(R Z5991 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2988,(R (R Z6728 u68 68) u116 116),Z2988,Z2988⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z4174 u48 48) u112 112),(R Z7682 u116 116),(R u10 Z484 10)⟩,⟨(R u84 Z1429 84),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2258,(R Z6192 u82 82),Z2258,Z2258⟩,⟨Z3175,(R (R Z6875 u68 68) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4680 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6402,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,(R Z7006 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R Z7283 u82 82),(R u1 Z45 1)⟩,⟨(R Z1071 u86 86),(R Z4980 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1918,(R (R Z5828 u48 48) u112 112),Z1918,Z1918⟩,⟨(R u54 Z2776 54),Z6610,(R u54 Z2776 54),(R u54 Z2776 54)⟩⟩,⟨⟨(R Z299 u86 86),Z3830,Z7482,(R Z299 u86 86)⟩,⟨(R u10 Z1296 10),(R (R Z5189 u48 48) u112 112),(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨Z2109,(R (R Z6018 u68 68) u116 116),Z2109,Z2109⟩,⟨(R u63 Z3037 63),(R Z6766 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4302 u86 86),Z7723,(R u10 Z576 10)⟩,⟨Z1490,(R (R Z5477 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2304,(R Z6218 u82 82),Z2304,Z2304⟩,⟨(R Z3224 u118 118),(R (R Z6914 u82 82) u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4761 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5671 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2529 113),(R Z6440 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,(R Z7175 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3690,Z7338,(R Z139 u68 68)⟩,⟨(R Z1150 u24 24),(R Z5023 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z1937 40),(R (R Z5864 u48 48) u112 112),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z2852 127),(R Z6664 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3879,(R Z7609 u116 116),(R u79 Z346 79)⟩,⟨Z1355,(R (R Z5345 u86 86) u106 106),Z1355,Z1355⟩,⟨(R u10 Z2146 10),Z6063,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3091,(R Z6818 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4454 u48 48) u112 112),Z7765,(R u79 Z646 79)⟩,⟨Z1509,(R Z5531 u90 90),Z1509,Z1509⟩,⟨Z2344,Z6256,Z2344,Z2344⟩,⟨(R u127 Z3252 127),Z6941,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4864 u36 36) u48 48) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1761,Z5723,Z1761,Z1761⟩,⟨(R u54 (R u49 Z2548 49) 54),Z6491,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,⟨Z3488,(R Z7194 u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3553,(R Z7234 u82 82),(R u1 Z7 1)⟩,⟨Z937,(R (R Z4905 u76 76) u86 86),Z937,Z937⟩,⟨Z1817,(R (R Z5771 u36 36) u106 106),Z1817,Z1817⟩,⟨(R Z2669 u20 20),Z6548,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,Z7422,(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5078 u36 36) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u40 Z1981 40),(R (R Z5962 u68 68) u82 82),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u113 Z2953 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4060 u76 76) u86 86),(R Z7649 u116 116),(R Z455 u74 74)⟩,⟨Z1398,(R (R Z5380 u36 36) u86 86),Z1398,Z1398⟩,⟨Z2229,Z6100,Z2229,Z2229⟩,⟨(R u63 Z3137 63),(R Z6847 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z711,(R (R Z4608 u48 48) u112 112),(R Z7841 u116 116),Z711⟩,⟨(R Z1550 u86 86),(R (R Z5567 u90 90) u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2384,Z6318,Z2384,Z2384⟩,⟨(R u127 Z3294 127),Z6984,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R Z7259 u82 82),(R u65 Z32 65)⟩,⟨Z1027,(R (R (R Z4962 u48 48) u76 76) u112 112),Z1027,Z1027⟩,⟨Z1894,(R Z5801 u106 106),Z1894,Z1894⟩,⟨(R Z2750 u118 118),Z6578,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z275,Z3793,Z7443,Z275⟩,⟨(R Z1282 u90 90),(R (R Z5150 u36 36) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z5996 u68 68),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z2992,(R (R Z6751 u68 68) u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4258 u86 86) u90 90),Z7691,(R u15 Z519 15)⟩,⟨Z1452,(R Z5416 u86 86),Z1452,Z1452⟩,⟨(R (R Z2268 u36 36) u48 48),(R Z6198 u82 82),(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨(R u54 Z3191 54),(R (R Z6882 u68 68) u116 116),(R u54 Z3191 54),(R u54 Z3191 54)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4710 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1630 u24 24),(R Z5625 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2510 49),Z6411,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3345,(R Z7013 u116 116),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R Z7289 u82 82),(R u1 Z89 1)⟩,⟨Z1081,(R (R Z4995 u76 76) u106 106),Z1081,Z1081⟩,⟨Z1923,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1923,Z1923⟩,⟨Z2806,Z6616,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z3849,Z7567,(R u15 Z309 15)⟩,⟨(R u10 Z1300 10),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨(R Z2130 u106 106),(R Z6026 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6782 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z585,(R Z4315 u90 90),Z7729,Z585⟩,⟨Z1495,(R (R Z5503 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2317,(R (R Z6223 u82 82) u116 116),Z2317,Z2317⟩,⟨(R Z3228 u118 118),Z6921,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4788 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5683 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),Z6454,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R Z7179 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3696,Z7349,(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 Z1156 88),(R Z5030 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u54 Z1941 54),(R (R Z5870 u48 48) u112 112),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u54 (R u40 Z2862 40) 54),Z6674,(R u54 (R u40 Z2862 40) 54),(R u54 (R u40 Z2862 40) 54)⟩⟩,⟨⟨(R u40 Z366 40),Z3883,Z7626,(R u40 Z366 40)⟩,⟨Z1369,(R (R Z5353 u36 36) u86 86),Z1369,Z1369⟩,⟨(R u10 Z2152 10),Z6067,(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨Z3096,(R Z6823 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4498 u48 48) u112 112),(R Z7773 u116 116),(R u79 Z657 79)⟩,⟨Z1513,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1513,Z1513⟩,⟨Z2353,Z6272,Z2353,Z2353⟩,⟨(R u127 Z3256 127),Z6960,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4871,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1785,(R Z5736 u106 106),Z1785,Z1785⟩,⟨(R u113 Z2575 113),Z6504,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3495,(R Z7201 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R Z7239 u82 82),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),(R Z4919 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z5779 u36 36) u48 48) u112 112),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6554,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3742,Z7426,(R u65 Z239 65)⟩,⟨Z1236,(R Z5087 u86 86),Z1236,Z1236⟩,⟨Z2022,(R Z5968 u68 68),Z2022,Z2022⟩,⟨Z2961,(R Z6719 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u10 Z471 10),(R Z4110 u76 76),Z7662,(R u10 Z471 10)⟩,⟨Z1406,(R Z5389 u86 86),Z1406,Z1406⟩,⟨Z2237,(R Z6174 u82 82),Z2237,Z2237⟩,⟨(R u127 Z3152 127),(R Z6858 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4621 u106 106),(R Z7850 u116 116),(R Z718 u74 74)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5573 u48 48) u90 90) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6330,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R Z3316 u112 112),Z6991,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3614,(R Z7266 u82 82),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1046,(R (R (R Z4969 u36 36) u76 76) u90 90),Z1046,Z1046⟩,⟨Z1900,(R (R Z5811 u48 48) u112 112),Z1900,Z1900⟩,⟨(R u54 Z2766 54),Z6588,(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨Z286,Z3799,Z7455,Z286⟩,⟨Z1287,(R (R Z5161 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2083,(R Z6006 u68 68),Z2083,Z2083⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6755 u68 68) u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4270 u86 86),Z7696,(R u79 Z550 79)⟩,⟨Z1470,(R (R Z5424 u90 90) u106 106),Z1470,Z1470⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6203 u82 82),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3200,(R Z6905 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z741 15),Z4722,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u88 Z1646 88),(R Z5636 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2516 49),Z6420,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3355,Z7026,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,Z7299,(R u1 Z100 1)⟩,⟨(R u54 Z1085 54),(R Z5009 u76 76),(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨(R u54 (R u40 Z1927 40) 54),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,⟨(R u127 Z2834 127),Z6626,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3861,Z7577,(R u79 Z328 79)⟩,⟨(R u10 Z1304 10),(R (R (R Z5330 u36 36) u86 86) u90 90),(R u10 Z1304 10),(R u10 Z1304 10)⟩,⟨Z2135,(R Z6035 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4394 u90 90) u106 106),Z7747,(R u15 Z621 15)⟩,⟨Z1500,(R Z5509 u90 90),Z1500,Z1500⟩,⟨Z2327,(R Z6232 u82 82),Z2327,Z2327⟩,⟨(R u63 Z3237 63),Z6926,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4808,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1736 u36 36),(R (R Z5703 u48 48) u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2540 113),Z6462,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R Z7184 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3703,Z7358,(R u1 Z195 1)⟩,⟨(R u88 Z1162 88),(R (R Z5040 u76 76) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1955,Z5890,Z1955,Z1955⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6679 u116 116),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u88 Z393 88),(R Z3911 u86 86),Z7633,(R u88 Z393 88)⟩,⟨Z1377,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1377,Z1377⟩,⟨(R u10 Z2156 10),Z6080,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3109,(R Z6828 u68 68),Z3109,Z3109⟩⟩,⟨⟨Z669,Z4522,Z7793,Z669⟩,⟨Z1517,(R (R Z5542 u36 36) u90 90),Z1517,Z1517⟩,⟨Z2357,(R Z6284 u116 116),Z2357,Z2357⟩,⟨(R u127 Z3260 127),(R Z6968 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4878,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),(R (R Z5748 u48 48) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2596 49),Z6520,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3503,(R Z7218 u82 82),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R Z7245 u82 82) u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z952 84),(R (R Z4941 u76 76) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R (R (R Z5785 u36 36) u48 48) u112 112),Z1871,Z1871⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z6559 u116 116),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩⟩,⟨⟨Z261,Z3747,Z7433,Z261⟩,⟨Z1248,(R (R Z5108 u90 90) u106 106),Z1248,Z1248⟩,⟨(R Z2028 u104 104),(R Z5982 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2978,(R Z6723 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u10 Z478 10),(R Z4127 u86 86),Z7674,(R u10 Z478 10)⟩,⟨(R Z1415 u20 20),(R (R Z5400 u86 86) u106 106),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2242,(R Z6186 u82 82),Z2242,Z2242⟩,⟨(R u127 Z3163 127),(R Z6870 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z722 u74 74),(R (R (R Z4659 u48 48) u106 106) u112 112),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5583 u48 48) u90 90) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2401,(R Z6338 u116 116),Z2401,Z2401⟩,⟨Z3320,(R Z6998 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R Z7278 u82 82),(R u1 Z41 1)⟩,⟨Z1064,(R (R Z4973 u76 76) u90 90),Z1064,Z1064⟩,⟨Z1911,(R Z5818 u106 106),Z1911,Z1911⟩,⟨(R u54 Z2771 54),Z6598,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨Z295,Z3813,Z7467,Z295⟩,⟨Z1292,(R Z5176 u106 106),Z1292,Z1292⟩,⟨Z2104,(R Z6011 u68 68),Z2104,Z2104⟩,⟨(R u63 Z3019 63),(R (R Z6760 u68 68) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4290 u86 86),Z7718,(R u79 Z557 79)⟩,⟨Z1479,(R (R Z5450 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2295,(R Z6212 u82 82),Z2295,Z2295⟩,⟨Z3215,(R Z6909 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4744 u76 76) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1655,(R (R Z5648 u48 48) u112 112),Z1655,Z1655⟩,⟨(R u113 Z2525 113),Z6434,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,(R Z7031 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,Z7322,(R u65 Z127 65)⟩,⟨(R u54 Z1095 54),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u54 Z1932 54),(R (R Z5857 u48 48) u112 112),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u127 Z2846 127),Z6659,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,Z7587,(R u79 Z340 79)⟩,⟨(R u10 Z1308 10),(R (R Z5335 u86 86) u90 90),(R u10 Z1308 10),(R u10 Z1308 10)⟩,⟨Z2141,Z6050,Z2141,Z2141⟩,⟨Z3082,(R Z6808 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z632 15),(R Z4418 u90 90),Z7758,(R u15 Z632 15)⟩,⟨Z1504,(R Z5519 u90 90),Z1504,Z1504⟩,⟨Z2340,Z6246,Z2340,Z2340⟩,⟨(R u127 Z3248 127),Z6934,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4834 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1754,(R (R (R Z5713 u36 36) u48 48) u112 112),Z1754,Z1754⟩,⟨(R u49 Z2544 49),Z6476,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3463,(R Z7190 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3718,(R Z7374 u116 116),(R u1 Z206 1)⟩,⟨Z1171,(R (R (R Z5051 u48 48) u76 76) u112 112),Z1171,Z1171⟩,⟨(R (R Z1971 u104 104) u118 118),Z5911,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2927 49),(R Z6691 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3998,Z7638,(R u10 (R u1 Z415 1) 10)⟩,⟨Z1388,(R (R Z5366 u86 86) u106 106),Z1388,Z1388⟩,⟨Z2210,Z6086,Z2210,Z2210⟩,⟨(R Z3118 u116 116),(R Z6833 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z686,Z4550,(R Z7809 u116 116),Z686⟩,⟨Z1525,(R (R Z5550 u36 36) u90 90),Z1525,Z1525⟩,⟨Z2367,Z6298,Z2367,Z2367⟩,⟨(R u63 Z3265 63),Z6973,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z886 u20 20),(R Z4888 u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1799,(R (R (R Z5757 u36 36) u48 48) u112 112),Z1799,Z1799⟩,⟨(R u49 Z2610 49),Z6534,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,(R (R Z7224 u82 82) u116 116),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,(R Z7230 u82 82),(R u1 Z4 1)⟩,⟨Z934,(R (R Z4899 u48 48) u112 112),Z934,Z934⟩,⟨Z1813,(R (R Z5768 u36 36) u106 106),Z1813,Z1813⟩,⟨(R u113 Z2636 113),Z6540,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3729,(R Z7396 u116 116),(R u65 Z225 65)⟩,⟨(R u88 Z1216 88),(R Z5073 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1977,(R Z5954 u68 68),Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z6706 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4042,Z7646,(R u65 Z449 65)⟩,⟨Z1394,(R (R Z5373 u36 36) u86 86),Z1394,Z1394⟩,⟨Z2219,(R Z6092 u116 116),Z2219,Z2219⟩,⟨Z3124,(R Z6840 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z705,(R (R (R Z4576 u36 36) u48 48) u112 112),Z7836,Z705⟩,⟨Z1542,(R Z5560 u90 90),Z1542,Z1542⟩,⟨(R Z2374 u48 48),Z6311,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u63 Z3273 63),(R Z6979 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R Z7253 u82 82),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4949 u76 76) u86 86),Z1023,Z1023⟩,⟨Z1891,(R Z5797 u106 106),Z1891,Z1891⟩,⟨(R u113 Z2743 113),Z6570,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z271,Z3771,Z7439,Z271⟩,⟨Z1274,(R (R Z5134 u48 48) u112 112),Z1274,Z1274⟩,⟨(R u40 Z2046 40),(R Z5992 u68 68),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2989,(R Z6730 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z512,Z4178,Z7684,Z512⟩,⟨(R u84 Z1438 84),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z6194 u82 82),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3177,(R Z6877 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4694 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1627 u24 24),Z5607,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6404,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,Z7008,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R (R Z7284 u82 82) u116 116),(R u65 Z68 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z4987 u48 48) u76 76) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1919,(R (R Z5832 u48 48) u112 112),Z1919,Z1919⟩,⟨(R u54 Z2777 54),Z6611,(R u54 Z2777 54),(R u54 Z2777 54)⟩⟩,⟨⟨Z300,Z3842,(R Z7483 u116 116),Z300⟩,⟨Z1297,Z5190,Z1297,Z1297⟩,⟨Z2121,(R (R Z6019 u68 68) u116 116),Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R Z6768 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u10 Z579 10),(R Z4306 u86 86),(R Z7724 u116 116),(R u10 Z579 10)⟩,⟨Z1491,(R (R Z5484 u48 48) u112 112),Z1491,Z1491⟩,⟨Z2312,(R Z6219 u82 82),Z2312,Z2312⟩,⟨(R Z3225 u118 118),(R Z6916 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4764 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5673 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),Z6446,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R Z7176 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z146,Z3691,Z7343,Z146⟩,⟨(R Z1151 u24 24),(R Z5024 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u54 (R u40 Z1938 40) 54),(R (R Z5865 u48 48) u112 112),(R u54 (R u40 Z1938 40) 54),(R u54 (R u40 Z1938 40) 54)⟩,⟨Z2855,Z6670,Z2855,Z2855⟩⟩,⟨⟨Z349,Z3880,Z7611,Z349⟩,⟨Z1356,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1356,Z1356⟩,⟨Z2148,Z6064,Z2148,Z2148⟩,⟨Z3092,(R Z6819 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z647 79),Z4458,(R Z7767 u116 116),(R u79 Z647 79)⟩,⟨Z1510,(R (R Z5532 u36 36) u90 90),Z1510,Z1510⟩,⟨Z2345,Z6260,Z2345,Z2345⟩,⟨(R u127 Z3253 127),Z6942,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z811,Z4868,Z811,Z811⟩,⟨(R Z1762 u106 106),Z5724,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2549 49),Z6494,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,(R Z7197 u82 82),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3557,(R (R Z7235 u82 82) u116 116),(R u1 Z8 1)⟩,⟨(R Z938 u20 20),(R Z4912 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1846,(R (R Z5773 u36 36) u106 106),Z1846,Z1846⟩,⟨(R (R Z2670 u20 20) u36 36),Z6550,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,Z7423,(R u65 Z233 65)⟩,⟨(R u88 Z1228 88),(R Z5079 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2015,(R (R Z5963 u68 68) u82 82),Z2015,Z2015⟩,⟨(R u113 Z2955 113),(R Z6715 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u10 Z462 10),(R (R Z4066 u76 76) u90 90),Z7651,(R u10 Z462 10)⟩,⟨Z1400,(R (R Z5381 u36 36) u86 86),Z1400,Z1400⟩,⟨Z2230,(R Z6169 u82 82),Z2230,Z2230⟩,⟨(R u63 Z3139 63),(R Z6850 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z712,Z4610,(R Z7843 u116 116),Z712⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2394,Z6320,Z2394,Z2394⟩,⟨(R u127 Z3295 127),Z6987,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R Z7261 u82 82),(R u65 Z34 65)⟩,⟨Z1032,(R (R Z4966 u76 76) u90 90),Z1032,Z1032⟩,⟨Z1896,Z5802,Z1896,Z1896⟩,⟨(R u54 Z2756 54),Z6580,(R u54 Z2756 54),(R u54 Z2756 54)⟩⟩,⟨⟨Z277,Z3794,Z7449,Z277⟩,⟨(R Z1283 u90 90),(R (R (R Z5153 u36 36) u48 48) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z5998 u68 68),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨Z3002,(R (R Z6752 u68 68) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4259 u86 86) u90 90),Z7692,(R u15 Z525 15)⟩,⟨Z1464,(R Z5417 u86 86),Z1464,Z1464⟩,⟨Z2276,(R Z6199 u82 82),Z2276,Z2276⟩,⟨(R u54 Z3194 54),(R Z6901 u82 82),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4714 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1631 u24 24),(R (R Z5628 u48 48) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2511 49),Z6414,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,Z7015,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R (R Z7291 u82 82) u116 116),(R u1 Z90 1)⟩,⟨Z1082,(R (R (R Z4998 u48 48) u76 76) u112 112),Z1082,Z1082⟩,⟨Z1924,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1924,Z1924⟩,⟨(R u63 Z2814 63),(R Z6618 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3854,Z7570,(R u15 Z314 15)⟩,⟨Z1301,(R (R Z5327 u86 86) u90 90),Z1301,Z1301⟩,⟨(R Z2131 u106 106),(R Z6027 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6783 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z590,(R (R Z4354 u48 48) u112 112),(R Z7731 u116 116),Z590⟩,⟨Z1496,(R (R Z5504 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2318,(R (R Z6224 u82 82) u116 116),Z2318,Z2318⟩,⟨(R Z3229 u118 118),Z6922,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4790 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1712,Z1712⟩,⟨(R u113 Z2536 113),Z6456,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,(R Z7180 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3697,(R Z7350 u116 116),(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 Z1158 88),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1942,(R (R Z5871 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u54 Z2870 54),Z6675,(R u54 Z2870 54),(R u54 Z2870 54)⟩⟩,⟨⟨(R u40 Z371 40),Z3884,(R Z7627 u116 116),(R u40 Z371 40)⟩,⟨Z1370,(R Z5354 u86 86),Z1370,Z1370⟩,⟨Z2153,Z6068,Z2153,Z2153⟩,⟨Z3100,(R Z6824 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z658 79),Z4502,Z7775,(R u79 Z658 79)⟩,⟨Z1514,(R Z5539 u90 90),Z1514,Z1514⟩,⟨Z2354,Z6276,Z2354,Z2354⟩,⟨(R u127 Z3257 127),Z6963,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4872 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1786 u36 36),(R (R Z5739 u48 48) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z6512,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3496,(R Z7215 u82 82),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R Z7240 u82 82),(R u65 Z19 65)⟩,⟨(R u84 Z949 84),(R (R Z4937 u76 76) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5780 u36 36),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2700,Z6555,Z2700,Z2700⟩⟩,⟨⟨Z244,Z3743,Z7429,Z244⟩,⟨Z1239,(R (R Z5098 u48 48) u112 112),Z1239,Z1239⟩,⟨(R Z2024 u104 104),(R Z5970 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,(R Z6720 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u10 Z472 10),(R Z4114 u76 76),Z7663,(R u10 Z472 10)⟩,⟨Z1407,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1407,Z1407⟩,⟨Z2238,(R Z6176 u82 82),Z2238,Z2238⟩,⟨(R u127 Z3153 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4634 u48 48) u112 112),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5577 u48 48) u90 90) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2398 u112 112),Z6334,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3317,Z6993,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R Z7268 u82 82),(R u1 Z38 1)⟩,⟨Z1048,(R (R Z4970 u76 76) u90 90),Z1048,Z1048⟩,⟨Z1901,(R (R Z5812 u48 48) u112 112),Z1901,Z1901⟩,⟨(R u54 Z2767 54),(R Z6590 u116 116),(R u54 Z2767 54),(R u54 Z2767 54)⟩⟩,⟨⟨Z288,Z3800,Z7457,Z288⟩,⟨Z1289,(R (R Z5168 u48 48) u112 112),Z1289,Z1289⟩,⟨Z2084,(R Z6007 u68 68),Z2084,Z2084⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6756 u68 68) u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4271 u86 86),(R Z7702 u116 116),(R u79 Z551 79)⟩,⟨Z1471,(R (R (R Z5427 u48 48) u90 90) u112 112),Z1471,Z1471⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6204 u82 82),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3209,(R Z6906 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z742 79),Z4726,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u88 Z1647 88),(R (R Z5639 u48 48) u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2517 49),Z6426,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3357,Z7027,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R Z7304 u116 116),(R u1 Z104 1)⟩,⟨(R u54 Z1086 54),(R Z5010 u76 76),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u40 Z1928 40),(R Z5850 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2837 127),Z6627,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3863,Z7578,(R u79 Z331 79)⟩,⟨(R u10 Z1305 10),(R (R Z5331 u86 86) u90 90),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z2137,(R Z6036 u82 82),Z2137,Z2137⟩,⟨(R u127 Z3063 127),(R Z6792 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4402 u90 90),Z7754,(R u15 Z622 15)⟩,⟨Z1501,(R Z5510 u90 90),Z1501,Z1501⟩,⟨Z2329,Z6236,Z2329,Z2329⟩,⟨(R u63 Z3239 63),Z6927,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4809 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1737,(R (R Z5704 u48 48) u112 112),Z1737,Z1737⟩,⟨Z2541,Z6464,Z2541,Z2541⟩,⟨Z3458,(R (R Z7185 u82 82) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3704,Z7361,(R u1 Z199 1)⟩,⟨(R u88 Z1165 88),(R (R Z5041 u76 76) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1957,Z5895,Z1957,Z1957⟩,⟨Z2912,(R Z6680 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z3959 u48 48) u112 112),Z7634,(R (R Z401 u68 68) u104 104)⟩,⟨Z1381,(R Z5362 u86 86),Z1381,Z1381⟩,⟨Z2157,Z6082,Z2157,Z2157⟩,⟨Z3110,(R Z6829 u68 68),Z3110,Z3110⟩⟩,⟨⟨Z671,Z4534,(R Z7795 u116 116),Z671⟩,⟨Z1518,(R (R (R Z5544 u36 36) u90 90) u106 106),Z1518,Z1518⟩,⟨Z2358,Z6290,Z2358,Z2358⟩,⟨(R u127 Z3261 127),Z6970,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z881,(R (R Z4879 u48 48) u112 112),Z881,Z881⟩,⟨Z1796,(R (R Z5749 u48 48) u112 112),Z1796,Z1796⟩,⟨(R u49 Z2597 49),(R Z6522 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,(R Z7219 u82 82),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R Z7247 u82 82),(R u65 Z24 65)⟩,⟨(R u84 Z953 84),(R (R (R Z4942 u36 36) u76 76) u86 86),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1873,(R Z5786 u36 36),Z1873,Z1873⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z6560 u116 116),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩⟩,⟨⟨Z263,Z3756,Z7434,Z263⟩,⟨Z1256,(R (R (R Z5111 u48 48) u90 90) u112 112),Z1256,Z1256⟩,⟨Z2029,(R Z5986 u68 68),Z2029,Z2029⟩,⟨Z2981,(R Z6725 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u10 Z480 10),(R Z4134 u90 90),Z7678,(R u10 Z480 10)⟩,⟨(R Z1418 u20 20),(R (R Z5401 u86 86) u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2245,(R Z6188 u82 82),Z2245,Z2245⟩,⟨(R u127 Z3164 127),(R (R Z6871 u68 68) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z723 u74 74),(R (R (R Z4660 u48 48) u106 106) u112 112),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5589,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6339 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3321,Z7000,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R Z7279 u82 82),(R u1 Z42 1)⟩,⟨Z1065,(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),Z1065,Z1065⟩,⟨Z1912,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1912,Z1912⟩,⟨(R u54 Z2773 54),Z6599,(R u54 Z2773 54),(R u54 Z2773 54)⟩⟩,⟨⟨(R Z296 u86 86),Z3814,Z7478,(R Z296 u86 86)⟩,⟨Z1293,(R (R Z5179 u48 48) u112 112),Z1293,Z1293⟩,⟨Z2105,(R Z6014 u68 68),Z2105,Z2105⟩,⟨(R u63 Z3023 63),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4294 u86 86),Z7719,(R Z562 u76 76)⟩,⟨Z1480,(R (R Z5460 u48 48) u112 112),Z1480,Z1480⟩,⟨Z2300,(R Z6214 u82 82),Z2300,Z2300⟩,⟨Z3216,(R Z6911 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z746 79),(R Z4746 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5654,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),Z6436,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3376,Z7033,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3666,Z7327,(R u65 Z128 65)⟩,⟨(R u54 Z1096 54),(R (R (R (R Z5017 u36 36) u48 48) u76 76) u112 112),(R u54 Z1096 54),(R u54 Z1096 54)⟩,⟨(R u54 Z1934 54),(R (R Z5858 u48 48) u112 112),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u127 Z2847 127),Z6660,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3873,(R Z7594 u116 116),(R u79 Z341 79)⟩,⟨Z1310,(R (R (R (R Z5336 u48 48) u86 86) u90 90) u112 112),Z1310,Z1310⟩,⟨(R u10 Z2143 10),Z6054,(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z3085,(R Z6810 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z634 15),Z4426,Z7759,(R u15 Z634 15)⟩,⟨Z1505,(R Z5521 u90 90),Z1505,Z1505⟩,⟨Z2341,Z6248,Z2341,Z2341⟩,⟨(R u127 Z3249 127),Z6935,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4847,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1757,(R Z5716 u36 36),Z1757,Z1757⟩,⟨(R u49 Z2545 49),Z6480,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3464,(R Z7191 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3719,Z7376,(R u1 Z207 1)⟩,⟨Z1181,(R (R (R Z5052 u48 48) u76 76) u112 112),Z1181,Z1181⟩,⟨(R (R Z1973 u104 104) u118 118),Z5915,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u49 Z2930 49),(R Z6692 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z423 1),Z4006,Z7639,(R u1 Z423 1)⟩,⟨Z1389,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1389,Z1389⟩,⟨Z2212,Z6087,Z2212,Z2212⟩,⟨(R Z3119 u116 116),(R Z6834 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4554 u36 36),Z7811,(R u10 Z688 10)⟩,⟨Z1526,(R (R Z5552 u90 90) u106 106),Z1526,Z1526⟩,⟨Z2368,Z6302,Z2368,Z2368⟩,⟨(R u63 Z3266 63),Z6974,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4890 u48 48) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1800,(R Z5758 u36 36),Z1800,Z1800⟩,⟨(R u113 Z2632 113),Z6535,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R Z7226 u82 82),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,(R Z7232 u82 82),(R u1 Z5 1)⟩,⟨Z935,(R (R Z4900 u48 48) u112 112),Z935,Z935⟩,⟨Z1814,(R (R Z5769 u36 36) u106 106),Z1814,Z1814⟩,⟨(R Z2645 u116 116),Z6546,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z226 65),Z3730,Z7412,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5074 u86 86) u90 90),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u40 Z1978 40),(R Z5955 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2947 113),(R Z6707 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4046,Z7647,(R u65 Z450 65)⟩,⟨Z1395,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1395,Z1395⟩,⟨Z2223,Z6098,Z2223,Z2223⟩,⟨(R u63 Z3127 63),(R Z6842 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z706,(R Z4578 u36 36),(R Z7837 u116 116),Z706⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5561 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2382,Z6314,Z2382,Z2382⟩,⟨(R u127 Z3291 127),Z6981,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R (R Z7254 u82 82) u116 116),(R u65 Z30 65)⟩,⟨Z1025,(R (R Z4950 u76 76) u86 86),Z1025,Z1025⟩,⟨Z1892,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1892,Z1892⟩,⟨(R u113 Z2744 113),Z6571,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z272,Z3773,Z7440,Z272⟩,⟨Z1277,(R (R Z5144 u48 48) u112 112),Z1277,Z1277⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),(R Z5994 u68 68),(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨Z2990,(R (R Z6748 u68 68) u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z513 15),Z4182,(R Z7686 u116 116),(R u15 Z513 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5413 u48 48) u86 86) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2264 u36 36) u48 48),(R Z6195 u82 82),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨(R u54 Z3182 54),(R (R Z6878 u68 68) u116 116),(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨(R u15 Z731 15),Z4698,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1628 u24 24),(R (R (R Z5613 u36 36) u48 48) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6406,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,Z7011,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),Z3639,(R Z7286 u82 82),(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨(R Z1074 u86 86),(R Z4989 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1920,(R (R Z5833 u48 48) u112 112),Z1920,Z1920⟩,⟨(R u54 Z2778 54),Z6612,(R u54 Z2778 54),(R u54 Z2778 54)⟩⟩,⟨⟨(R u15 Z302 15),Z3847,Z7485,(R u15 Z302 15)⟩,⟨(R u10 Z1298 10),(R (R Z5313 u86 86) u90 90),(R u10 Z1298 10),(R u10 Z1298 10)⟩,⟨Z2122,(R (R Z6020 u68 68) u116 116),Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R Z6778 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u10 Z580 10),(R Z4308 u86 86),Z7726,(R u10 Z580 10)⟩,⟨Z1492,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1492,Z1492⟩,⟨Z2313,(R Z6220 u82 82),Z2313,Z2313⟩,⟨Z3226,Z6917,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z751 79),(R Z4784 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5676 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),Z6448,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R Z7177 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3692,Z7344,(R Z162 u20 20)⟩,⟨(R Z1153 u24 24),(R (R (R Z5025 u48 48) u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1939 40),Z5866,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2859,Z6671,Z2859,Z2859⟩⟩,⟨⟨Z353,Z3881,Z7623,Z353⟩,⟨Z1364,(R Z5350 u86 86),Z1364,Z1364⟩,⟨(R u10 Z2149 10),Z6065,(R u10 Z2149 10),(R u10 Z2149 10)⟩,⟨Z3093,(R Z6820 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z648 79),Z4466,Z7770,(R u79 Z648 79)⟩,⟨Z1511,(R Z5533 u90 90),Z1511,Z1511⟩,⟨Z2347,Z6264,Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R Z6943 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4869 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1763 u106 106),(R (R Z5728 u48 48) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2550 49),Z6495,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3491,(R Z7198 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3559,(R Z7237 u82 82),(R u1 Z9 1)⟩,⟨(R Z940 u20 20),(R Z4913 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5774 u36 36),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6551,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3739,Z7424,(R u65 Z237 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5081 u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2016,(R (R Z5964 u68 68) u82 82),Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R Z6716 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u10 Z463 10),(R (R Z4094 u76 76) u106 106),Z7655,(R u10 Z463 10)⟩,⟨Z1401,(R (R Z5383 u86 86) u106 106),Z1401,Z1401⟩,⟨Z2235,(R Z6170 u82 82),Z2235,Z2235⟩,⟨(R u63 Z3140 63),(R (R Z6853 u68 68) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z713,Z4611,Z7845,Z713⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5569 u90 90) u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6326,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3297 127),Z6988,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z35,Z3602,(R (R Z7262 u82 82) u116 116),Z35⟩,⟨Z1037,(R (R Z4967 u76 76) u90 90),Z1037,Z1037⟩,⟨Z1897,(R (R Z5803 u48 48) u112 112),Z1897,Z1897⟩,⟨(R u54 Z2761 54),Z6582,(R u54 Z2761 54),(R u54 Z2761 54)⟩⟩,⟨⟨Z282,Z3795,(R Z7450 u116 116),Z282⟩,⟨(R Z1285 u90 90),(R Z5156 u36 36),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),(R Z5999 u68 68),(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨(R Z3012 u106 106),(R (R Z6753 u68 68) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4262 u86 86),Z7693,(R u15 Z530 15)⟩,⟨Z1465,(R Z5419 u90 90),Z1465,Z1465⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6200 u82 82),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u54 Z3195 54),(R Z6902 u82 82),(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4716 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u88 Z1643 88),(R Z5632 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2514 49),Z6416,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,Z7023,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,Z7296,(R u1 Z91 1)⟩,⟨(R u54 Z1083 54),(R Z5003 u76 76),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u40 Z1925 40),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z2815 63),(R Z6619 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3858,Z7573,(R u15 Z317 15)⟩,⟨(R u10 Z1302 10),(R (R Z5328 u86 86) u90 90),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨(R Z2133 u106 106),(R Z6028 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),(R Z6785 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,(R Z4370 u90 90),Z7744,Z618⟩,⟨Z1497,(R (R Z5505 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2319,(R Z6230 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3232 63),Z6923,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1733 u36 36),(R Z5692 u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2537 113),Z6458,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3446,(R Z7182 u82 82),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3699,Z7352,(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 Z1159 88),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u54 Z1943 54),Z5872,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 (R u40 Z2871 40) 54),Z6676,(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩⟩,⟨⟨(R Z374 u24 24),Z3885,Z7629,(R Z374 u24 24)⟩,⟨Z1371,(R Z5355 u86 86),Z1371,Z1371⟩,⟨(R u10 Z2154 10),Z6070,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3101,(R Z6825 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z659 79),Z4506,(R Z7784 u116 116),(R u79 Z659 79)⟩,⟨Z1515,(R Z5540 u90 90),Z1515,Z1515⟩,⟨Z2355,Z6280,Z2355,Z2355⟩,⟨(R u127 Z3258 127),Z6966,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4876 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1787 u36 36),(R (R Z5743 u48 48) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2594,Z6516,Z2594,Z2594⟩,⟨Z3498,(R Z7216 u82 82),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R Z7243 u82 82),(R u65 Z20 65)⟩,⟨(R u84 Z950 84),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z5783 u36 36) u48 48) u112 112),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u54 (R u49 Z2701 49) 54),Z6556,(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩⟩,⟨⟨Z247,Z3745,Z7430,Z247⟩,⟨Z1242,(R Z5102 u90 90),Z1242,Z1242⟩,⟨(R Z2025 u104 104),(R Z5978 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2968,(R Z6721 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u10 Z474 10),(R Z4118 u76 76),(R Z7664 u116 116),(R u10 Z474 10)⟩,⟨Z1410,(R Z5396 u86 86),Z1410,Z1410⟩,⟨Z2240,(R Z6182 u82 82),Z2240,Z2240⟩,⟨(R u127 Z3154 127),(R Z6862 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4636 u48 48) u112 112),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5581 u48 48) u90 90) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2399 u106 106),Z6335,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3318,Z6996,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R (R Z7269 u82 82) u116 116),(R u1 Z39 1)⟩,⟨Z1049,(R (R Z4971 u76 76) u90 90),Z1049,Z1049⟩,⟨Z1905,(R (R Z5813 u48 48) u112 112),Z1905,Z1905⟩,⟨(R u54 Z2768 54),(R Z6591 u116 116),(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨Z291,Z3810,Z7460,Z291⟩,⟨Z1290,(R (R (R Z5174 u48 48) u106 106) u112 112),Z1290,Z1290⟩,⟨Z2086,(R Z6008 u68 68),Z2086,Z2086⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6758 u68 68) u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4274 u36 36) u86 86),Z7708,(R u79 Z555 79)⟩,⟨Z1473,(R (R Z5439 u48 48) u112 112),Z1473,Z1473⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6210 u82 82),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3210,(R Z6907 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z743 79),Z4730,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u88 Z1649 88),(R (R Z5643 u48 48) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2518 49),Z6428,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,(R Z7028 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z113,Z3661,Z7306,Z113⟩,⟨Z1093,(R Z5011 u76 76),Z1093,Z1093⟩,⟨(R u54 Z1930 54),(R Z5851 u106 106),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u127 Z2840 127),Z6628,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3864,Z7583,(R u79 Z334 79)⟩,⟨Z1306,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1306,Z1306⟩,⟨Z2139,Z6040,Z2139,Z2139⟩,⟨Z3068,(R Z6806 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4406 u48 48) u90 90) u112 112),Z7755,(R u15 Z630 15)⟩,⟨Z1502,(R (R Z5514 u90 90) u106 106),Z1502,Z1502⟩,⟨Z2330,Z6242,Z2330,Z2330⟩,⟨(R u63 Z3242 63),(R Z6929 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4819 u90 90) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1750,(R Z5708 u36 36),Z1750,Z1750⟩,⟨(R u54 (R u49 Z2542 49) 54),Z6472,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3460,(R Z7187 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3706,Z7362,(R u1 Z200 1)⟩,⟨Z1167,(R (R (R Z5043 u48 48) u76 76) u112 112),Z1167,Z1167⟩,⟨Z1959,Z5903,Z1959,Z1959⟩,⟨(R u49 Z2920 49),Z6687,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,(R Z3986 u86 86),Z7635,Z406⟩,⟨Z1382,(R (R Z5363 u36 36) u86 86),Z1382,Z1382⟩,⟨Z2189,Z6083,Z2189,Z2189⟩,⟨Z3113,(R Z6830 u68 68),Z3113,Z3113⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4538 u48 48) u112 112),Z7804,(R u10 Z676 10)⟩,⟨Z1519,(R (R (R (R Z5547 u36 36) u48 48) u90 90) u112 112),Z1519,Z1519⟩,⟨Z2365,Z6291,Z2365,Z2365⟩,⟨(R u127 Z3263 127),Z6971,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z882,Z4880,Z882,Z882⟩,⟨Z1797,Z5750,Z1797,Z1797⟩,⟨(R u49 Z2598 49),(R Z6523 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R Z7222 u82 82),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R Z7249 u82 82),(R u65 Z25 65)⟩,⟨Z969,(R (R Z4944 u76 76) u86 86),Z969,Z969⟩,⟨Z1880,(R Z5789 u106 106),Z1880,Z1880⟩,⟨(R u49 Z2719 49),Z6566,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z267,Z3763,Z7435,Z267⟩,⟨Z1259,(R Z5112 u90 90),Z1259,Z1259⟩,⟨(R u40 Z2033 40),(R Z5988 u68 68),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2984,(R Z6726 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u10 Z481 10),Z4142,(R Z7679 u116 116),(R u10 Z481 10)⟩,⟨(R u84 Z1425 84),(R (R Z5402 u86 86) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2246,(R Z6190 u82 82),Z2246,Z2246⟩,⟨(R u127 Z3165 127),(R Z6873 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4666 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5601 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6346,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3322,Z7001,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3632,(R (R Z7280 u82 82) u116 116),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1069,(R (R Z4976 u76 76) u90 90),Z1069,Z1069⟩,⟨Z1913,(R Z5822 u106 106),Z1913,Z1913⟩,⟨(R u54 Z2774 54),Z6600,(R u54 Z2774 54),(R u54 Z2774 54)⟩⟩,⟨⟨(R Z297 u86 86),Z3817,Z7479,(R Z297 u86 86)⟩,⟨(R u10 Z1294 10),(R (R Z5183 u48 48) u112 112),(R u10 Z1294 10),(R u10 Z1294 10)⟩,⟨Z2107,(R Z6015 u68 68),Z2107,Z2107⟩,⟨(R u63 Z3024 63),(R (R Z6763 u68 68) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u10 Z567 10),(R (R (R Z4298 u48 48) u86 86) u112 112),(R Z7720 u116 116),(R u10 Z567 10)⟩,⟨Z1481,(R (R (R Z5469 u36 36) u48 48) u112 112),Z1481,Z1481⟩,⟨Z2302,(R Z6215 u82 82),Z2302,Z2302⟩,⟨Z3219,(R Z6912 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5656 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6438 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R Z7035 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R Z7329 u116 116),(R u65 Z129 65)⟩,⟨(R Z1097 u24 24),(R (R Z5018 u36 36) u76 76),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u40 Z1935 40),(R (R Z5859 u48 48) u112 112),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2849 127),(R Z6662 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,Z7596,(R u79 Z343 79)⟩,⟨Z1341,(R (R Z5339 u86 86) u90 90),Z1341,Z1341⟩,⟨Z2144,Z6058,Z2144,Z2144⟩,⟨Z3086,(R (R Z6815 u68 68) u116 116),Z3086,Z3086⟩⟩,⟨⟨Z643,Z4434,Z7762,Z643⟩,⟨Z1507,(R (R Z5525 u90 90) u106 106),Z1507,Z1507⟩,⟨Z2342,Z6252,Z2342,Z2342⟩,⟨(R u127 Z3250 127),Z6936,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4855 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1759 u106 106),(R Z5718 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u54 (R u49 Z2546 49) 54),(R Z6482 u116 116),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,⟨Z3465,(R Z7192 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3722,Z7383,(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5918,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2932 49),Z6698,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4030,(R Z7640 u116 116),(R u1 Z426 1)⟩,⟨Z1390,(R Z5370 u86 86),Z1390,Z1390⟩,⟨Z2214,Z6088,Z2214,Z2214⟩,⟨(R Z3121 u116 116),(R Z6835 u68 68),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4561 u36 36) u106 106),(R Z7812 u116 116),(R u10 Z689 10)⟩,⟨Z1529,(R (R (R Z5555 u48 48) u90 90) u112 112),Z1529,Z1529⟩,⟨(R Z2369 u48 48),Z6304,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3268 63),Z6976,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z4894 u48 48) u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1808,(R Z5759 u36 36),Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6536,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,(R Z7227 u82 82),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,(R Z7233 u82 82),(R u1 Z6 1)⟩,⟨Z936,Z4901,Z936,Z936⟩,⟨Z1815,(R (R (R (R Z5770 u36 36) u48 48) u106 106) u112 112),Z1815,Z1815⟩,⟨(R Z2668 u36 36),Z6547,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R Z7420 u116 116),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5077 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u40 Z1980 40),(R Z5956 u68 68),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2952 113),(R Z6708 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4058 u76 76) u86 86),Z7648,(R u65 Z452 65)⟩,⟨Z1397,(R (R (R (R Z5378 u36 36) u48 48) u86 86) u112 112),Z1397,Z1397⟩,⟨Z2224,Z6099,Z2224,Z2224⟩,⟨(R u63 Z3128 63),(R (R Z6845 u68 68) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z707,(R (R Z4606 u48 48) u112 112),Z7839,Z707⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5562 u48 48) u90 90) u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2383,Z6316,Z2383,Z2383⟩,⟨(R u127 Z3292 127),Z6982,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R Z7256 u82 82),(R u65 Z31 65)⟩,⟨Z1026,(R (R Z4951 u76 76) u86 86),Z1026,Z1026⟩,⟨Z1893,(R Z5799 u106 106),Z1893,Z1893⟩,⟨(R u113 Z2745 113),Z6572,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z273,Z3774,(R Z7441 u116 116),Z273⟩,⟨Z1280,Z5147,Z1280,Z1280⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),(R Z5995 u68 68),(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨Z2991,(R (R Z6749 u68 68) u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z518 15),Z4186,Z7689,(R u15 Z518 15)⟩,⟨Z1447,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1447,Z1447⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z6196 u82 82),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨(R u54 Z3188 54),(R Z6880 u68 68),(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨(R u15 Z732 15),Z4706,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1629,(R (R Z5621 u48 48) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2509 49),Z6410,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,Z7012,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R (R Z7287 u82 82) u116 116),Z88⟩,⟨Z1075,(R Z4990 u76 76),Z1075,Z1075⟩,⟨Z1922,(R (R Z5834 u48 48) u112 112),Z1922,Z1922⟩,⟨(R u54 Z2779 54),Z6615,(R u54 Z2779 54),(R u54 Z2779 54)⟩⟩,⟨⟨(R u15 Z308 15),Z3848,(R Z7487 u116 116),(R u15 Z308 15)⟩,⟨Z1299,(R Z5314 u86 86),Z1299,Z1299⟩,⟨Z2125,(R Z6025 u68 68),Z2125,Z2125⟩,⟨(R u127 Z3050 127),(R Z6781 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u10 Z581 10),(R Z4310 u86 86),(R Z7727 u116 116),(R u10 Z581 10)⟩,⟨Z1494,(R Z5493 u106 106),Z1494,Z1494⟩,⟨Z2314,(R (R Z6222 u82 82) u116 116),Z2314,Z2314⟩,⟨(R Z3227 u118 118),Z6919,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4786 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5679,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),Z6452,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R Z7178 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3694,Z7348,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1154 u24 24),(R Z5027 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u54 (R u40 Z1940 40) 54),(R (R Z5869 u48 48) u112 112),(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨(R u54 Z2860 54),Z6672,(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨(R u40 Z360 40),Z3882,(R Z7624 u116 116),(R u40 Z360 40)⟩,⟨Z1366,(R Z5352 u86 86),Z1366,Z1366⟩,⟨(R u10 Z2151 10),Z6066,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z3094,(R Z6821 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z656 79),Z4470,Z7772,(R u79 Z656 79)⟩,⟨Z1512,(R (R Z5535 u90 90) u106 106),Z1512,Z1512⟩,⟨Z2348,Z6270,Z2348,Z2348⟩,⟨(R u127 Z3255 127),Z6945,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4870,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1765,Z1765⟩,⟨(R u49 Z2551 49),Z6500,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3493,(R (R Z7199 u82 82) u116 116),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3561,(R Z7238 u82 82),(R u1 Z12 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4917 u48 48) u76 76) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R (R Z5775 u36 36) u48 48) u112 112),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6552,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3741,Z7425,(R u65 Z238 65)⟩,⟨Z1235,(R (R (R Z5084 u48 48) u86 86) u112 112),Z1235,Z1235⟩,⟨Z2019,(R Z5966 u68 68),Z2019,Z2019⟩,⟨(R u113 Z2958 113),(R Z6718 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u10 Z469 10),(R (R (R Z4106 u48 48) u76 76) u112 112),Z7656,(R u10 Z469 10)⟩,⟨Z1404,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1404,Z1404⟩,⟨Z2236,(R Z6172 u82 82),Z2236,Z2236⟩,⟨(R u127 Z3151 127),(R Z6855 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z717,Z4619,(R Z7847 u116 116),Z717⟩,⟨Z1553,(R (R Z5571 u90 90) u106 106),Z1553,Z1553⟩,⟨(R (R Z2396 u106 106) u112 112),Z6328,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3299 127),(R Z6989 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7264 u82 82),(R u1 Z36 1)⟩,⟨Z1038,(R (R Z4968 u76 76) u90 90),Z1038,Z1038⟩,⟨Z1899,(R (R Z5807 u48 48) u112 112),Z1899,Z1899⟩,⟨(R u54 Z2762 54),Z6584,(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨Z284,Z3797,Z7453,Z284⟩,⟨(R Z1286 u90 90),(R Z5158 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),(R Z6000 u68 68),(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,⟨(R Z3013 u90 90),(R (R Z6754 u68 68) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4266 u86 86),(R Z7694 u116 116),(R u15 Z531 15)⟩,⟨Z1469,(R Z5420 u90 90),Z1469,Z1469⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6202 u82 82),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u54 Z3197 54),(R Z6904 u82 82),(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4718 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1645,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1645,Z1645⟩,⟨(R u49 Z2515 49),Z6418,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,(R Z7024 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,Z7297,(R u1 Z92 1)⟩,⟨Z1084,(R (R (R Z5008 u48 48) u76 76) u112 112),Z1084,Z1084⟩,⟨(R u40 Z1926 40),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u63 Z2826 63),(R Z6620 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3860,(R Z7575 u116 116),(R u15 Z320 15)⟩,⟨Z1303,(R (R Z5329 u86 86) u90 90),Z1303,Z1303⟩,⟨(R Z2134 u106 106),(R Z6034 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6788 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4374 u90 90),(R Z7745 u116 116),(R u15 Z620 15)⟩,⟨Z1499,Z5506,Z1499,Z1499⟩,⟨Z2326,(R Z6231 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3235 63),Z6924,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4797 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1735 u36 36),(R (R Z5694 u48 48) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2538 113),Z6460,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R Z7183 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z194,Z3701,Z7356,Z194⟩,⟨(R u88 Z1161 88),(R (R Z5039 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u54 Z1944 54),(R Z5887 u82 82),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u40 Z2876 40),(R Z6678 u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3886,(R Z7631 u116 116),(R u88 Z382 88)⟩,⟨Z1375,(R (R Z5356 u86 86) u106 106),Z1375,Z1375⟩,⟨(R u10 Z2155 10),Z6079,(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨Z3107,(R (R Z6826 u68 68) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z660 79),Z4510,Z7786,(R u79 Z660 79)⟩,⟨Z1516,(R Z5541 u90 90),Z1516,Z1516⟩,⟨Z2356,(R Z6282 u116 116),Z2356,Z2356⟩,⟨(R u127 Z3259 127),Z6967,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4877,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),(R (R Z5747 u48 48) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2595 49),Z6519,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3500,(R Z7217 u82 82),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R Z7244 u82 82),(R u65 Z21 65)⟩,⟨(R u84 Z951 84),(R (R Z4939 u76 76) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z5784 u36 36) u48 48) u112 112),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u54 (R u49 Z2705 49) 54),(R Z6558 u116 116),(R u54 (R u49 Z2705 49) 54),(R u54 (R u49 Z2705 49) 54)⟩⟩,⟨⟨Z250,Z3746,(R Z7431 u116 116),Z250⟩,⟨Z1247,(R Z5104 u90 90),Z1247,Z1247⟩,⟨(R Z2027 u104 104),(R Z5980 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2977,(R Z6722 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u10 Z475 10),(R Z4126 u86 86),Z7673,(R u10 Z475 10)⟩,⟨Z1413,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1413,Z1413⟩,⟨Z2241,(R Z6184 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R Z6869 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z721,(R (R (R Z4658 u48 48) u106 106) u112 112),Z721,Z721⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6336,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3319,Z6997,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3618,(R Z7271 u82 82),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1063,(R (R (R Z4972 u76 76) u90 90) u106 106),Z1063,Z1063⟩,⟨Z1906,(R Z5817 u106 106),Z1906,Z1906⟩,⟨(R u54 Z2769 54),(R Z6592 u116 116),(R u54 Z2769 54),(R u54 Z2769 54)⟩⟩,⟨⟨(R Z294 u86 86),Z3811,(R Z7465 u116 116),(R Z294 u86 86)⟩,⟨(R u10 Z1291 10),(R Z5175 u106 106),(R u10 Z1291 10),(R u10 Z1291 10)⟩,⟨Z2095,(R Z6009 u68 68),Z2095,Z2095⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z6759 u68 68) u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4286 u86 86) u106 106),(R Z7709 u116 116),(R u79 Z556 79)⟩,⟨Z1478,(R Z5447 u106 106),Z1478,Z1478⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6211 u82 82),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3213,(R Z6908 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4735 u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u88 Z1650 88),(R (R Z5647 u48 48) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2524 49),Z6432,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,Z7030,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,Z7321,(R u65 Z126 65)⟩,⟨(R u54 Z1094 54),(R (R Z5012 u36 36) u76 76),(R u54 Z1094 54),(R u54 Z1094 54)⟩,⟨Z1931,(R (R Z5853 u48 48) u112 112),Z1931,Z1931⟩,⟨(R u127 Z2841 127),Z6656,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3866,(R Z7585 u116 116),(R u79 Z335 79)⟩,⟨(R u10 Z1307 10),(R (R Z5334 u86 86) u90 90),(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨(R u10 Z2140 10),Z6042,(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨Z3071,(R Z6807 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z631 15),(R Z4410 u90 90),(R Z7756 u116 116),(R u15 Z631 15)⟩,⟨Z1503,(R (R (R Z5517 u48 48) u90 90) u112 112),Z1503,Z1503⟩,⟨Z2338,Z6244,Z2338,Z2338⟩,⟨(R u63 Z3247 63),Z6931,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4822 u48 48) u90 90) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1751,(R (R Z5710 u36 36) u106 106),Z1751,Z1751⟩,⟨(R u49 Z2543 49),Z6474,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3462,(R Z7189 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3713,Z7366,(R u1 Z201 1)⟩,⟨Z1168,(R (R (R Z5047 u48 48) u76 76) u112 112),Z1168,Z1168⟩,⟨Z1968,Z5907,Z1968,Z1968⟩,⟨(R u49 Z2921 49),Z6688,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R Z3994 u90 90),Z7637,(R u10 (R u1 Z414 1) 10)⟩,⟨Z1387,(R Z5365 u86 86),Z1387,Z1387⟩,⟨Z2191,Z6084,Z2191,Z2191⟩,⟨Z3116,(R Z6831 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u10 Z682 10),Z4542,Z7807,(R u10 Z682 10)⟩,⟨Z1520,(R (R Z5548 u36 36) u90 90),Z1520,Z1520⟩,⟨Z2366,Z6292,Z2366,Z2366⟩,⟨Z3264,Z6972,Z3264,Z3264⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z4885 u48 48) u106 106) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1798,(R (R Z5754 u36 36) u106 106),Z1798,Z1798⟩,⟨(R u49 Z2607 49),Z6532,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3517,(R Z7223 u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R Z7251 u82 82),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1886,(R (R Z5792 u48 48) u112 112),Z1886,Z1886⟩,⟨(R u113 Z2738 113),Z6567,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z269,Z3765,Z7436,Z269⟩,⟨Z1260,Z5127,Z1260,Z1260⟩,⟨(R u40 Z2034 40),(R Z5990 u68 68),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2986,(R Z6727 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u10 Z483 10),Z4146,Z7681,(R u10 Z483 10)⟩,⟨Z1427,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1427,Z1427⟩,⟨Z2252,(R Z6191 u82 82),Z2252,Z2252⟩,⟨(R u127 Z3166 127),(R Z6874 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4678 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5604 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6348,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,Z7005,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3633,(R Z7282 u82 82),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1070 u86 86),(R (R Z4977 u76 76) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1917,(R (R Z5824 u48 48) u112 112),Z1917,Z1917⟩,⟨(R u54 Z2775 54),Z6608,(R u54 Z2775 54),(R u54 Z2775 54)⟩⟩,⟨⟨(R Z298 u86 86),Z3823,(R Z7480 u116 116),(R Z298 u86 86)⟩,⟨Z1295,(R (R Z5187 u48 48) u112 112),Z1295,Z1295⟩,⟨Z2108,(R Z6016 u68 68),Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R Z6764 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z573,(R (R (R Z4300 u48 48) u86 86) u112 112),Z7722,Z573⟩,⟨Z1482,(R Z5474 u106 106),Z1482,Z1482⟩,⟨Z2303,(R Z6216 u82 82),Z2303,Z2303⟩,⟨Z3222,(R Z6913 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z748 79),(R Z4749 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5659 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6439 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R Z7173 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,Z7331,(R u65 Z130 65)⟩,⟨Z1129,(R (R Z5022 u76 76) u106 106),Z1129,Z1129⟩,⟨(R u54 (R u40 Z1936 40) 54),(R (R Z5863 u48 48) u112 112),(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨(R u127 Z2850 127),(R Z6663 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3875,Z7604,(R u79 Z344 79)⟩,⟨Z1343,(R Z5341 u86 86),Z1343,Z1343⟩,⟨(R u10 Z2145 10),Z6062,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3087,(R Z6817 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z645 79),Z4450,(R Z7763 u116 116),(R u79 Z645 79)⟩,⟨Z1508,(R (R (R Z5528 u48 48) u90 90) u112 112),Z1508,Z1508⟩,⟨Z2343,Z6255,Z2343,Z2343⟩,⟨(R u127 Z3251 127),Z6937,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4859 u36 36),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1760 u106 106),(R (R Z5721 u48 48) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u54 (R u49 Z2547 49) 54),(R Z6484 u116 116),(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,⟨Z3467,(R Z7193 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3724,Z7387,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5054 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z1975 u118 118),(R Z5942 u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2940 113),Z6699,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4034 u48 48) u112 112),Z7642,(R u65 Z446 65)⟩,⟨Z1392,(R Z5371 u86 86),Z1392,Z1392⟩,⟨Z2217,(R Z6090 u116 116),Z2217,Z2217⟩,⟨(R Z3122 u116 116),(R (R Z6836 u68 68) u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4562 u36 36) u106 106),(R Z7816 u116 116),(R u10 Z690 10)⟩,⟨Z1530,(R Z5558 u90 90),Z1530,Z1530⟩,⟨(R Z2370 u48 48),Z6306,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u63 Z3269 63),Z6977,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z889,Z4896,Z889,Z889⟩,⟨Z1809,(R (R Z5761 u36 36) u106 106),Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z6538,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,(R Z7228 u82 82),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36364 ok36364)
