import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s26784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 57349) (lf 57349)) (node (lf 8633913990596238000266) (lf 837761897184313384) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436416017) (lf 765688909446594572) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 936846586007912498) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 102265520767034) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 1135030259721961524) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248672278) (lf 7231871355800711905300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 8707800054874742849596) (lf 16980598971) (lf 16980598971))) (node (node (lf 963870385950048390) (lf 1008900880973791248) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648939) (lf 765688908842614796) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 990885382684229668) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 120960372670546) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 5234917400) (lf 1269911) (lf 1269911)) (node (lf 127008023060679) (lf 990899676537126980) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 828753597881057318) (lf 16577781959) (lf 16577781959)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 981879282806980652) (lf 33538124849165) (lf 33538124849165)) (node (lf 102157552558725185994768402) (lf 7453331359479384997900) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028069) (lf 846777891995222072) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301739535) (lf 1008926176385433690) (lf 5301739535) (lf 5301739535)) (node (lf 30239992635415) (lf 9298167921729048674362) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 7674674278363839266836) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 8707773037675025088580) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 100063074762768) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 9932890132) (lf 33539064504349) (lf 33539064504349)) (node (lf 1013431976714698912) (lf 12348489764) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3416479)) (node (node (lf 794657) (lf 119852807864344) (lf 794657) (lf 794657)) (node (lf 14027399365) (lf 1062972121162809418) (lf 14027399365) (lf 14027399365)) (node (lf 16040960235) (lf 115459861659686) (lf 16040960235) (lf 16040960235)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 117658683621392) (lf 13221666949) (lf 13221666949)) (node (lf 11409866894) (lf 8265105209906579554348) (lf 11409866894) (lf 11409866894)) (node (lf 8929206032956583854226) (lf 7674755338759085572108) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986667575) (lf 7748569360841078079544) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 123151744958480) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675685179542) (lf 1117009263874179150) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718605909) (lf 882786897804951572) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104127525053) (lf 1098986069003403332) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914386186381) (lf 981901273039798288) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916332482716) (lf 11140849702) (lf 103916332482716) (lf 103916332482716)) (node (lf 1876131) (lf 107759119400996) (lf 1876131) (lf 1876131)) (lf 3522845)) (node (node (lf 10847144904496058220550) (lf 6862963500321660567580) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6241738821) (lf 666609713080860684) (lf 6241738821) (lf 6241738821)) (node (lf 110016824881924623630630956) (lf 7748542331546732412970) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3277139))) (node (node (node (lf 13422870660) (lf 963859940924637212) (lf 13422870660) (lf 13422870660)) (node (lf 102816619585683) (lf 1135009369000722484) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206611) (lf 990868890815528972) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259417144) (lf 1098979471933636664) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 954848892909928580) (lf 837761893560287248) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639513) (lf 1008922872280514644) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218715) (lf 9002956945263654748180) (lf 139103322218715) (lf 139103322218715)) (node (lf 14093889000144529899614) (lf 120959835799626) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 8117414155484147122316) (lf 774704900767711256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 882808887433527356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1098992666072973348) (lf 7852630117) (lf 7852630117)) (lf 3195179)) (node (node (lf 57728185999397) (lf 837755300114546716) (lf 57728185999397) (lf 57728185999397)) (node (lf 100948774286038799349235726) (lf 909804095509135372) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695761) (lf 7674692309255023198258) (lf 62129722695761) (lf 62129722695761)) (lf 3408225)))) (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 7315234859) (lf 92366493564968) (lf 7315234859) (lf 7315234859)) (node (lf 53331750363153) (lf 97865930522636) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 945853785262669874) (lf 2007157) (lf 2007157))) (node (node (lf 1946296333) (lf 117658683621454) (lf 1946296333) (lf 1946296333)) (node (lf 64325524332597) (lf 1008906378532208694) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951430) (lf 7231925398996240449556) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 12617318460) (lf 16846250171) (lf 16846250171))) (node (node (lf 1261038683667218452) (lf 100059182432272) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 138001394393259) (lf 945832893937762316) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 882803388063301668) (lf 1843423) (lf 1843423)) (node (lf 1056881) (lf 14764802140) (lf 1056881) (lf 1056881))) (node (node (lf 1826959) (lf 123151745187864) (lf 1826959) (lf 1826959)) (node (lf 1035937878814244998) (lf 1004413780866187334) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454243913) (lf 7453367402570055188518) (lf 62129454243913) (lf 62129454243913)) (lf 3473729))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 103915460059277) (lf 8264961094718503436332) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410953392339) (lf 8707709956493916209164) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618513108) (lf 7674728341350577111096) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5435957261) (lf 123156241973344) (lf 5435957261) (lf 5435957261)) (node (lf 11437512781245968695318) (lf 109958679609416) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 120410684874907) (lf 828743702276407316) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180253) (lf 8707800059272789360708) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1286173) (lf 109956397858832) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 107758515421220) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 882808885621522468) (lf 843877) (lf 843877)) (lf 3490065)) (node (node (lf 319523) (lf 116555749425176) (lf 319523) (lf 319523)) (node (lf 7181295691) (lf 14966997074) (lf 7181295691) (lf 7181295691)) (node (lf 16040943819) (lf 7674674290458467172394) (lf 16040943819) (lf 16040943819)) (lf 3162443))) (node (node (node (lf 1171591) (lf 123158389325840) (lf 1171591) (lf 1171591)) (node (lf 130853293572238) (lf 9298140892434703007788) (lf 130853293572238) (lf 130853293572238)) (node (lf 64327672045651) (lf 909804097522712588) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 8707800052675719594040) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 774704900767711248) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 1117010363385823310) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605853) (lf 108861583835156) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513899808129212) (lf 114362497499206) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682645) (lf 1135023662652096528) (lf 121506840682645) (lf 121506840682645)) (node (lf 499769) (lf 1004410480452206634) (lf 499769) (lf 499769)) (node (lf 1892515) (lf 13288128548) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 100616656707719) (lf 774704905331245084) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241738765) (lf 7231790286609372577804) (lf 6241738765) (lf 6241738765)) (node (lf 1135037413930598572) (lf 8707800044979138199594) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359063))) (node (node (node (lf 1138699) (lf 94568939651116) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322978) (lf 123151745400884) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470319253) (lf 801722100888141844) (lf 134704470319253) (lf 134704470319253)) (node (lf 140754200477940) (lf 8117450201319434911804) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 116558702747780) (lf 981877083783626768) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644513974) (lf 8265123247394833252438) (lf 16644513974) (lf 16644513974)) (node (lf 139103053766813) (lf 134150351650836) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 8707854105766852788298) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 1116978477548142616) (lf 270351) (lf 270351)) (node (lf 954873085387358340) (lf 945859282216828988) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564517) (lf 852004) (lf 7852564517) (lf 7852564517)) (lf 3162419)) (node (node (lf 1400875) (lf 963856087936253980) (lf 1400875) (lf 1400875)) (node (lf 5436465225) (lf 76972793561100) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991999184976) (lf 9002857882564526833714) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 33538124898317) (lf 1116985074618597416) (lf 33538124898317) (lf 33538124898317)) (node (lf 15034097864) (lf 7231952416195958210572) (lf 15034097864) (lf 15034097864)) (node (lf 68727329169461) (lf 9003001997752602951730) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95118293049477) (lf 138549404860494) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538661720085) (lf 1008906379606097974) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 97866467393556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 9003002003250161090620) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 116553870114832) (lf 3959660571) (lf 3959660571)) (node (lf 1126003273486450842) (lf 1062926485121916940) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12986944728738600452128) (lf 990889780730806308) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249018081) (lf 16375513192) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830097) (lf 900819985864507416) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453701) (lf 936859779543466058) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 8707745999584586399782) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 107213926793232) (lf 2483200005) (lf 2483200005)) (node (lf 103365704237196) (lf 900814488709169196) (lf 103365704237196) (lf 103365704237196)) (node (lf 133604958691475) (lf 107761535320076) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135041812513980628) (lf 882806689014251576) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5570207763) (lf 1135043458626453624) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669491) (lf 8265123239698251857992) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 7674692292762348781588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 120959433146436) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127537679366701088780) (lf 109958679560208) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107741) (lf 114355585286180) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 990895278289027108) (lf 942183) (lf 942183)) (lf 3375385)) (node (node (lf 1400995) (lf 1117015860944044056) (lf 1400995) (lf 1400995)) (node (lf 128657491845314) (lf 14967079004) (lf 128657491845314) (lf 128657491845314)) (node (lf 15772246187) (lf 103365502009386) (lf 15772246187) (lf 15772246187)) (lf 3408207))) (node (node (node (lf 11208351879) (lf 138551552344080) (lf 11208351879) (lf 11208351879)) (node (lf 335889) (lf 1135001672419770412) (lf 335889) (lf 335889)) (node (lf 64327135158293) (lf 936825695286984716) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 9002956965054864048184) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801155093) (lf 85767141687312) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639543) (lf 123152819290190) (lf 8120639543) (lf 8120639543)) (node (lf 8389402717) (lf 8707773011286746021908) (lf 8389402717) (lf 8389402717)) (node (lf 1056887) (lf 120959567364166) (lf 1056887) (lf 1056887))) (node (node (lf 103914386137229) (lf 119854284357648) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 882803389875388466) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 13556596772) (lf 1990851) (lf 1990851)) (lf 3227941)) (node (node (lf 8486322021408760414342) (lf 900805692213329948) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436383245) (lf 8707529812508821061644) (lf 5436383245) (lf 5436383245)) (node (lf 138554371768492) (lf 7305739413381651562546) (lf 138554371768492) (lf 138554371768492)) (lf 3391835))) (node (node (node (lf 9597722763) (lf 116561319460916) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286643) (lf 1008922871206674484) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470204565) (lf 891794094777729044) (lf 134704470204565) (lf 134704470204565)) (node (lf 140754200477880) (lf 7674755365147364638780) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5838675991) (lf 94561490010128) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 9150593986731289870426) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 9003074038853966594068) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023663) (lf 13959495760) (lf 2023663) (lf 2023663))) (node (node (lf 778267) (lf 1116985074618007576) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 1004411581708681284) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1098999263142838308) (lf 16443547845) (lf 16443547845)) (lf 3424567)) (node (node (lf 11611234443) (lf 9150539909450900865052) (lf 11611234443) (lf 11611234443)) (node (lf 53331750412361) (lf 7674593209172499939340) (lf 53331750412361) (lf 53331750412361)) (node (lf 8255332403) (lf 8707746006181656166450) (lf 8255332403) (lf 8255332403)) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 7315234853) (lf 900814488306352172) (lf 7315234853) (lf 7315234853)) (node (lf 15034097864) (lf 8117396131735627300876) (lf 15034097864) (lf 15034097864)) (node (lf 112434676557187076642734132) (lf 7231970454783723536440) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 94568470126730) (lf 1117009268907638868) (lf 94568470126730) (lf 94568470126730)) (node (lf 93091568025198314593337380) (lf 8265096210403906191418) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133398212635) (lf 9002812830075578630164) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658419804) (lf 7674755369545411149892) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361547) (lf 7516618768) (lf 10537361547) (lf 10537361547)) (node (lf 4094124085) (lf 882786897200971796) (lf 4094124085) (lf 4094124085)) (node (lf 141302345474257) (lf 846777889042399268) (lf 141302345474257) (lf 141302345474257)) (lf 3252619)) (node (node (lf 270361) (lf 109956397858840) (lf 270361) (lf 270361)) (node (lf 1477237857751474244) (lf 14966931530) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 1925227) (lf 7748542329347709157414) (lf 1925227) (lf 1925227)) (lf 3342661))) (node (node (node (lf 1220741) (lf 102265520603152) (lf 1220741) (lf 1220741)) (node (lf 129754989961356) (lf 1008900880974069804) (lf 129754989961356) (lf 129754989961356)) (node (lf 133605361344659) (lf 9002893890470824935436) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147495) (lf 7674755362948341383224) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 3489857552) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 1135017065582559304) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321755) (lf 7674728321559367811092) (lf 6510321755) (lf 6510321755)) (node (lf 141304224522429) (lf 990899677141106756) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663781805736230924) (lf 119852807864336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399599773) (lf 120952655151140) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892581) (lf 936856480001851428) (lf 1892581) (lf 1892581)) (lf 3375389)) (node (node (lf 88255274414891845003001860) (lf 6862945485923151052828) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436432453) (lf 15839518828) (lf 5436432453) (lf 5436432453)) (node (lf 8389501035) (lf 107763548586026) (lf 8389501035) (lf 8389501035)) (lf 3539279))) (node (node (node (lf 13356032135) (lf 10939662360) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 1116992771199516724) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 120955675049996) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440295481) (lf 134152767569976) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 83418980840616371454885892) (lf 1116978477548142608) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639541) (lf 963886876006727764) (lf 8120639541) (lf 8120639541)) (node (lf 68725718556701) (lf 8707800032884510294036) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 114362765934666) (lf 1007727) (lf 1007727))) (node (node (lf 6936696433977169445004) (lf 1135030259721961488) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663171) (lf 882806688410271800) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 13959299108) (lf 7315726437) (lf 7315726437)) (lf 3162407)) (node (node (lf 3825541159) (lf 1134992876326256668) (lf 3825541159) (lf 3825541159)) (node (lf 7315628101) (lf 828739301008506892) (lf 7315628101) (lf 7315628101)) (node (lf 1958119) (lf 8707691962986127622194) (lf 1958119) (lf 1958119)) (lf 3539291))) (node (node (node (lf 11476787339) (lf 100066497511478) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834789) (lf 1008926169741606964) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098995421161226388) (lf 990873288056274964) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8255135803) (lf 9002920938456868274236) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 94563234840592) (lf 14429642899) (lf 14429642899)) (node (lf 11584825526706189451290) (lf 1135030259722092640) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1135030266232520860) (lf 846770192460890148) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067577) (lf 9003002014245277368400) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 94565516541976) (lf 1319067) (lf 1319067)) (node (lf 56630687883271) (lf 945863680263340100) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274535) (lf 7674611237864660615206) (lf 7047274535) (lf 7047274535)) (lf 3440955)) (node (node (lf 129204227498123) (lf 819747494782468136) (lf 129204227498123) (lf 129204227498123)) (node (lf 53331750412305) (lf 7231889365801174908940) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 9002902918560800620594) (lf 16443662547) (lf 16443662547)) (lf 3342697))))) (node (node (node (node (node (lf 90117) (lf 3178869) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 9297996775047603634216) (lf 1417261) (lf 1417261)) (node (lf 7584096337) (lf 8707628891700623392780) (lf 7584096337) (lf 7584096337)) (node (lf 16846315699) (lf 8707800049377184710706) (lf 16846315699) (lf 16846315699))) (node (node (lf 7453250302387237781643) (lf 963872585778118714) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 136347495825460) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248573974) (lf 91269397528596) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 9002947960054632546364) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598996) (lf 94565516541968) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399648923) (lf 846753702135431180) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 1062942977795899428) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 14093713490) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 116553870114840) (lf 1269903) (lf 1269903)) (node (lf 118210990497927) (lf 107759119622212) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 7674692302657953431590) (lf 16577781927) (lf 16577781927)) (lf 3375425))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 59927477723173) (lf 1008900880973856812) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438002440724053245970) (lf 7674692288364302270476) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028053) (lf 8707709980683172020280) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1171595) (lf 119857707090010) (lf 1171595) (lf 1171595)) (node (lf 65424633258023) (lf 1135009369001164858) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 7748461254658811691028) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 114362363281476) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627467) (lf 900822184887795728) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 14966489108) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564941984) (lf 101162049536036) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375377)) (node (node (lf 15100813469) (lf 123151745400856) (lf 15100813469) (lf 15100813469)) (node (lf 114362699792580) (lf 13959422032) (lf 114362699792580) (lf 114362699792580)) (node (lf 16846266603) (lf 11140923430) (lf 16846266603) (lf 16846266603)) (lf 3293511))) (node (node (node (lf 1105927) (lf 119857706909712) (lf 1105927) (lf 1105927)) (node (lf 15973302438) (lf 963864885774172204) (lf 15973302438) (lf 15973302438)) (node (lf 8929206034056095482002) (lf 7748542315054057996300) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 114361557975096) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 7516389392) (lf 14161240211) (lf 14161240211)) (node (lf 1107986125593821334) (lf 981902372551442510) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51133398294557) (lf 8707745989688981749780) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131228) (lf 9003074065242245660740) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230797) (lf 1008922871206674448) (lf 121506572230797) (lf 121506572230797)) (node (lf 138551150198956) (lf 14966636582) (lf 138551150198956) (lf 138551150198956)) (node (lf 1925351) (lf 1062957271447273508) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 12282306727) (lf 7379472334386467536924) (lf 12282306727) (lf 12282306727)) (node (lf 7315480645) (lf 6272559594774731063308) (lf 7315480645) (lf 7315480645)) (node (lf 139104127639725) (lf 114360618450986) (lf 139104127639725) (lf 139104127639725)) (lf 3342675))) (node (node (node (lf 109962438164612) (lf 89620667564060) (lf 109962438164612) (lf 109962438164612)) (node (lf 133602945163411) (lf 109958679560244) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330785941) (lf 8707854071681992327180) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710125199416) (lf 7453367414664683094076) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 116558702747794) (lf 900812289282998288) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279021593) (lf 9298167936022699835476) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890977949) (lf 120956211920916) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 13556842570) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615890572) (lf 85765396856856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377215173) (lf 1004410481660166204) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 14093533220) (lf 7315693637) (lf 7315693637)) (lf 3244331)) (node (node (lf 7046897705) (lf 9297996768450533867548) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465358) (lf 936825693676011532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194665) (lf 103366038880306) (lf 7584194665) (lf 7584194665)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 954855487496159272) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843385361) (lf 801717706465624076) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727597867093) (lf 120958225186866) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3020038157) (lf 123156241842254) (lf 3020038157) (lf 3020038157)) (node (lf 31339638464533) (lf 954863184077553718) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917328870719638) (lf 7305712375291212873748) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 129754989428796) (lf 16846119099) (lf 16846119099))) (node (node (lf 1261038684137005078) (lf 102258474123280) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 138001260109995) (lf 9396019212) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 891810587452260388) (lf 1827035) (lf 1827035)) (node (lf 1056865) (lf 129757136912476) (lf 1056865) (lf 1056865))) (node (node (lf 999887088542466190) (lf 7516618776) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8486466154191170060422) (lf 13288333382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 7674728331454972461094) (lf 66528037642313) (lf 66528037642313)) (lf 3506497))) (node (node (node (lf 1409392645) (lf 89620666875920) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884139) (lf 819749697698054188) (lf 130304812884139) (lf 130304812884139)) (node (lf 133605092925651) (lf 9002857861673805905932) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982863588) (lf 7748515317645549535288) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10035389081661512728588) (lf 1117015865977405536) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11437512781245968597014) (lf 1135017065582280776) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956933029675210) (lf 8707691946493453205524) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180221) (lf 115461874925636) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537050976269) (lf 954873077803057168) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107765) (lf 122608700391460) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 909830483788398628) (lf 876645) (lf 876645)) (lf 3277077)) (node (node (lf 352291) (lf 1117009263874179096) (lf 352291) (lf 352291)) (node (lf 7181393995) (lf 990907373118521426) (lf 7181393995) (lf 7181393995)) (node (lf 16040943787) (lf 101166478721066) (lf 16040943787) (lf 16040943787)) (lf 3244363))) (node (node (node (lf 1237127) (lf 10939662352) (lf 1237127) (lf 1237127)) (node (lf 368681) (lf 1008900882047959084) (lf 368681) (lf 368681)) (node (lf 51132995624981) (lf 8707773006888699510796) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 9002947957855609290808) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004497941) (lf 85765396856848) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136309) (lf 1135024762163740750) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321749) (lf 8707754996888236507156) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 936857581124190278) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914654638221) (lf 1008923970718318608) (lf 103914654638221) (lf 103914654638221)) (node (lf 1441222253529727008) (lf 1004413778987139114) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1990891) (lf 1062958370958917668) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 127005875314855) (lf 9297933718055750565916) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315480589) (lf 7453151215494289850380) (lf 7315480589) (lf 7315480589)) (node (lf 130307833233580) (lf 129753781469226) (lf 130307833233580) (lf 130307833233580)) (lf 3408215))) (node (node (node (lf 2885787659) (lf 94565516730412) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 7516831796) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206597) (lf 828743699055018004) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315284664) (lf 8707746011679214305340) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237015) (lf 92366493253648) (lf 1237015) (lf 1237015)) (node (lf 136351858475176) (lf 1008923971792142422) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103322218709) (lf 9003001981259928535060) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056439) (lf 1062960569982451786) (lf 2056439) (lf 2056439))) (node (node (lf 778273) (lf 92362466721816) (lf 778273) (lf 778273)) (node (lf 1026930679425286276) (lf 12617244732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 15838576676) (lf 6778560549) (lf 6778560549)) (lf 3326259)) (node (node (lf 10994736873683535806474) (lf 1008892084881047580) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6510223439) (lf 1062926485121433612) (lf 6510223439) (lf 6510223439)) (node (lf 1990771) (lf 7674728338052042227762) (lf 1990771) (lf 1990771)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 1134999473396514856) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712328) (lf 7453313345080875483148) (lf 1712328) (lf 1712328)) (node (lf 112434676557187077582258228) (lf 1062947375842918450) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 774704907278172292) (lf 963886881576763476) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325524299813) (lf 900822187572265018) (lf 64325524299813) (lf 64325524299813)) (node (lf 1794139) (lf 8117369114535909539860) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 1062952873401057340) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 117653515960336) (lf 6107144219) (lf 6107144219)) (node (lf 1126003273486385306) (lf 81370236092436) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12987084341976450695200) (lf 97863514603556) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 134156257230956) (lf 3162371) (lf 3162371))) (node (node (lf 270365) (lf 954863182198259736) (lf 270365) (lf 270365)) (node (lf 57729259987013) (lf 945866978798223434) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 7674737338654227218470) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 10939170832) (lf 4630683653) (lf 4630683653)) (node (lf 129754989961386) (lf 8265042159511796252716) (lf 129754989961386) (lf 129754989961386)) (node (lf 133605361377491) (lf 8117450174931155845132) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982748884) (lf 8707746009480191049784) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5570453523) (lf 85763786211344) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 981894677446475848) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 103364025614356) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719037) (lf 13154189380) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736280084) (lf 1117002666804314128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570810909) (lf 115455096930340) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 1062952873400696868) (lf 942187) (lf 942187)) (lf 3408153)) (node (node (lf 1466531) (lf 136347495825432) (lf 1466531) (lf 1466531)) (node (lf 119860392116362) (lf 852063) (lf 119860392116362) (lf 119860392116362)) (node (lf 9224444023324234301610) (lf 8117414162626811232298) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440975))) (node (node (node (lf 13355835527) (lf 10939383832) (lf 13355835527) (lf 13355835527)) (node (lf 925737) (lf 900819985864507444) (lf 925737) (lf 925737)) (node (lf 64327672045637) (lf 8707800028486463782924) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 120958627840056) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801187861) (lf 954848888546885648) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136281) (lf 1117015860944044110) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321693) (lf 114359142055956) (lf 6510321693) (lf 6510321693)) (node (lf 1056879) (lf 13288407110) (lf 1056879) (lf 1056879))) (node (node (lf 121506572181645) (lf 1135026961187029008) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 1004413779524010034) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 990902974870536228) (lf 1990819) (lf 1990819)) (lf 3260709)) (node (node (lf 1384489) (lf 954848888547082268) (lf 1384489) (lf 1384489)) (node (lf 7315628113) (lf 9002677717688710758412) (lf 7315628113) (lf 7315628113)) (node (lf 1957999) (lf 7674674294856513683506) (lf 1957999) (lf 1957999)) (lf 3440987))) (node (node (node (lf 10403029131) (lf 119859854393396) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 116555749425204) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364932) (lf 936830091722522644) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140754200461496) (lf 111063291478076) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 5838659603) (lf 819749693805658128) (lf 5838659603) (lf 5838659603)) (node (lf 33539064487979) (lf 9298167939321234718810) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520916) (lf 11140382756) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1958111) (lf 129756331606096) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 94561490010136) (lf 188431) (lf 188431)) (node (lf 47834058006599) (lf 909834883244310596) (lf 47834058006599) (lf 47834058006599)) (node (lf 134156258156740) (lf 129749620686884) (lf 134156258156740) (lf 134156258156740)) (lf 3506487)) (node (node (lf 15772000427) (lf 9298113862040845713436) (lf 15772000427) (lf 15772000427)) (node (lf 62127843434569) (lf 747674510937079820) (lf 62127843434569) (lf 62127843434569)) (node (lf 7718199347) (lf 9002893911361545863218) (lf 7718199347) (lf 7718199347)) (lf 3178857)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 4094009357) (lf 94563234906156) (lf 4094009357) (lf 4094009357)) (node (lf 1728595) (lf 8707691942095406694412) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 7674692312553558081592) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 774704907278172292) (lf 1135023667417153620) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 954865383100809274) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357961290) (lf 6936804515414115024916) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658419772) (lf 111063828348996) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550643867) (lf 136347495333904) (lf 12550643867) (lf 12550643867)) (node (lf 4094124077) (lf 891794096455729172) (lf 4094124077) (lf 4094124077)) (node (lf 123709890896033) (lf 882806686598234148) (lf 123709890896033) (lf 123709890896033)) (lf 3285391)) (node (node (lf 6509830169) (lf 109958679560216) (lf 6509830169) (lf 6509830169)) (node (lf 114912455614661) (lf 990902975072010314) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742795) (lf 114360350015526) (lf 7315742795) (lf 7315742795)) (lf 3162439))) (node (node (node (lf 1613957) (lf 10939383824) (lf 1613957) (lf 1613957)) (node (lf 11476983951) (lf 94565516820524) (lf 11476983951) (lf 11476983951)) (node (lf 8929206034056162730178) (lf 7674737324360576057356) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147479) (lf 111063023042616) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 100059182202896) (lf 14161191059) (lf 14161191059)) (node (lf 828762948696850582) (lf 963886874261880910) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057755) (lf 7748515297854340235284) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 8707854102468317904964) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86322065875085) (lf 123151745400848) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021037) (lf 122610311200804) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925349) (lf 945863679390810148) (lf 1925349) (lf 1925349)) (lf 3391773)) (node (node (lf 88255274414894044026257412) (lf 756690506821730332) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6241787979) (lf 16375513183) (lf 6241787979) (lf 6241787979)) (node (lf 8389533805) (lf 882798992432857130) (lf 8389533805) (lf 8389533805)) (lf 3244369))) (node (node (node (lf 13490266247) (lf 89620667285532) (lf 13490266247) (lf 13490266247)) (node (lf 32439284441139) (lf 900822184887795764) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544308438262509879316) (lf 9396092940) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528306077753) (lf 8707854095871248138296) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117108525670547) (lf 1134992876326060048) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279119897) (lf 8265123246295321624660) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389369885) (lf 9002947938064399990804) (lf 8389369885) (lf 8389369885)) (node (lf 1007711) (lf 8117504252211544850506) (lf 1007711) (lf 1007711))) (node (node (lf 8117288054694580748428) (lf 136347495825424) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 1004413779926663224) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 990906273405468708) (lf 7852597349) (lf 7852597349)) (lf 3211559)) (node (node (lf 7046766631) (lf 6863008536317934354460) (lf 7046766631) (lf 7046766631)) (node (lf 6241689613) (lf 846753699786424332) (lf 6241689613) (lf 6241689613)) (node (lf 62129856946281) (lf 9002839868166017318962) (lf 62129856946281) (lf 62129856946281)) (lf 3293533))) (node (node (node (lf 13624270987) (lf 954863187500105782) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834773) (lf 119854284357684) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002017000365523092) (lf 81370840072212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599027) (lf 114361826410556) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 954857684640038928) (lf 12282159239) (lf 12282159239)) (node (lf 11585104750433446281258) (lf 1135043453861691504) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1135028616763703452) (lf 882798990016725028) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067569) (lf 1062963868517335120) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 1116987273641295896) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768226848834) (lf 1004418178778546244) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 7231925408891845099558) (lf 6912794663) (lf 6912794663)) (lf 3506491)) (node (node (lf 12550758539) (lf 92366493351976) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434513) (lf 7453250294686092181516) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 111062620389426) (lf 16443662515) (lf 16443662515)) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3277173) (lf 155653) (lf 155653)) (node (lf 3020251173) (lf 900812291967615016) (lf 3020251173) (lf 3020251173)) (node (lf 6510223377) (lf 9002776796880513089548) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 9002947954557074407474) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 102265521045562) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 138546787516468) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116164807) (lf 6789203541226405904404) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 115461338054716) (lf 16846315707) (lf 16846315707))) (node (node (lf 1261025489527685140) (lf 1116987273641295888) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 138001394393267) (lf 882782499154460684) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 828760191729549348) (lf 778327) (lf 778327)) (node (lf 1056889) (lf 134154512400466) (lf 1056889) (lf 1056889))) (node (node (lf 1826971) (lf 117653515960344) (lf 1826971) (lf 1826971)) (node (lf 1035945575462789314) (lf 1062957271447494724) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 103365233573926) (lf 15503777959) (lf 15503777959)) (lf 3408193))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 94565516607532) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020455122562727954) (lf 103363488743436) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905641205973) (lf 9002857885863061717048) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1171591) (lf 1117012567442522202) (lf 1171591) (lf 1171591)) (node (lf 11437233557518980268054) (lf 954873077803106376) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 121510733373595) (lf 101165002326036) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 8117504248913009967172) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 954865381221548048) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 81370840555540) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397716005126304) (lf 1062950674377408548) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440913)) (node (node (lf 15033704604) (lf 7516831768) (lf 15033704604) (lf 15033704604)) (node (lf 1663051) (lf 14966980688) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 129753513033766) (lf 15906726091) (lf 15906726091)) (lf 3342663))) (node (node (node (lf 2617368583) (lf 119859854393360) (lf 2617368583) (lf 2617368583)) (node (lf 15973302414) (lf 8265123224305089069100) (lf 15973302414) (lf 15973302414)) (node (lf 1744981) (lf 111060070252556) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 8117504242315940200504) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 136347495104528) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 1008923970718318670) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 9002893894868871446548) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131196) (lf 7748542346939895201862) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88521223348365) (lf 116555749425168) (lf 88521223348365) (lf 88521223348365)) (node (lf 138551150198940) (lf 1004423674323501094) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990887) (lf 1098986069003108388) (lf 1990887) (lf 1990887)) (lf 3408159)) (node (node (lf 11342766215) (lf 7822194192156302082076) (lf 11342766215) (lf 11342766215)) (node (lf 5033730061) (lf 6567707499954620760076) (lf 5033730061) (lf 5033730061)) (node (lf 139104127590573) (lf 8117504234619358806058) (lf 139104127590573) (lf 139104127590573)) (lf 3391829))) (node (node (node (lf 13423149190) (lf 92369916395560) (lf 13423149190) (lf 13423149190)) (node (lf 133603213598867) (lf 1135017065582231604) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470319301) (lf 1062926485121990668) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554745) (lf 7674728343549600366652) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 116558232961156) (lf 92364211552272) (lf 116558232961156) (lf 116558232961156)) (node (lf 136901614297257) (lf 1117009263874408532) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766869) (lf 9932963860) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105591) (lf 129755928952906) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 819740897712504856) (lf 270363) (lf 270363)) (node (lf 117111478853765) (lf 909830485197799484) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 990907372917112868) (lf 7315693605) (lf 7315693605)) (lf 3309867)) (node (node (lf 12416524455) (lf 900805692616146972) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929432590) (lf 9395535884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194641) (lf 8117414167024857743410) (lf 7584194641) (lf 7584194641)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 981877085260431400) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192721) (lf 8707664920497642422284) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867061) (lf 129754318340146) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3020136461) (lf 123158389325902) (lf 3020136461) (lf 3020136461)) (node (lf 64325255864357) (lf 8265105215404137693238) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951382) (lf 7453286327881157722132) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 134153036005436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1261038684137005076) (lf 109955995041808) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 846779546229620890) (lf 14966423564) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1827031) (lf 936846584397053988) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 134155183489116) (lf 17249050873) (lf 17249050873))) (node (node (lf 1318945) (lf 136347495333912) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 14966898758) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500509225) (lf 107763280150566) (lf 66527500509225) (lf 66527500509225)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 92369915805712) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 9150404810258172526636) (lf 130303739125901) (lf 130303739125901)) (node (lf 118211795902611) (lf 7453367388276404027404) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982863572) (lf 107764488110136) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1204243) (lf 1135030264486920288) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 954873079682203720) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 9002839851673342902292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067049149) (lf 8117513256112264724548) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129237020685) (lf 963880277192015888) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094009373) (lf 111057050353700) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 936852081955274788) (lf 942181) (lf 942181)) (lf 3293461)) (node (node (lf 417827) (lf 1008926169741606936) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 1004423677276291154) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 8707691958588081111082) (lf 16846250187) (lf 16846250187)) (lf 3342667))) (node (node (node (lf 1368199) (lf 13087146000) (lf 1368199) (lf 1368199)) (node (lf 368657) (lf 9298167914032467279916) (lf 368657) (lf 368657)) (node (lf 64327135158341) (lf 114358605185036) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 115461069619256) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190542357) (lf 837755296490422288) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655849) (lf 1008926169741606990) (lf 3825655849) (lf 3825655849)) (node (lf 68725987057749) (lf 9002902902068126203924) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872510601273245884) (lf 8707800060372300988486) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121506840682637) (lf 117655261069328) (lf 121506840682637) (lf 121506840682637)) (node (lf 565315) (lf 936842187357421610) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1098987168514752548) (lf 1925315) (lf 1925315)) (lf 3178789)) (node (node (lf 12282290311) (lf 819740897712701468) (lf 12282290311) (lf 12282290311)) (node (lf 6241787973) (lf 7674512144379207122956) (lf 6241787973) (lf 6241787973)) (node (lf 138554371817644) (lf 6936804531906789441586) (lf 138554371817644) (lf 138554371817644)) (lf 3424599))) (node (node (node (lf 2885804043) (lf 107213927350316) (lf 2885804043) (lf 2885804043)) (node (lf 1089973376418857106) (lf 963886874261880884) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330671253) (lf 846758097832935444) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315284664) (lf 9002893916859104002108) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910023) (lf 1116985074618007568) (lf 1677910023) (lf 1677910023)) (node (lf 136351858475176) (lf 9298167937122211463254) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890928797) (lf 1062930883168501780) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056431) (lf 115462680232016) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 819747494782369816) (lf 221207) (lf 221207)) (node (lf 8412670170696942895236) (lf 14966816828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 16375513124) (lf 16443613413) (lf 16443613413)) (lf 3424565)) (node (node (lf 90068884532266470469812234) (lf 85769423798300) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7583965263) (lf 1098955282677268492) (lf 7583965263) (lf 7583965263)) (node (lf 7852679251) (lf 107764085456946) (lf 7852679251) (lf 7852679251)) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 4094009381) (lf 819749693805723692) (lf 4094009381) (lf 4094009381)) (node (lf 1835217) (lf 7674674273965792755724) (lf 1835217) (lf 1835217)) (node (lf 112434528969722038816768052) (lf 1098976173398753330) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85771370446980) (lf 981901280086278228) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325524299797) (lf 9298059835337991585850) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 801722104512135188) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 108864805060676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 119852807651344) (lf 6107389979) (lf 6107389979)) (node (lf 1126002723126591642) (lf 747678908379611156) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 106390194929471084095471648) (lf 1062947375842476068) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3187075) (lf 1062970465587101788) (lf 3187075) (lf 3187075))) (node (node (lf 6509830173) (lf 100063074762776) (lf 6509830173) (lf 6509830173)) (node (lf 57729796874311) (lf 1004418179181199434) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487591464) (lf 108862791794726) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 13086654480) (lf 4630814725) (lf 4630814725)) (node (lf 129753983303820) (lf 900814490990870572) (lf 129753983303820) (lf 129753983303820)) (node (lf 120410953375891) (lf 882782499758440460) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 9002893914660080746552) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 92361661284368) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 1008916275210747976) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 9002857866071852417044) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 129755526299716) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280076) (lf 1135017065582231568) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570745373) (lf 778276) (lf 68723570745373) (lf 68723570745373)) (node (lf 942115) (lf 1098981670956531748) (lf 942115) (lf 942115)) (lf 3424537)) (node (node (lf 88255274414894044227608610) (lf 138546787516440) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128656485138570) (lf 1826920) (lf 128656485138570) (lf 128656485138570)) (node (lf 1941613) (lf 8707709972986590625834) (lf 1941613) (lf 1941613)) (lf 3457359))) (node (node (node (lf 11208417415) (lf 119859854393368) (lf 11208417415) (lf 11208417415)) (node (lf 925713) (lf 954863182198259764) (lf 925713) (lf 925713)) (node (lf 51132995510293) (lf 9002947933666353479692) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 12348883000) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83417800140907063963435012) (lf 1008892084880637968) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639465) (lf 1135030259721961550) (lf 3825639465) (lf 3825639465)) (node (lf 8389369941) (lf 8117504222524730900500) (lf 8389369941) (lf 8389369941)) (node (lf 1056863) (lf 129755660517446) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730837) (lf 123152819290128) (lf 121508719730837) (lf 121508719730837)) (node (lf 1614019) (lf 11946156082) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1062960569982205988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861)) (node (node (lf 2751782949) (lf 1008892084880834588) (lf 2751782949) (lf 2751782949)) (node (lf 6241787917) (lf 765688905285795852) (lf 6241787917) (lf 6241787917)) (node (lf 7584211023) (lf 101167015591986) (lf 7584211023) (lf 7584211023)) (lf 3473755))) (node (node (node (lf 11476770955) (lf 123158389325876) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579221) (lf 1135023662652096564) (lf 31339638579221) (lf 31339638579221)) (node (lf 990909030104334484) (lf 945837291111481364) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615707) (lf 8117477222917199183932) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 837764092583575568) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 1135026961187209306) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927827197329564) (lf 91266444738596) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153058960071049438) (lf 134154378182736) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 778263) (lf 819749693805658136) (lf 778263) (lf 778263)) (node (lf 56630151028807) (lf 1004413780731969604) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986815079) (lf 134148204068900) (lf 7986815079) (lf 7986815079)) (lf 3359035)) (node (node (lf 102815948431499) (lf 1008892085954936860) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523123217) (lf 8707610877302113878028) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 108863597101106) (lf 16577896691) (lf 16577896691)) (lf 3211625)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 7315365933) (lf 954857684640104492) (lf 7315365933) (lf 7315365933)) (node (lf 50033618231379) (lf 9002839847275296391180) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320661) (lf 103366441533496) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 94568470126724) (lf 1008923977362178134) (lf 94568470126724) (lf 94568470126724)) (node (lf 93091568025198314593222676) (lf 9298113878533520130106) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608357357961242) (lf 7231952420594004721684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 8117477227315245695044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 138546787024912) (lf 14698127515) (lf 14698127515)) (node (lf 4094124061) (lf 909808494965243924) (lf 4094124061) (lf 4094124061)) (node (lf 141302345474209) (lf 909828284765110308) (lf 141302345474209) (lf 141302345474209)) (lf 3318163)) (node (node (lf 270353) (lf 1117002666804314136) (lf 270353) (lf 270353)) (node (lf 13490512069) (lf 1004423676739420234) (lf 13490512069) (lf 13490512069)) (node (lf 7315742763) (lf 936839988938145830) (lf 7315742763) (lf 7315742763)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 116559171977232) (lf 10000375941) (lf 10000375941)) (node (lf 16040419495) (lf 954857686519414828) (lf 16040419495) (lf 16040419495)) (node (lf 8043744303020015894674) (lf 108861046964236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 8117477220718175928376) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 109955994812432) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277862) (lf 1008922871206674510) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555816989) (lf 107762072190996) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527037) (lf 9003002007648207601732) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386186389) (lf 7516831760) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 1004410480183771174) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990885) (lf 13153894436) (lf 1990885) (lf 1990885)) (lf 3440925)) (node (node (lf 1368103) (lf 9297915703657241051164) (lf 1368103) (lf 1368103)) (node (lf 7315529803) (lf 16376389748) (lf 7315529803) (lf 7315529803)) (node (lf 7584194605) (lf 7674737340853250474026) (lf 7584194605) (lf 7584194605)) (lf 3162451))) (node (node (node (lf 13490266245) (lf 954852741669879836) (lf 13490266245) (lf 13490266245)) (node (lf 92487031301390908245950482) (lf 1008908577555300404) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509764628) (lf 129751768203276) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13872528070710259515448) (lf 9003002001051137835064) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117108525670533) (lf 774711497837576208) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825541145) (lf 981901274516242516) (lf 3825541145) (lf 3825541145)) (node (lf 105181121531399715726983196) (lf 115458653700116) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 974959) (lf 936859780147445834) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939732) (lf 138546787516432) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 12348809272) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 114356189265956) (lf 7047258181) (lf 7047258181)) (lf 3309863)) (node (node (lf 3825541157) (lf 7822257242551085383708) (lf 3825541157) (lf 3825541157)) (node (lf 7315431437) (lf 882782497342259212) (lf 7315431437) (lf 7315431437)) (node (lf 7584211049) (lf 7231970451485188653106) (lf 7584211049) (lf 7584211049)) (lf 3318163))) (node (node (node (lf 11476885643) (lf 1008913531129298998) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299827) (lf 1135026961187029044) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269653250196) (lf 1062930883167944724) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980599019) (lf 8117504244514963456060) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 963864884028997648) (lf 14429642887) (lf 14429642887)) (node (lf 11585104750433446281242) (lf 666609717040283660) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1135030266232471708) (lf 936842186350477348) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067553) (lf 1098992666073170000) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 100059182432280) (lf 1319055) (lf 1319055)) (node (lf 98531217821732469624815622) (lf 13154115652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 7305712385186817523750) (lf 16040911047) (lf 16040911047)) (lf 3522875)) (node (node (lf 15772115115) (lf 819747498674798632) (lf 15772115115) (lf 15772115115)) (node (lf 6510223433) (lf 7674611223571009454092) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 114361155321906) (lf 16577880275) (lf 16577880275)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3309941) (lf 286725) (lf 286725)) (node (lf 3020251149) (lf 1008898681950814248) (lf 3020251149) (lf 3020251149)) (node (lf 7583965201) (lf 6936777489418304241676) (lf 7583965201) (lf 7583965201)) (node (lf 9224480056519836713138) (lf 115460666966066) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946263563) (lf 116559171977294) (lf 1946263563) (lf 1946263563)) (node (lf 33538930286613) (lf 900819988549009462) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 6936777493816350752788) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 120958896275516) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598996) (lf 1135001672419213328) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399583387) (lf 909804096918732812) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 846774590507466788) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 9003002015344788996178) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237135) (lf 119852807651352) (lf 1237135) (lf 1237135)) (node (lf 963880284776317062) (lf 1062972120760156228) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1108016365720617126) (lf 7305793449980110340134) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440961))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 1135001672419278892) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222074355730) (lf 8117414146134136815628) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664461525) (lf 7453367412465659838520) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1140973581) (lf 1135026965952036954) (lf 1140973581) (lf 1140973581)) (node (lf 11437512781245968695334) (lf 1008916274136858696) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 138003407855819) (lf 8117396136133673811988) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 936856481612562500) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698373275) (lf 1135009369000722448) (lf 14698373275) (lf 14698373275)) (node (lf 4094074925) (lf 1062930883168428052) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564843680) (lf 1098979471933243428) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3457297)) (node (node (lf 303139) (lf 136347495546904) (lf 303139) (lf 303139)) (node (lf 6107553867) (lf 14093639762) (lf 6107553867) (lf 6107553867)) (node (lf 15906726059) (lf 134151559610406) (lf 15906726059) (lf 15906726059)) (lf 3490121))) (node (node (node (lf 4765048839) (lf 123156241842192) (lf 4765048839) (lf 4765048839)) (node (lf 15973269646) (lf 981879284283686956) (lf 15973269646) (lf 15973269646)) (node (lf 51132995625029) (lf 8117477196528920117260) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 936849884542795832) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 138546786795536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 117655261069390) (lf 3825655861) (lf 3825655861)) (node (lf 6241869853) (lf 7674737328758622568468) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345000124) (lf 111063962566726) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638229) (lf 1117009263874179088) (lf 103914654638229) (lf 103914654638229)) (node (lf 138551150084252) (lf 882798991828877354) (lf 138551150084252) (lf 138551150084252)) (node (lf 1892547) (lf 936857579513495588) (lf 1892547) (lf 1892547)) (lf 3440927)) (node (node (lf 15503532199) (lf 8264916049926136627228) (lf 15503532199) (lf 15503532199)) (node (lf 7315628107) (lf 6789068428839538032652) (lf 7315628107) (lf 7315628107)) (node (lf 138554371817700) (lf 936842187961401386) (lf 138554371817700) (lf 138554371817700)) (lf 3424597))) (node (node (node (lf 13423149188) (lf 981879287706239020) (lf 13423149188) (lf 13423149188)) (node (lf 837769598262853778) (lf 119852807864372) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 117112149942421) (lf 9003074034455920082956) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956283577) (lf 107764756545596) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 954848892909928580) (lf 954855485616750608) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416630952) (lf 1135023662652325972) (lf 12416630952) (lf 12416630952)) (node (lf 121510733455517) (lf 129752305074196) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105583) (lf 134153975529546) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 85769423388696) (lf 270359) (lf 270359)) (node (lf 1026937276696404162) (lf 1004413780195098684) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564549) (lf 14764703780) (lf 7852564549) (lf 7852564549)) (lf 3211569)) (node (node (lf 12349415590) (lf 900805694897848348) (lf 12349415590) (lf 12349415590)) (node (lf 1712209) (lf 990868890009763852) (lf 1712209) (lf 1712209)) (node (lf 7584161873) (lf 8707709977384637136946) (lf 7584161873) (lf 7584161873)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 1008898683024703528) (lf 59926403964965) (lf 59926403964965)) (node (lf 101553901350691461298454544) (lf 6936804511016068513804) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 66528305913909) (lf 134152364916786) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 95118293049483) (lf 10939662414) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864341) (lf 8265123229802647207990) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553853078) (lf 7674647256766074994708) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 8707854098070271393852) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 5234917392) (lf 1269787) (lf 1269787)) (node (lf 1126003273486450858) (lf 990868890211549196) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1843297) (lf 11945787428) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 15838576744) (lf 17249050849) (lf 17249050849))) (node (node (lf 2214830105) (lf 138546787024920) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 1004423676470984774) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820840) (lf 882796793409601574) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 94568939094032) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884109) (lf 837764096207568940) (lf 130304812884109) (lf 130304812884109)) (node (lf 120410819158163) (lf 7674728317161321299980) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117027414004498644) (lf 8117450199120411656248) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3422724115) (lf 138549404860528) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 963880278936961096) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 7231970434992514236436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719085) (lf 9002956971651933814852) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85835946946058649289785356) (lf 981894675969933328) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107757) (lf 122609103093796) (lf 8389107757) (lf 8389107757)) (node (lf 876647) (lf 12616957988) (lf 876647) (lf 876647)) (lf 3326229)) (node (node (lf 1368227) (lf 123152819290136) (lf 1368227) (lf 1368227)) (node (lf 129207314768011) (lf 14764728412) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250155) (lf 7674692304856976687146) (lf 16846250155) (lf 16846250155)) (lf 3359055))) (node (node (node (lf 1630343) (lf 138549404860432) (lf 1630343) (lf 1630343)) (node (lf 925741) (lf 1116987273641852972) (lf 925741) (lf 925741)) (node (lf 46734814781461) (lf 8117504218126684389388) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 8117513249515194957880) (lf 16577781975) (lf 16577781975))) (node (node (lf 29138736029701) (lf 900805692213133328) (lf 29138736029701) (lf 29138736029701)) (node (lf 3825655833) (lf 119854284357710) (lf 3825655833) (lf 3825655833)) (node (lf 53332555767837) (lf 111060607123476) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 115462009143366) (lf 1056891) (lf 1056891))) (node (node (lf 121508719763613) (lf 1008926169741606928) (lf 121508719763613) (lf 121508719763613)) (node (lf 581699) (lf 11409285162) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 945866977925742628) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 15503646887) (lf 837755296490618908) (lf 15503646887) (lf 15503646887)) (node (lf 7315529797) (lf 81373255860236) (lf 7315529797) (lf 7315529797)) (node (lf 1135037413930598572) (lf 7231952437086679138354) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3359067))) (node (node (node (lf 5033517067) (lf 13086867508) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273685835922) (lf 981901273039798324) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206549) (lf 882786895388770324) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905708437688) (lf 108864268189756) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3691192343) (lf 1134999473395925008) (lf 3691192343) (lf 3691192343)) (node (lf 16644513960) (lf 1008926170815397978) (lf 16644513960) (lf 16644513960)) (node (lf 139103322218653) (lf 1098959680724336660) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056415) (lf 120960238452816) (lf 2056415) (lf 2056415))) (node (node (lf 221199) (lf 92366493253656) (lf 221199) (lf 221199)) (node (lf 1026937276495052932) (lf 990895278490615868) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 1062970465587003428) (lf 15906676933) (lf 15906676933)) (lf 3359031)) (node (node (lf 12550774955) (lf 954848890426392604) (lf 12550774955) (lf 12550774955)) (node (lf 5436465169) (lf 7231871351402665394188) (lf 5436465169) (lf 5436465169)) (node (lf 7852679219) (lf 882803390479368242) (lf 7852679219) (lf 7852679219)) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 3020201997) (lf 837764092583641132) (lf 3020201997) (lf 3020201997)) (node (lf 15034097864) (lf 101164465455116) (lf 15034097864) (lf 15034097864)) (node (lf 112434676543674628493180980) (lf 9003074055346641010738) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 94567463469188) (lf 116561319690324) (lf 94567463469188) (lf 94567463469188)) (node (lf 64324987297813) (lf 1008908577555464250) (lf 64324987297813) (lf 64324987297813)) (node (lf 67626206978123) (lf 8707664924895688933396) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329235005) (lf 891820485338775620) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 123151745187856) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 828743701672427540) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450596896) (lf 1098976173398310948) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3219847) (lf 1099008059235991656) (lf 3219847) (lf 3219847))) (node (node (lf 2214797329) (lf 1116992771199516696) (lf 2214797329) (lf 2214797329)) (node (lf 57729796874309) (lf 13556768842) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205353373736) (lf 7674755353052736733222) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3293509))) (node (node (node (lf 1155205) (lf 100066497314832) (lf 1155205) (lf 1155205)) (node (lf 1062952877763674252) (lf 963864884029276204) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605092909203) (lf 8707745985290935238668) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147507) (lf 108863999754296) (lf 8121147507) (lf 8121147507))) (node (node (lf 10403094675) (lf 94560952975376) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 1117002666804641864) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817045) (lf 7453367392674450538516) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224653501) (lf 134153572876356) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663780156267462668) (lf 116553870327824) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 95509714816837451367415836) (lf 1826852) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 106994141370981130044981282) (lf 909834881834975268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490073)) (node (node (lf 88255274378863047984037892) (lf 1135043453861691416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173196812426) (lf 15838576735) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584194667) (lf 7674728333653995716650) (lf 7584194667) (lf 7584194667)) (lf 3490127))) (node (node (node (lf 13355901063) (lf 123158389325848) (lf 13355901063) (lf 13355901063)) (node (lf 1369155862324903952) (lf 100063074762804) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 64327672045589) (lf 115458116829196) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 129754720993336) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840614172431630340) (lf 85769423388688) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 138546787516494) (lf 3825639449) (lf 3825639449)) (node (lf 6241820701) (lf 936830093333495828) (lf 6241820701) (lf 6241820701)) (node (lf 1007735) (lf 134153707094086) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730829) (lf 1117015860944044048) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 14966734898) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1098989367538040868) (lf 1876069) (lf 1876069)) (lf 3326245)) (node (node (lf 57727112241189) (lf 85769423585308) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315529741) (lf 801717702841630732) (lf 7315529741) (lf 7315529741)) (node (lf 1958123) (lf 828760194950823986) (lf 1958123) (lf 1958123)) (lf 3490139))) (node (node (node (lf 13624254603) (lf 138551552344116) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864371) (lf 117655261069364) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364884) (lf 9932406804) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615675) (lf 8707773033276978577468) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 900814488306286608) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949035) (lf 1117015860944175200) (lf 67623924949035) (lf 67623924949035)) (node (lf 9298167940976811344028) (lf 828755793682972708) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105473) (lf 8707854109065387671632) (lf 2105473) (lf 2105473))) (node (node (lf 10551960966120767406094) (lf 954857684640038936) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 43435608825863) (lf 936856481008582724) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274567) (lf 1099008059235991588) (lf 7047274567) (lf 7047274567)) (lf 3391803)) (node (node (lf 129205167038635) (lf 774711502401011752) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192783) (lf 6789167508031340363788) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 8707755013380910923826) (lf 16846332147) (lf 16846332147)) (lf 3228009)))) (node (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 7315234829) (lf 963864884029063212) (lf 7315234829) (lf 7315234829)) (node (lf 102158438020456222141603906) (lf 7231970430594467725324) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664576213) (lf 8117414170323392626744) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171471) (lf 117658683834454) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 1008908578629353530) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 7453313349478921994260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 909834883848290372) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 900819985864507408) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 945837291984273428) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564942032) (lf 936849882931986468) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326211)) (node (node (lf 6509830161) (lf 117653516173336) (lf 6509830161) (lf 6509830161)) (node (lf 14027399367) (lf 1062960569982378058) (lf 14027399367) (lf 14027399367)) (node (lf 7181262891) (lf 8707800042780114944038) (lf 7181262891) (lf 7181262891)) (lf 3227975))) (node (node (node (lf 13221601413) (lf 116561319460880) (lf 13221601413) (lf 13221601413)) (node (lf 16040419471) (lf 9150539918246993887276) (lf 16040419471) (lf 16040419471)) (node (lf 8929188018558074372242) (lf 891789699013197836) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896951) (lf 8707773031077955321912) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161207443) (lf 116553869885456) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685277846) (lf 116555749425230) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6241869909) (lf 8117450179329202356244) (lf 6241869909) (lf 6241869909)) (node (lf 139104664395965) (lf 1062957271447568452) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572230805) (lf 138546787237904) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100905906333) (lf 1004413778718703654) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876163) (lf 990899676335603748) (lf 1876163) (lf 1876163)) (lf 3490077)) (node (node (lf 10847144912192706764834) (lf 774704901304713244) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5436432397) (lf 1062970465587028060) (lf 5436432397) (lf 5436432397)) (node (lf 8389500973) (lf 108863060230186) (lf 8389500973) (lf 8389500973)) (lf 3195219))) (node (node (node (lf 11275387012) (lf 954870333855924252) (lf 11275387012) (lf 11275387012)) (node (lf 92487031319405306755432466) (lf 102262098051124) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330785989) (lf 134149814779916) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872496543863466164280) (lf 1062950674377801784) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85771907383428) (lf 92362466721808) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639529) (lf 9298140914424935563348) (lf 8120639529) (lf 8120639529)) (node (lf 123709890978005) (lf 8117513229723985657876) (lf 123709890978005) (lf 123709890978005)) (node (lf 974943) (lf 8707800062571324244042) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939724) (lf 1135043453861691408) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5704851525) (lf 14966784056) (lf 5704851525) (lf 5704851525)) (node (lf 7047258149) (lf 1062963868517138468) (lf 7047258149) (lf 7047258149)) (lf 3162411)) (node (node (lf 7046766629) (lf 8264979100320919928860) (lf 7046766629) (lf 7046766629)) (node (lf 7315628045) (lf 891789696731217932) (lf 7315628045) (lf 7315628045)) (node (lf 70926084186217) (lf 7453331380370105925682) (lf 70926084186217) (lf 70926084186217)) (lf 3375457))) (node (node (node (lf 13624369291) (lf 100066497790006) (lf 13624369291) (lf 13624369291)) (node (lf 29140480991253) (lf 123152819290164) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 1098959680723779604) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 936852083566051388) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 981879282806915088) (lf 14429905047) (lf 14429905047)) (node (lf 11585104750433446215706) (lf 122604942032908) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1826911) (lf 11408850980) (lf 1826911) (lf 1826911)) (node (lf 1056893) (lf 9003074071839315427408) (lf 1056893) (lf 1056893))) (node (node (lf 1826977) (lf 109955995041816) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 14966882372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 101166210285606) (lf 16040911015) (lf 16040911015)) (lf 3277117)) (node (node (lf 15771984011) (lf 9150404808059149271080) (lf 15771984011) (lf 15771984011)) (node (lf 7583965257) (lf 8117333081340843999244) (lf 7583965257) (lf 7583965257)) (node (lf 16577880243) (lf 8117504239017405317170) (lf 16577880243) (lf 16577880243)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p26784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fec3a787170fea3de4716803b0eb23e4c72c80431a423e747bc8e2d0ade395c60b8225036e329401881a70aae06e43a787170ece095a3acc56f1cae086404b856f1cae3e4c72c85570a7e3e3c11484451c3a0da434a85e3071e3d820dbc0430a8214fc7c98e591a423e747bc8e2d0076009c056856f1cae069c2ab8b5f017237542f78fb1036e1d343a787150e2e1da43b3825f05e2205c7da8dab0eb235fc11d82571e46305c0a280948eb33e4c72c80431a423e742a0853f1ef238b401d80270172375405681a70bde155c2b78e571f6206dc3a68715017639347d48759088a15e40e080471f65095e01d85e304ae02a403083a11c853ed669081a71f26396402185410a7e3e747bc8e2d0076009c05c8dd50bde02b42ab856f1cae3ec40db874d0e2a02ec7268fa90fda11141a9859d0a6e15dc7d9ce37073a0da240bc5410a76080c1078816836f069c7d78c17036a080c11181b71c393ec60ef8d209f5f069c016822503753ea61a9874d0ea61c5438d87bd100a109430b8f9b09261a3c3498e1d1ca611b40aa84fa9f3b150429f8297050232946ea80390172009a7bccf931cb214fc29d8fa90e9a1c543de8f9d006e00e460b8ca5078a0f6c22c8e3b1ca63de41db4f9d9f521d5438e87971a4200d41a680431f2639642ab85410a7e14e40138f9d194a11647c2c361071e0e4c7c24fad982e3eae1e28e3a9f3b02b43aa871d0f2e1d3438a87bd069a3e4c72c8557017202ec6ea8e4d0bde1134211836108fe3e727d4cd21006a069c2ab81df03713e9e0d38293041606ea7cec53f0a720e3c1c9838b1c6d205e1008daa836f05440494043836e3e7470e85410a762d7c690802d182e010c6d582291f4a0802021c1b71a4201346bf81d71f3e395c0d4804f1c6e15dc021881700053e7e2b78d21006a38b27cec1b7009a35fc0d48f931cb2155c69081d7006a0a4c716856f1cae3e7411181b4836f3e7c0db8d209f4b012c024800d1f420c1c0c54fa390121fea7d0c14b012506de0268d7f035200647c98e590aae150429e81d7036e06e414982811c3a37541368301040a36aa7cfcd211f3b013c71b8577009a35fc3a687150eb2010c0d481d703813e6e1498f978d2a185a7c9c56d1cae3e4c2b88e2d0ada3e5c72b4f9983be3c9a7cbc3c307ba3e5671d8077182d3e4e2b88e2d0a7e14ec1e183b51c753e467c8845708a2394c2508e4c9f231f044028f790c2e1a4c7294f8f852e00c40d3820304523df470e87530d2a1c6c40286169f1b39540d385570a8214fc29e8b5f1efa3c9c0dd8ca503ae0a4c02080b91afe09b41358e1d009a0adc18180270146062c0a380de9f17194c07f82be9f13393425084409f0f104c7214f85871238da7c1c53d003e00742b88e591a4200b40dd828104da37527bbc20f044a36ac03a8c1681db34840768ca50ade395c010800f06d211b41e38e5281db15bc72b859b06a215c472c855700d2003c0d3835500620a5c7c18c1700ea36ac1b4820f088a3df43a687530e2a1c6c389875f0e5620140f683c71ca6117c7bb8e4d022217b405886170d2a03b27c1c56f0796395a3d4c7a9102a1d32399c017001e0182390c5510a7a0dba076c0d901ae002c0c780ed026a1cec390873302153e06301868b04d93dfe22880b101b13df62b4829703753dee32980ff09193de624984a11c9a0d4c2f680b108493dde0d3844508d6117c72c8e4d052e02c40dd8f7581b23dce3a987fd0e553dc601681a7025a394c2358e59052e06ec3a687150ebe07aa3a2c1770fa220743a24f6f807e0daa7b6c10b0cc23dae39b87e910213da60be817b048e1bc416040e98cfe12ba071c0e90022038a033c07501250196033800d00c9149e28485269ecb0d647b24f679e46037a7b2c5b101020ed2298c5310b253d8e344830e9ec317047afc52f0b213c8e05b80b50315000e10480028d9b04ec0a2808f031602d479146cb8d961b8c3664f23835e0254013813b028a3c8a79fc1b31e7d1e8e3ee87a29ebb20543d4479b8e2a1e6a003c007000215e40e04f5586aa3d527adc8150ebd000e00380030b3a07aa7acc71b0f813d5e38b87f48f3b1c5c3ce48178ec207023adc8170eb53d562b8847106dd1d863ad88170ec13d4e40a87588ec720243b14f518fca1c9e3ff87268ba303e407e80268b9b174429d85cc9e9f03ec07b80269e9b19fc08e84ae9e9701640e84f498eea209c40c4f47817209aa7a2c6e70c6707c4122462d8c6614f43164f4385b20b1c16b89969807086410b820518053d066b5821f17c9397e2f385e51cbd3cfe05c85fb04d53cf60bd818102bd3cee79d8e2f078a38f279dc3c907b6389a79cc3dd1cc53cde0be818302bd3cce7998c2907b63a3a799c3dd07b2309a798c2ad05d13c9e0d381b69bb7376c7998f3084e33c9c79b8271050a343279bcde104e634b2603cc0717b60a046154f339e6634d41398de89e6b1b8c0fa83129bb7376c1448271050a345a799c277051a341a798cf311bb7376c13e82931a09376e69382791bb53cc668c8dcd05023892749c5e50bce3a4a797cf291e562ad4796c40512613cae1fe840107d224ea794c3ff08060fb45534f279ba6347c13c8e1a9e4b1ba40288f2380aa062a790c6e90dc6049c2574f1f807e0dba78ec03d01cd3c6e78d8c5d07b63c2a78dc3dd07b2316278cc1a10695) (ReplayFast.packedGroup 6 0x3f6e0d88fda9faf0d6c7eb4f958b0a3e527dac59f1f693e461ac8f909f3f18147cf4f7986b23de27d7c5651f5d205e0d188168e2f013c38b4f8183663e027c7c3591f1d0df61a7837c8e4300fc390476786aa1d9a7b7c3551edd3d362748f4c86db0d541b6436b86aa0daa255c50b09550da61aa836886df0d541b7436786aa0d9a1d9c35907650ec61ac83b09e8f06cc7a3443b86b610ea0e8c1af03a108060d8820084cf06cc133426b836609aa221c35b088510f61ad843c87170d5c1c544918a1a1242247c50d091d1236286848c9e8b028c7a2426f836609ba134c1b304d109b60d9826c871b0d5c1c6438986ae0e221c2c35707090e1e1ab8386876b0d641da43b786b20eda220c35b0881122628684888917143424545238a12148a259c50b096512be28584ae895b142c25644b18a1612c2290c5090a41147e284851e8a4b14242924fef86ae3fba2c1c35b0b053f160d88fc49ef714347bd475983661d627aac0411ea9401601b805ea007041c800c7e30e6b203c39a4fff8176039a7fec241014a017a7fdc03306c13fe62a2862a8ee3203c3b84ff783de0c32403c61506c21e5c40340d7815e035a7fac72d100d3fce2b7836e9fe304940744fef80b216141c64fed814a028c0134361869a0d827f5c5010e16144a7f4c4eb0a453cd60918f349fcf3f9c228844d19793f9e66e84591d5510fe1ad843e9d5b114475647418f1e1d027f2c1150cf2107424e4d3b8d020c3a63acc751a7631bc2258d3e8a2f140428b4fe39d66339422a8f089fc31f8c406c80f10193ec616f82e105a225b2783c04d0072017a75ecceb1d7a113c78349ff8dca1bac36140d7869a00cc06b8fb106c110fe302843e932f27fc4cb4fdf8232023c0ac4fdd8a1a193c1c0848e887f031421f4fdb86b216c42aa4fd9809a017a4ffc2dd059e27fa4cbc997059a25c27ebc0bb08813f5600a801b00bd3f4e00c805e9fa3358c2238d3c9f9f01340e845838a16143421d457f8b0615fc37a4fcd83de0c3a12ec1ad04b935961ad80bb087d31e6340831098eb359463a844718f1359622a844f1ac93f2e1ad843e9f931a041894fc78236057a7e2c5b1010208027e1c4ef08313f0637c860d0d393efe2ae85929f7b090c7ddc5d90bae15520f6c1ab00d607b27a1cf431f7630cc1e18c629f773d0c7dd83c1186d3eee1e38f439896311c1ec8c2c94b30f541e883bf1d3926367a1898d059e0b8452c498d9e862634168897c9f731bac37186709f6f17dc2fd83149d770f241e28eba9f6b06ac03781ec8f2f1f743cb472d8fba1cb23e0c569034e1f043de87fd102a1d4c40181b905c618527d9c56d0d7a18aa7d8c7990e5f1e043974f4b8b0a3d2a7d6c6ff06951b3604786cd00a2009a7d4cf5b0e99293604e870d0de90926124807b07691da640a87688b7b16f42dd8a4c9d873ea42b485651d853ea66a185611a893e9e2aa861b0b8d3e7e06284429f3b0d5c029838c9f2b0ab47a54f939d460f746264f9180ee0eca39dc81d0e75027633e867b0aa9026604c800f01393e3e03b83b49e9706bc7a54f8d9f1a3aa47c18e989f1b3e341e283c318a53e3676f83dd18813e2633f84e90d913e16089849e9f070f2c1e18c2e9ef301dc1db4f7789d20cfc3654f718b4a172a7b0c78b0fcf1fa43f34b5f8cf2045417e48178a1213b429147fb8a161a2c37a476780820daa3afc6230d8d1d6630280c504d5058e2fa85550c8a18ba0b0c16102f2058a06cc28308b202bc06c47158abe06e21bec57b008e0df2021c0431ca919ce1498223037519be01e80de8a6b00f412bc15101bd06de33986e50cdd03b63e488270e61010e7c98e590086095c2f78dd50a6a38b42b78d211cae3ddc0768e3b00ee305c0168f8d0e9a1c543af81b681db010c29a8e2d0ade03b472b4535808614d43ac8e528a6b095c29a8e3b1f2639642f68e4d094214fc29d83b08e3b1e6c3c845359f26396412b85ef1baa14d4299804300d2007400785570a8214f41e28c1700ea36ac1e18e571f3e34843b387f51c3a3e9c3a687150ebe1c723fac157045e02723b3c203041602740ab8e1c8e3b07b4178826c84af010c12b8e570ade38b43ac8e530e3a36ac03a80811f591d661ed83c11f291c762ab82571cae3e7c690871b0eaa1c743cb856f1c5a0d34021801d002e3e4c72c853f0a721d9c71d87591f091d9e2ab82571cae3e7c690871b0e9a1c543f6856f1c5a0d340d38043002e003c1dc859f1c8614dc2bb8e37073e01823acc53f0a7a11142268f888e571b042e6471b83be0814793425784ae348238bc53f0a720e7c1c442578b6a010c7c9857304ae03b607683a1077a390a12bc5b51f2615cc0218f771cb2155c71d8077182e00b40db875f0e2a1d347c68faf050237520dbc0431c7601dc60b802d010236ac2ce85b51f2615cc7bb81a700d2003c72c85570a7e07b41788f830ea61c6c39583d707be390c72983a106d2111422f846d1c9a329405882971ee20362021cf931cb2010c2a0853f1a423e747bc8e2d0076009c12b81df036d095e2f685ef1c9a03146ea41b79a4206dc65280311f2639640218f9d034e155c0dc874d0e2a1d7c3a9871b1ef238b42b78e5704ae36ac2ce820f0e2e38ec38cc06f03d51c5e2ab853f0a763e441db42579a4206dc65280311f2639640218f9d034e155c0dc87510e32)) (q (ReplayFast.packedGroup 6 0x19dc3f64a5b86560c7c52d510d863e03d4320825b058e0aa47d6876f0f0540d681a8f26a21706c40d78242a21310dc248505b8c06416a153c63d04b60b2c15351078cee1a7a882cca11c960a5c68f4633804e3fb431951038112064409a51018c3e189c7dd50ff848a091c0f981c70aa943f62d385c6a1f7060425950f9824e1a2c25750f78e2219b287ac19b08124002879c4ed21e31c447d050ef8cee0bf2876c33b1f9143ae38884130a4d3c963738f25048d43a60cf84090a2d439e32080f505554396078863b090140861929020a1af174424745bda1ae16f452550e385a6433a870ca2b21bf0b4c077863d05552fa610f821917d1437610f821917b1436e60d82171a4943666b9821718c9435e2de85bf15f13d067a090d58432085c62e50d381fe1242868c63b0cb9433e07790c49dd3045c0ac40c39e861ffc74e83dd1dd102fe06180bf031543365008a13208a26ea865cee518ba0f1475a50c98852122278dcf1b1d61431e1d09078a18b1c0c81cc19b207143060cc90c0a187068c2768520a1830cac37f82d7069542fe08d8312a12303d484850bd828e3c8a85dd09b1bb51dde3bb8784a0c70cf483150b78cf240724abd0b712ae100c4ad50b9823631e285bc405080e2bda85ac5fb0c5d419e27781a31f8d408e08d906682ef03d432081770ee60aa20e6c0a5039a091a790c6e31e411d0e01b80928e7b10a424640a78222064439e812f014e408c3a150a7a14e048413350b38ada18aa858c241030e0b0a853c759214e09a2857c0cb031e04ca856c6750d3d42ae08587370ee542a639e8138a14f180c25750a580720182851c24103f63d3a850cebb00c1427e1308feca13b096c17e509b8172099a7c1c0ff091d1bf637e8f82a133091c0e281cd05d5425e7f68246a12b0d6c1ac84aca12717ec7d950918c820aa2847c01901bd1ee63a387b8a11b1d0409a5021822219dc8108134a1171d0434e5089807a024a843c1c3048609043789042a10b070c1239043830e0b02790c12720863c82841c4291ef5420601f8ff2a0ff00e475d8026a0fb3a3465984591ccd41ee75d805ea0f300ec1b450778172039283ac53b20e7152c31750718fa21f82837c73f0f1541b681a8360a0d705f429350698dda409a3e4c7c90fbe145a7d8c70f1f61419e0f78fc885ff044417f4119822e046401342ff864a0bfa832c0ef02151ec63e887b0a0c7046c7e45061822e036c0ae50018a2e4004086505f8dca1bac364505d8c961bd282dc5ff0de941662c990579eae1d3a82ac0ef0555414e3738246a093046c82450518cfe138436447fb8ca61fea827c1c30485144639387e50a2141361168098a09707bc37186e70626060c813504983de409c823c6ed0625411608882ff8cee0bfa821c759062141060d0870b0a2d40fe34f903d8fe21e12370c7b70dc140ee0cf90398a2e400408550378482091c2eb8200a06b1d5c3cc50338cf20e9c24f503183e616ca817c34b1f4a042a541cf4f0581246e48d8a82a05b1a2c259502b807a0252814c685023e099418a502783de0912812c1fb0481246e12a891aa01b16ec37d84db022619d41d3869f201a127a39ec73d20471cd408350218d3e1d063a0882297fb08945fe501f822a19e417f501d822a127a7c1cf830a29406e2b78366a03303c408550178346149a80ac11d0961404e2ea83e2a02316141c5500f8cea127a806c7a71041402e0668132a0131bc42474fe985fe07a41224fe58f161f9c28b4fb189de3e827d3cf610a293e9639b878a9f43068c2914f9b883a12727c2cf590f293e0e34f87f10fc13df625a85229d770124025818a932f05dc3704829802e017a403c567100d209e0518240904b0314302826c903b003400c80e68d431fc435046cd807a1b3240dc56d1f4d205600b8fa48f830a343e0424986b20922407c5691f3520262848fe8900b140c7f247ff87963aea3fecfb1132d1c662cf87188fd3140c7c247dd80623df238ac1a70e291f5e1de8f828f1f00dc7d040d9806603623afc70d0ebd1c6e2af871a83d706ac0f543ad86a20eb228ac5010a290dee1a7837a837f06a40df41c1835207020dcc1a7037106d60d381b48377069c0dd425f835a097a211c35308450dfe1a7837e883f0d4c20f442786a6109a210c3530841127e281849e87c7141c1f1449b8a06126a3a3c78f0e8d1e363c7878c8efb1e3c3be41778fd205da39fc7e90e7d1ede3f487b68f4f1fa43eb47298fd21ca23c0c7e90f4d1cde3f4873680171e0400547578f021d5a3b5c7810ed51f6e3ee87da8f6b1ffc3da47c7901e1f1a3b6c80f0ed91f3640787cc8fe3207440d47d1903a1f423e2c81d0f891dde40e87768fdb209c3f6471f904e1c7a3e7c8270f9d1f2641387c88f5f209c3d74775904e1dd23b7c8270edd1fbe3fe88048eff1ff43bf47bb90121eea3d5c8090f551d2e40a874a8e27205438947bd902a1ef2370c8290dc11fb641286e08a6f1fbc29b474b8fda14da3a4c7f10a6d05de3a481768e8f1d2c0bb47438e8e05da38fc74302ed002e38f800a8e271c4c0054673834e15843395007808211b41b7449d8a061272240c5050901120e282848287c3141c1f043e58a0e0f92212c3530849144e28085128a2314042884ff386aa3fca7f8c50b1fe13fae0d08fea81d3142c0744fcf835e3f3a78fc3551e3d) (ReplayFast.packedGroup 6 0x6245a191cd053e05fc5bf8b0d177206141e18b988f2717e4221418996fe2cbc5a191cd0aba00cc1b087931eae06245d0859103be2cda0c4cb7f03122ec42f18bb9078246e45cc41898de606242f18bb90ada1aec2e38b678b4e09125b1c41117492d4e2fd862a969700c47ba81b896930a2c0dc4b45957e2b841fc8944967b069c3ee8fa90e312cee0f790ec940f0fb45034b2f965e2cec5bf845917792cee59d844523152cee597844f16fd2cbe59d84450ade00ec8e2836907422cba59dc44506ce00ec1d08ff3238a2cbe5cc8ba5077a2ee2595c0b901cd2bfe2b88f1e94cf054484446158b1a18523ecc55f03be45bc82b81b88e37446c0dc4045834e01143a58005229912660f28fce8753152c29e85ce869b00d48aa429f964605fc285829f15fe45147aa91d3165e2cac1e08b3a853f2c8c14f91d317610a7e1a68bb50abe2c8c0bf850b23ae2c348a283a909322cf45ba8035088e0d843c887990f263d4c3ab8f5714ce1c6c3ec8b6703ae09e45a98f3f053e06fa38dc50b228a15b435e871b23562d2a533cb3d0abe078413982850b262d4c5b3865721250ea62859145096a46ec1d48b7a8fa706241234499a3ae12622f5c50d070d12661e08b7e869b2c8c5da834d0bd6195c2af856d1eaa12640ef85930ff21d5c0da8215040a2d8c3e98b488bd70d3432b8b2302fe2ed42858b0d228a077c01a855f03721d3c7ab8593167a474c1e08b4487532eb41e08b94869b299c5da855f164646ec2b6817f0a16475c586914516fe0d3401a81b90e9a1d543cb8361088a474c31785eb07520f042238b948753157c0d38b45173a0ea43a551bb88d246ea8ebcf551645299e0ef8bb4875715bc7b743a98a160eac1d48a66a2df157c0ef916ea39b0e4c5bf51cb82fe2c328a8c2d7208b041c7d2cfa50695160e2308582974315e42bb8b42970f183c5734b3f803a039a377c01d01bd1ba68a88f2682ff05fc8e586f3031209120bfd0451646476c59f91dd1742475c37786e9239a1b140bf8b86a3af142428591d6a3bb0f2c5cc4b3f88da2cfa8edd1d1167d476605c80de9f3300b42af82171f311d8e0e382468a6f06ac2cf85370ec61c628ebc15509e913de094868f09ed475601c8fd301c92e1e1e28b86a393157c79351bd82aa1424285846f23912e262d3820096e3118c8dd4b3f96fe0f145cc45f18a12142c23585f102fd2cf628685790aee2cfc7f78b888f731ee41f144998a1a15e42bb8b3d1fde2dc224bc499092e265a8cdc217166d2d0e2868b431fde2e325c7c0411fe52d1628685790aee2d147f78b8ea317160c5d4504597620f245cc4ff58bf62d6e05c826c8fb32d9c13c8b3f16b62d4c1568f3e8fa71af48d5477d8ad6462a3a3c5fb233506162858f9082ff44ec284817f030a142c7aa91bc8be31afc279425f8bda3fd47bf400b8bde1cbc2b3834d0506036405786170c2a063c08985f104be0974264849d064a03bc3e987d90ee21df43a390df001641128a7c53d229d474e35d85090a1611bc27951d18ade401a8e7c3a1226d4736284850b09e5472e28591a38102468a8e4c6bf09ed471e2fd826ca38b142c1d983b1001e14ec1b749a5880626928e1d03d0d353e7e286850b1f3d470616182e89feb3fd430b51bfa07a1a728ddc50d0a1646ea2c1c5f90b0546f60ac84f4a37702ec21e4f9f86b63e7a8dcc50b236f16941d84387809e0e1a8dac68b024e0c4a2f8c5f10cee097a808c059202146ce02381c0a36308943ee51af9eb607aa8d3c221234d3ebe7ba8faea35b19fc25551ab8b4e08ac2e751a98b4e172a8d3c29102563dd40dd51a58b4a0ed28d1c5b1076d468682b8f26a33f0cfc11c519d823a12ca8cdc30104d946663b787830695465e1e58d50a32b0ab40e85193855a09aa8c8c07f01020c4a869c65321a5463e29d85390712005c1da518d809e0e328c5c0350375419e19e9066a31307d4091830ca30f007404d518583aa3c9a3adc75b0e9d460e2508fd6a303097c06c83250c2d45fe382834b22fb01b432e512d803a025a212c0b30849204e35f8344884b17cc212476b8d761d262b68630835315b4896406d8f1a204a022c25f0ed61d22005c1a900da0114005517b9ea607028bcc017012d450e01b9142a2ef004400e80949f2f11442f68f96a2eb196c30a5173844a3c9a8b8c577072a45be2f38590a2db15dc2c8516b8bf23f2a8b4c5f90aa91c4e0a98094810f021c38951678a86171a8b2c56d0c52152c2e351639ed6041a8b0c5a51f1d444e2b686bb0c5127e688989f881af116406b515f8cb6246a8aec56d0b8d456e2a5862aa2b317e405d84691f95455e006801901c944963a78f57224916e62dc874aa2ab41b40dc515382ae08ca8a8d0570b21453e008836ea29b1d340dc514b8a860ed28a4cf590f4141662af90590e29451e2b48281037145162d28f78a28701848a0c017012944fe83681ba86f715dc1bd513d89423de289dc57108d63c7a89cc5a50b8d44de01d836aa26b3e8c2e051338bf609a2530c31d14c144c60a980e2a25f00740724f1d82a63c72896c5f90d7618c2895c56f222d44a64e7831f13b1449e2b88366a24b0e4c2bb8fbea24700e4890c469223f02ec0724a5394a60b3c4bf511d8376185488dc7ef0ea544662b8911780760dba88ac5f91fad444e16682cf12d544461958faca21f))) (q (q (ReplayFast.packedGroup 6 0x35a204dcd4d18e20a0c6854067853a019c7a040938412350a033c09b17be0a7440a809300ba079429f853b00fa019c92082e9213e3dd492452418dce49340ab92359f421052049c0931e81489e1279234a33301dc04b50a1a4a209025efc29d17be3d025f4c24d12b52f7e14e809b233220545ef805d03ca1b9c0338527248a025c03a924097bf079429c8bde8f1f00ec03040938e6600dc049878e97bf466491a90a117d2489c1ca91e917bd428603e878f8e661bcc01b878f21412f7e5ef821f1a95092e127824aa49b1b9c378924d0cd1205604d829d1e8200dc7ec8814a4a3028c04b524fa3f6350c1e88beaa44f357c10f8be28413082467d5203824e0c526b7d2031aaa350c1e08d6e80ab0154913524d8c420d1a925c23d249335ac1048cfe9a07340c1038beaa48f025c90dc0a324352f5610f820917a928b63828199145949161269243927a0fac4aa52419abe082467e523fa43229fa908c6ed0dce484291ec60f01a233a25c3c60d170d01f60c1807d048148ee30686f9032e197440887370215428e181826ca13f427c0c390a2a13f1bcc378818b213e0b0a91cc24d123148d612689308497093412588eaa01b403448a4eff8e6a1dc440692349dfb3bf42f18efea46b478c08382830cb948ce91a9232a46f3bc42f18ef2a46b179c2f28ceca46733642f18cd6853b488c14e9229149e485c69052298dce1bc4338429da446026c14e9228a4631be4306865c853b0c5c14e8a4f03ca25e438282c50dda1b9c378819906961e1c39a876d0216043407580ef14560b0c512825901a2032c14c8a3d139218243068a5109e21b0a914d2232452026a7fec0a917c92056379803700be20547fe4cf39ad2076c67943f183320fc47f25229a4520bba917c301058548b6381819b0a2d48ae0e182e8a4530c5c14eca25058a1b9c37889790cd21824310862514a228f486080d10f0e1db414e5187a4260b5c45b40938282024a3d1c71901c51d8601e91868ebb1d840e0437d8eba1e8c1be5227856607428ccd2270bca4662913cd730bce357a912c3cb07c5488e6b585e31ad1488612a88f6a333178c6ae4a2da332437a4bac2cf038628b2183c2d112e901f6183807d206d487e0cc8fe480d301a41da521d82aa038a90dc0750481019e0be814b00ce0902801d0030a2d22de12a88b6a1c306f40e190e0a3eb3d948fa521983423f9290bca2505b625e290acf5b0355484e12a88f09fd7095447d4f619fd63d8478c4fe58e163f9478c521189d61b0a907c65b1e25483612a8904a41713b420a518782a2461c06f50a9831e42a2904c1570131241e12a8906a40f1b9c37886688137026c6b4520583860b024e2c0d11389480e9018d3f078e34da901c3c307b2354a900c3f91475237612a825311b93f867f08516a3ff19a452749b3a3fe0b6416b89b2a3ff246c8fec2e1131547be50882e112dd46c61958a509c4b183416c8e249a6718347894cf992360b5c4bd409b9ad6026c10e82091a6647cc67c4d5798420f0c60f409b8bc614ec8d88d570ae2026c8f791fd1a6e0f2c5ee51fd87ba0f0c5f051fb879e0f5c5ee51f79a720f745f1409b8dda00dc04d4d57a36214ec37686e70d8a15cc5288d2f0d2a47bc6ab83cb17da00fc04dd1f3013546c629d91b10ae247dc69483dd07862f6c7c78d2aa3631bb437386c5236234ba614c3c5185147e603a8096a3ef289418c8a2ea3eb209c1da409b862642fc091809aa3e701d48f8c037012d47be3769191076947a60278388a3cb47945284d339a66087410d8bea9a672f6c10f8d3284bb02bc12e51e5865628928d8ca51063e28ba366c1af0d993ebe0168fae8c67442c31950ff9f7643fa0bbc50502ed40060cd9000a133029484c51a78c9647928bac55b22e93e5e14a8f96a1b300b48d34be997d24362832c19720c940ee204903aa2e700b48b94b4980622d222f8c55d0be145360d391b09e4b0294792504986724122819c1152065442610991e8835311840d440fb81f64532811c64b2211202619d90228e331c3c40441ab83561c623eec1a70fb93c663858f18a22b11a488a4f4d8a163d328f6c5770af2364a6cbc38f0b2215dc2bc8d971b260e741e28d8aa3d70e546a4425f88a2097a8f4c06b0b3a07aa8f3c4a1076d205603a82290092013440a9036a3cb154c2a885d1004e0e0c2474f838ca63e0a8edc4e723b5478e31e82a8a3c30ce48efc1ef2369477603a80710489476e21491c4a3af0074008814d0129474e787916d1da9471608e84aea377068c29051ab830205ec0ad518b8b520eda8aac053031545360e482c0a28b4514648827918ed4516148827b1a1d351e1c983971a8d38562bc81c09bf337e413f82971c0937e666d8281191d33366fc828104fe33326fccc8b052e37e2677ccef1c2a0a5c64a4cef850209fc67750eda0b609b2849c193033a06644594ffb9ff60f641e18e749ff739a41e38e6293e325a406889f09fd3133c6714fcf86320c744ea45b18b62020427483b69eeb01d41004bad8dce1bb43614b9d8e1a19a25cac10f03063fa25bdc24f04aa24025bac70321a1097e018829704bd09762f7825c8f931c0c0cd87c921c917c61c98ffa831306245ba8b0d0be22ec41e48b9923720f7c5dc4b75831244ec5d88185173215c48e78b4387762e92597c22d012d0a7e7c88b988313) (ReplayFast.packedGroup 6 0x14e4378893117d226cc8f4893d06e625341f88781213e31c23c0c32f0f0225721f8c24d127a24c44aa84171e560fc410a87ec8437085410d8be48fdb1fb46ae4a31860e01142b6890312f21b9c3788a31149623e44e491ff0e0a0b840848a24946328ec37386f107f247fc38582e114610dce078837301da042a518d001146228f40688a2494630b8438281990dda1b9c28b921f0fd60c5c3c68a252182042452889c909e21b1a183c30711b925ee275847c860f093c1838045230e23e412788b704aa23243848109242525d64128fed204a009a47ccfb10b9921ae17481e690033acc77183c518b51fde07c84408e4732f4664839319c90c1e12780450ada1b9c2e986f10aea2dec33483f7116e066412a920d060e438c8628723249605cc07887df11fa1ebc1f283711f051fb66a38d38860f0b1418347d78b163bc21b9c0f106e51e2625884ab02423f2a3c0c6ed0dce0c5c19686c709de235a3b9c24d12411d6e193921889071c2c7d38f1886e70dcc31d84828e471c1c28b471799de31ea04dcccd01351a8627084b08d233c8c08040458a82011231fc70b207104260cc80cb06523e9408445c18182062a2dbc6a10f090dfe16b82cf14290c1e0f3837f12f6070c183459b87ee438a2c7c6910fd916261948f6086ff0b844ba42c994660fdc51841bf862e1b12034c57b06fd019e093811f08810116033804521aa23740df8067008a01a4481837705910fd67b5865c86ef0fbc51d42c992f2065c37385d30de228ec05083f505921c5c1d0837703ce19c452790e10ee61ca43db922501550dde050838f03a6155c2e982c503ca0ddc2c480ab22e61d3c7ab916d0b2215e41ee8d868b131c8c39387af0f120f8c1f2859b22da1fe43fb87571f4606d488885c0859328ec4bc819703a6155c2c481e5047a070c51582c9182a18fc6d442c9859228922c4c38f0aae174c1bb858922e61d343a78f5b1eae44246cb85910af23d946bc4589814202ac5f887230af21ebc2c883e50fe63d4c20543f592f20e3c0e9855707ea1c5c1d085891e4e1d3c7ab91d28b1300d40168c3687eb074c6298efb1f321d3c7ab85910b2e0b842bc8e4903ca367a0dfc0451e8206fa1f9c0ff05810dd63ad81b4837f104c03388dd008a16240348903146a28ec1fa853903a6155c8f483f303ce0b1462691730e9a3d6c7a98375120628d41fa91ed0ba625e40df8bdf1b3506fe1fa80a11b2606fc1f243f38a7247a451a81d30aae08f40e181e51456163c8b9874d0e9e3d6c7a98f5722120dd46d483f31b79163e37386f11876314460a8393185e15c43358c550cb6293a2c4c069120628d451d83f508263bca0dfc1bf0f661cd483243f385a215dc2c743778aae0ddc8b9874d1eb63d4c88483f30e2e0e841ee8d8f08163a5a1f9cd9d1b8e102c7b28ecb1dba0e743eb43778aae31445f98717074230fc1bb83998eb6102a1bac53923d23b2c8848dc7047a102c6ce4069a1aa01a20e0c035037101a62ba81c100d20e841f6923680d3074c2ab8069005a3c9c3a68f5b06ea178c88483cb07ba3a7c7b28dba86eb15d41f683750e2e3bca1bac1d300d2155c01683751e4e1d347a98ed523d62f7c6d2437583ca461c72b406983a614ec2ab8c5d0bc60ddc61a874d1eb616dc1e1806918923d9460041c186ea178c29c91e907e648842ba81d30aae16241cc91730e9a3d4c2098d9d03823b2a1ccc5e307e60e622c4c5e307e6074c11e886a8733104c62843779e4e45cc01a8c3486eb14e48f483f3244215d40e9837506ba15c41cc81e50826314c77d8d9f1d9a3e642c483770e0345ec3a645e9803201821ccc3f324421b9c2e986f10cd64834380858b0bd20e643c0880086eb14e48f483f32442104c47c41c186ee0dd40e04dad9d6a0e4c76a48f9a4a23bec1c98ecc80d344240d581eb00d23122435c41318a2371c31fd1731f5244222bac25511f10fce1f98a3107f623da022c0670dce011410a8219040a15d401b8099012e01d46da81570c7d1c9619e86c88c7f052c91a8dc90a4a49122bac24f008b237404280670dce174c6d68903033a28ec05090a12366240c51d80a10a0e06744bc886b006e02140e985570ba6025c1f78075243602ac0de81e503861c943918a2b0e6a1dc43d780ef059e0aac1f1871f02060a947238da90aea18fc2cd82f504fe0112850c903147602840ce80850dce174c85091b387ce02ac39187af07c602648d98414a143240c4bc8037012e0fbc90d81e5038639241678a2a9b5b36b48508099082a3ec42dd8906a14300dc04b921b03ca461c6a64dad806e428492381e5047a461c6d650a1806e07a492690a0a4a33aa42f38ebea49b07948c38042a26b44d43a851b3874e3e842718a469ea3067c28b8f510155102e2bd91b287e7102c1f988f8a497095447950a38182428a920c19306623eb28f5cf0f18b60f74759509f81d6123a817c113211a42b20b3c0cb020505963738522826f04dc0b28138821b00c47934109821a059c0844e5f82da04ca606c281181927de062847491bb092c46e89f704a2240a67acfef1f3a090240ac389014a090214eca6b12320fe453f4067853a019c40a924b03cd07660f181d919e931c63828c709a9b397c72485e31c8d342e50483eb141d340e4b782cf13f92f565ea8d0298e306648174bdf808e3852104cd5923d6)) (q (ReplayFast.packedGroup 6 0xd2c3c387850fe216f440686f90fda29fa0dfc18f0dda1b9c16980ef10da42a430481be9e3b066c8124effa1ba436a287c0fd1cbe2fa472f80fd07e203f491c82db0a1d397e12780fc8eb703bc31e8efe8a1f03f491c850f248a1d6a679c24f049a212a426c24f049a2132624c1b1035e06cc8584c3fa31a0e8a5f9c0b91e3928c60c983290695162616c85888e630664382911109aa0cac39887850dae1fc47e04107831e041c1a54a1b94360e9c51049c1819a066419884d91f5a041e3c3878b0e6a1cfc083474182661d047e0486d81de18f4624483182f61232076c0ed21c91f7e3ef89bf063a285a3efc32906322702398c2e1218218348be442b8856123238fc0e319491b860718cb28aeb106c872447f819a3122219c5a10b910fd60d781b305790aae4128f7a820f397c083419b8b42172a07ec19b008a237407e897910d221b47dd86e70de20aac6798a4e85570aac525890314760284434886d1f76175c1fa8a4301e218ec2e59025106229421faca3b0a0e1b9c2e986f11f5210ac2468a2b091205ec31e83710a46149c38c84df07ce294452383e50df219d437042ab90d221b47dd86e70de233cc5188903032e293c1558a4301e230fc3f1880d0e6a28946668d79020e0a545ba42ab947628c448180a10ba6065c5278c3f0fbe1ebc1f2837110d221b47dd86f11ce103f60cd8903147a15d44bc819b01fa0674378804510d221b47dd8a250dce034416b83f5148603c4155810687eb066c46e80fd0de20114434886d1f76289416b80d1033a2dec51580ef020e1bc451286e705571cd43c39111208a294207ec19b12f2066c527819705c203f452180f10c762fca07ec19b05c2065c51d80a1008a21a44368fbb11ba074c2ec85d30de211fc7d48a2b01fa0fbc15540fd9f5228ac077819714760284283838f07ea419407e8a510e6210cc7d8871f148e044c4e442ab81de18f47f2909f14a23ec44e480cd020e1cc43b787af0555427e37c860b0cb93f96408880b0f6e1dbc155c3e5060e0aaa5f9ca250e0a4002418ca25199a48ea1fac6f90c1620c451582d30c7a0fd48324831838603fc1f982c3058a2894860832b04b203443e4c7870eda0a6a2bac19b1496011446e85751206067c518886910da3eec37386f1245219a4162861b23ca3f922baca4b147a21a44368fbb12f228c44818a4f033e1c0c28b87e3101a1bc42ba8a43242e1f222bacfa917e5066e0cd8831088a15d2614ce77185239aa822c61b0cd120c641888b69fd7339c2f18ce49063066c7f580450bb2175c41886e70de219a4909861b0bf603442e4890709aa16ec7858ce71c1a487491182791d1540e62f18eb4a04b4404908419b833622da801ce571c5a0f7460b419b83361b9c12a8709241a0b8480188fd01e240947f588171192484c7d3c1991f4d409631d80f105c2066438490012425400e02285d90bae20c40cd88dd0de23ea4906924b0c7a03bc17081990e12095437386f105d2484c8008feb102e10ac464848d065205ec70e8719068d4006068860f18913ea60e180ff1ef618141614b7b83860b941f9419b83362dea7d3c0cb065241122cdce570bc639520cdc19b116d03f6246848901fa0e222bac5d70bb2011437386f11fd63e9c334419b8b3615d41fb819a9f4b0d6c1ab848883373e940cd87070bae176402286e70de2492c91480ef058a19a4801921301a23fac7d3c61d106309544184fa591ba25de0e182e503cd166e4bb920d0aea166c925497791ba070c3788fa507e6483466689769f4b0b147d28977a41a15d41fb825512ee23f27d2c8dd0386175c2ec80450de23e8e07f82c31ef63dae0d9835b0c0a15527b4c1c31ed13b5614a8d6c9d9b0a0c68747c981e21f24868845120053b2e90a879099e7187433449c59d9633ca4bbc0f1218925864e2897312ee034c4b04ecb83be07546d146638bf218ba32fc6630da2197a74bc6bf0c5920c6418882f0aa9198631d86609ce310ac2444e478bae01142e54df98aaa10ac7bd4dcb863e19dc305869c9b8f0b5c48d4dbd87be30c23fbc48f0fee12226ddcef11d460e4c7644d139a2649226dac3a71ce13676308891a9b2f19dc17d4d93865e0b847d64d8f8ada19a26c3c80d0fe21fb26bcc2e1243d1fb630687ec9a8f1dc41544d13840a08646e54cf78df24304195860d0b6d33be32d8ef0999b0b8416c897298071e1c3e3845c97ab300c5ea4c7b8e1606642688fa7218104de066813698ab13a480a4c49a2c6197261fc7030a2d144628880aa987703fc1614c0181ea12025fbcc0117ee275a600c0cb019a29ca5e9c60f01a22f4a5fbc0d113dd2f4e63f821717a527165fb89c5137d2fde06580cd14392fce5158a3121c6293a5efc41512e928ce0e181e694634804481471792ea179c1b9ccef0e2e0dcc6ba49759bf2358463982831a191fb634d86d70cb90df61be8bd9040a2fda1bec217040e33da1b9c283052e344a183c37d081503ae06589f0808b23741838a3107e201142b686e70de219a45188373060e01143788be9049a26cc07588f911ae1c14084923881d7093402e805b0a8214fc3f680eb01de03c4490894d03860b0c24680c512e91fb612689550e0a491481c47278e4e02aa3c0c179095d0dce5188373060e0fc612688c286e701142b686e70de219a40cc8a31049a0c1c022856f0ada) (ReplayFast.packedGroup 6 0x4a8e11480988bfb18042fe86f48c97192c37a860109214a868d28f65253f028c122529d8146080294dc5f70bea1bd294cc68106291dde06d80dd1fd90bee3bb82faa52f19143218554a31b170c8c6529589d6147a949c6470cd14a460cb810aa51f19fc33d86eb173a188c31087f707020272946c62317394a2e38686c280c70e7c0314bd797820a0c5eb52898c362e72943c647091d10e621c84b282130b5c08452858b4a0eda941c5810de93f0629d854b1f812a5652d8a94a5031c442914fc18cfa3f027b9d10b004e3fb4026824691db23b412a8a109b0307540ee8d808f2711f43c98474952b0c6454a41b9806206e47b980d4a4ff484c512527d8bf210ea93bd27724f709541268a3ca44f489c47b8255146949e64ad824d149d49de4a2824f11f548e6127923880a715140294063809e018a93ac04106d146fe19586ff237e4302939c5ad07613d0e3c387830ee21dd47a182a8a4e3188c937c4f10d9549b637186eb0cd106260c48bb4a20f1c4429348e194e6095448848cd8e12095447788e1119a441a935c16f07c526e618f89b8a4d315bc2e3526586ae4992933c45920d9097e2b4825e9f2f15847cb45638ad6158a794c5b51e5110ae325842a8d4319fc3504b7b8c922dea738c64b1ce145ce2b2917298ab19fc62a43f38ca60fca811c0f9204542e619e90b8892f140c24b47b98a0e1ee2932c57d0aa93e367c68c37986e0f3c1eb83bd185939267249265079e0f5c6085265982a0f747144e499c9238cc1e88c1a9d430d649328af698973ac462c83c51dc12a361ed83cd1829083e1078a8d18a608346af4c37986e0efc1e88ea0986f30dc1dc8c4aa4cb007c7dd513f9d4637261ed8c4c9aff313476c83c51d4534ae2b791369a1715f48f44cfb830212ba620c3c118812fe667d820b04422fe267ecd2b17b52ff601a913e940f342c2018a06951b083c6e441db9caa076c6bf421381de03c4546420f8426083c5fe421397c6084c67e526387ae0ef46224cfb99f608445ee4d2b9a520f146954ff19fe24692836c77d0ad600d48364d758ace35d2651cc9d195a11346514d738abe3c5a2b1c5630aba35ca930c55f0aca15ac75f4e51a4c211642278e50a4c338d42288e2a8c2f17bc30b525f8bda185a92eca01063a26ea92dc6f1173949662ac85631d6517060d985c0900f00cc22c8806a2fb18148be4f298ac63b0a66fcab705a22a1a379c6f3017e10f255acf29156932fe66f844d197d3fa60668fe8909b213478452579d1a196c7445255818a11e2929c1ef02360ce4189525183de0cec119449d8cea044c264849ca49b02ec30345b7865616dc518524b8ada2d4a7f0c3c51c713e2619f8f8896eb1c0c7f08b74a49316a41d851e3a3c63d0e0b682fc8fff139436140c39e86030c3ff83df07b63a82922c4e31f4101b6306806d218148ee1948cb28b6f136c2db406d80da197a91bc06d246140860449020984702241f78c22a44b06c4118500b89b2402a3a0c5bb220d0bfe3a082fea44305ec291521f89d61b1a90bc4e32029485601b80948a1f0ccc2874139819604e2466c31f06622332908c3ef15a147fe2f385e51e2d47b630686f9033a0b64888806d21a147960ab8fa0a3a70a4466d51b389d61b22862ce4319df33bc77a4c9b8b42171a3f2cc9b1b9a09fc68c472783ce01347a841738e06145c86287e502e61c9a8c6c5c50aa917062e08026a30f45dc337517d818a110281dc4e10d85231681d82d705b2231281dc91b05c222e2204c2db081101a602380689ea300dc03048db91b60cac19888ca91b7236c194891c88131c0c204903b02e63d428bdcea31de60f0c76c51639f060ba28a0c0bb08e544264128ff508e94386009801f012943760069140a1b745dc13650d7a0ae06d286ac39322d9026e1c9809aa16338dc72a83931c59170637980bd0b8142a6384834aa1430afc0f282c2a13f00d40188cbca08b1c141a54e059c0a09e46b050379a5a37841408e82a04b309473983c51ccd0a9607782a4a003038c0634fe5819632ca7e0c62f0d853ea62be838c9cff3a042f18e7e9f4f0f1466146fd8b761bf27becc7d050634524f8c5fb04d503ae07589f09e930a0464b45bd8dda1bc421885bc9e3b48dc2f385e51e1d397e75b82811bd903ae07580d3135538967d290d693c70c64194832b13c536562bc8d949b2703c47d3497f85c20b644bf4cf3836208d2631c7050e122ada09cc329146241bc09c4be986563892097c193065228c4837812e93c327844eb831d14bd2786194831913c12bde2d483b480e701cc038818a80a7014c1c449c184b642424aac26d05852536872841b21f121b60c18314909b196c78647ed85c227023a0cf49220d16f630f86068a1f19d426481130e8106fe07e81bf1cbe0fc20dfce5f01fa2fa42de850f037e21b23b9c017014a40da0dfc0fd19e621340228f1d01fa23740228cf3109a3eec12681990e0a25140cd81bf0fda25320dfc6f11f623ea446b8773019a135c04681be90db09344aa45bd8b7a01142198e5f01fa1b9c5f4886d049a25740cc8d930f0a1fc43c5873f0f0e20341978af7128a205c04c88d709b6023409a85bf0226318c26f895095ef1c1430589c1213e235c36b81a31efa1a72436c2db24711fb691c80f10c760b6c80045bd9cbe143c07e8af715f21be419782e10332)))) (q (q (q (ReplayFast.packedGroup 6 0x141c562847f0a062b34081842b08524a54446888b081e0e043418029095e139431541038a02141c2828ac508fe140c56684291ef62a241679295111a222c20783810d060e0c0d489eb0052182436d816b02ea1b540c080f9095e12cc25a846b09ca2b5436f8afd0d32207c39a8103019629a236fc037257511fe2808507154e1c5494a9136881f4a542838501081e40b4553440f83524a5401483e7081e141c2808503159a1414562888b111a2c1455e8f83151227ac30486df02d605d436a89a310460b3c23f8ad2960b0d9473848238a02141c2828ac50a062b3432390c92115103e1f383a2835306a42a28b0483532cfc0d485070a02140c566840f09d22b5425a811d252a22344458505158a00a430486db0daa1a0c2aa85f9233a3dec7c78f651512268c57e8fb70d322a5c411878d02d61b54167831f06952cfe28085070a062b3420784e909ce4a540148b098a9618c2582c5070a0200a42818acd081e13a494a84e70c612bf61eb8b0483534a5428385030a022b3420784e706de003c01491272276223444583e715fa1a0c58391a503524672583cb07176d2bf628385010a0a2b141c0908a881f2c2494a85070a0222344458505158a140c566840f1ede00fc1b791db1ce20e04341440f80522c247aa85070a02140c5669295111a222c2828ac50db605c40b586d523563cbc57e8fdd0d06476c2074afd95fa0474446888b2592150c3278b3e961300a428385030a022b3457e811d252a22344458505158a2c245c092c90a864b2c79e8fdd1e5d4b2e35e915c967f058459f86bd152e0ce42e74b3f8b6a18240b091ab062e1af44d18ad50d36206441187750f1a0bf41a58259058a0b3c15f8a88961300a428385030a022b3457e811d252a141c280888d1116140c566802917022c2496485431f1e2cfa964c68316de12c2582c3cf16094236846869ca58f17948e19044a07b1a7481e90448b1b12bc0bc852085c716341714b9f819a167a58ccb9f176d2bf62fb85f92389167e0148b2707ae0f3c57e913b1631103e207859f177d4b16093868b06214b0e199900a82730b5c09c52b78662402a845d11707452c461e88b1097034adc5c083cf177d402e26c908b20154ade1e683d317092dbe1ac856d16dd4a56014857122932df4014856d256d2e7e1e785e117052dce5b98b9f07722e125b9c3bd079e2dca87dc4df0e7a05ec290503f8242009a377c00f0ddd39c62148e712192122c375864f030217442aa83af096540b689b8b7d07222e2a7cbd0fb091920c6883864710613e1681f834a959f1c3c94a493992720954567402980522eca7b6c12720592cfe5b983cd17352c261dc83bb17011a0e34186870aa90db6020836c85c70b8c5844b0f8ace3e12584c6df02d605d436a8f6c88c7003c59f440f87a60f5c1b7803f161d00a601483cf16fa2c242318029081e2eec1de8ba7172e401c5908451257a1ef44018f9707ae2dac585815717fb00fc581c0770129118e01483cf081e2df41e983d7175e2c2c22f8f1e8053118c0148bb717fa2c0c8408b0a96072eec207914908be11145818b0b073a3dba564c5070a0a14045648ac523071c4428f5149975e2c2c1dd9161172d2ff62318029081e2eec01d913706de0e7422283d5175e117c581cb8b16062e9a5b7c5a50aa92c0e1bd91492579167e1ea8b108053118c5be8bb71776156c2cf83b9172e0f441e68b0b00ee00a4581845907722e5c03b80290b4a2ebc9628b69807a1c4a581c22f04062c0c59c8b6916dd2c0e2d28203227a2c0c5998b6985262ff2014c55b1f0a00a401a803316721c4c589459f881e0ee42e585a5172d0eb6283850300de167c1d646158a86172a231c40f071e0e5c89b8b7c881f2eec231856f081e2edc30a8bb296cb1c3c28f4615871e185483c8ba708be2c2230ac557007617b41c78369088a2cd495e8b090f861ef42368757100618545904b0987a62eba30ac0310c29103e2318bbb176614ec2078b090bc200fc28083d3077a2ebc5cb80771ef244f404a84e7174e138c0a98ae108a22c82584c56f176d2c1e1eb8b0a881f2cd42078b0a9603138c8dd440f8a0e14042f38f990152103a231cb7d08c60f345d74463966a2eec38a853d0a76155c01a85731f0a0f441dc846316020a4c14b92c3160708bc5b2913d16d12c0623182030772155c01a8f850a7a14ec5fe84591616460c96244638b9a0ee43608557006a3e1429e8463160e2e4c04c912d09d213c422044638aae00d47c2853d0a764b1c5848b0309420a4c23191a315fa2c04105845917f94b1e89e8f791e9a0262961cb0925862bf2962cb1d227a2c7a961d2bf160d4b062298bae88c7118c7eb5183888a114c5d78ba723062e5a95fc46323053e1622683611f0a4af628185050bda107a38acb7d072e2eca30ac2970c2a1c5295dc077004d4ae603a8026a56f0f3c5db437b8a0e14141bd47bb8a06141405884208ea302ec013440f881e1eec3a851858ad6461295ac7070a294ace20683fb14d1120e0d08482a563192437a52ad80b24ab2896c0112259007e009801f012d342668482970502322261ecc31187a0e4c62d52afa55e23c404688caa55f022404589bea55b16141c452ab8c9e123a684cc6f0506342294ed29d04854aa682d8268a23b15a488e52a7814a07426cec60b1b394a967b2929f0769) (ReplayFast.packedGroup 6 0x191c3384ac98e1a1b14563c6eb17392b16323848c9557169c1168f74954f194c61d485390a63512552c68906292a5e0f98fbc8ebb1d747f745b9801e017a2b0c461152d128e03d83b28847128c939408787ba37b41ef80870846324493a846d1c15108e1eb83a11bf90de62369274869f463c1b5800d001e452c1c44087810e0d3c5638ac4869f0f2c553800f010e0dac6fd918f1be9021e6878ac9154a2aac22f834f088a069c14b914d0e9a1d4c3de87ef0b72382405885ed010e15841bc84228b730d3c2bb8e070ac315842f685b924bd2b265528aab08d6383a553c3d71bfa2a9c29d91ce958f0e6c6fa408781620d4c01581a7052e45347d780870e992b161eb8dfc957715c43184aab87be382a553c3cb076a37ea552c3d7218e37f254bc5f9151312842204a6985020a4c14b8c86947328e413f82911bd128e665a82791931280e0888325026927a6264902e935f14ec58448ef84a6095447749a588e2038a4d1c9e322511f5612d8dcc8f6b143482e449f8a7a171a0b4c56d0b9504561d38679022a40cc24f87d502d21ed41f142f982220be23f0c0ff0ca63e2c16187c583860bba3a8c46b0a2b15c41b7451380721d421f5c3eb135e0fb44d143eb87d6269222ec51308ba1f143f0449f8a2a41c424f49e58dae0bf23a0c6fb0e8113f629c85450c610c8e19184fc937b26f418e81ef1405267e324867093333944651493992720f441ee8efa92733afc1eb8ea68d231a440c548919122304460a83b9182522464488e29077e389a448c3d11fc1089e1138bd8911b1dbc67948539a1237cc13f8cc4906334f42ae8d748fef41e41b7839d0a7a1fda411c3d107ba357a40fc55d0ace3c42405ce2d1c9a113c65247d19f260f5c1e78c308f971f2c9318ed9079631323e5cef318ba0efc772452f8a5e3a523b7c54f0a82171a3aecf7b1e951c6e32482be8e2b04640ac47018af21642358cf230d3300e407246298332067446045f78ad21c6c92f45e188064ad22c6c6ff05b23eb43c38d870f0914be76b844d1d9d14ae2b791388a3b00fc04a44ff89fe14ac294875d03d513fe79384ff0e9a14bc8d744ff8e023c9a27ec2cb04b618f433b84fd101648c227ec76f0eea478a23fc11d0346138c0ae440f8c8e12221d7c7d10f9506a6312861d0aa9040e2ec86f48053040c01483e7081e11fc0d4859f0ae2148428f81790e220ebc2fc84650c5106a61f3810308fe2c042cf80290db6141c0b8816b0daa141426f81a909fa27a20d4c029081e15c4081847f09be0dbc00783e709fe149c0d486e50dc6152c2fc83b51f2d13fe20780290ae2040c23f84df06de004c007912722760d5427f817902f614747ee8b070d06469425985f92226155432385a10de9103e207847f8a0e140c49c440fa2920f9c0818b010e2a00a436d850702e205ac36a850508fe15140d4840f02f616344f48fdd13c916361f381030b3e00a430486db0a0e05c40b586d50b1a10a47ee8aa515564adc4cc458d87ce040c2cf80290c121b6c283817102d61b542828acb133e0cc495b8abb09be2b2417092c7158d11fe1f381031602167c01486db0a0e05c40b586d50a0a11fc2fb85f90bc227a427e84df0b19178601485f502060f9c87d85e089fb2b2c55d860909f9178601485f50bf217dc2a583e70206167c418848d030212cc7c791650d3111fe1f381030b3e00a430486db0a0e05c40b586d50a0a06a40d1840f08fe2224448885b10a610a495b888688ff0f9c28286d502d605c428386db0052040c207835b035205e42cf86830aaa11fc26f92c91701167e38784e10a3d11fe1f385050daa05ac0b885070db600a4081840f0352182427f86290e22147c250847f16e6168437a864715762b2c27ed2b7133d11fe08181a30a0e234420389ec881f06a40d181790c120cd41d784df0c5220c455d8acb133e4adc4f443af895e1b8c28f433589c203a20d4c5270a42441c35884df0c51040e94a85070a061404566888d11161414562840f08fe0e0434181a913d600a40818647066a10a430e873d14d206044d180cb096612bc5b7846f0b3d0cd628285010a0e2b140818647035227ac01486090db605c40b586d5157a0cd49448ad514d24b0c4d143358a0e140455e847f0a0a2b140818647081e0e040d489eb252a22344458503159a00a430486db09fe05c40b586d50aaa268c06680e3164a0cd456a8a4d0b422b442f08b26866b402c18b8335064a28e454b81f72369040e28285010a0e2b1494a802902060ebc0c0862f0bf217d424643afa52a141c2818501159a22344458505158a103c23f83810d0613f425983af001e040c0149073076913f60148103252a198a215c037186d0ebe283850102062af494a8503159a22344458505158a103c23f83810d060e0c0d489eb005210ac2fc84350aaa009c1d784b1134603848898b9e885700a428385030a022b342828ac51116223494a840f08fe0e04341810306de06a425784fd0d7610aa34ccafd16222e12215c5070a022c645684103a52a141c2818501159a22344458505158a103c23f83810d060e0c01484290856040c4d1442b88d60d942578125824a40fa081c5050a02141c562847f0a062b34214840f070606a44f5888d111605ac36a8103024a049c0908a97004e00e401b8475127612d42728ad515fa4082081c5050a02)) (q (ReplayFast.packedGroup 6 0x28240548a0f05fe05e40c190530a4d02a61fc80a91d46315c2ae87f285ff28242da87050bce26ec17f817d048207bc115925d18450bfe2908527096a1b9c3878243142607a40f7833105fe28022f3d0170346056411586e704850e3629c916685db121c1c6839f0ffa0bb42f346058ad6328a2dcc25510590e3602782ef071916161c0849b8ca63e8a1c6c3f31f520e3412385812085121e0008357035e16147a5848711ba17142e1918d0c9a4a244b78fee890f3d2c3ae8fef0836194c24385b90e7a1c5c30288c311ca09445068a090936284a472c95d127a254424dc49b218118164778de904a6095486088e911ca126e3c58675098a0e9c3d3849a8b73013c02f80111e0e00042dc839f0c0a1c5e6aa895a8c0b1d746e18f4b0b6a36244778717055a2094302917d1f0206dc03388ed234a12c425a8cf71bd3094c45a4dc38ada36962fc86309b13282c461923d11da06dc7ca8d8892b7256c48c4d8981a2357e6748c77050232426aac25304aa237a6a1c28d050a3a3262bcffd1ab12e7e128895c8b73013c2dc4b679f762d9c2aa496f9ef63dac3f0496797ee259c069898a9187230c4b74b199dea334c76c8d59167a370a3fcc64908571c3433841e39a5e085c61240939d12077c6974001873e3c740004003880e0fb449d400188560e7c0f18093009e00e402f81e5000602e405a80011a8a405c17486e5214100061cf800103c6024c62b804f0072017c0f280030ff20dde1bb89028ff3007404a8239046a07bc0718acf06891ba60a991ba8857000492184052421095e48192011495024e04981d311ba013c04981d300020e7412b842b00bd095e4e281d31b4a013c1ab8fef0eba3d9411a86df086a3e42049c00103c6024c0f288eb07de2822049c00118ae0e742b1839f071e000c00e809313f6095c6a183b91aa9095e1e78256812700744fd8f8d22ee1fe404983cf077a0f4c6c48cb71d3a15e401881570fb20a447314093812636443748cc28ff31fe45cf49fb95ee27ea3fcc3cf1e1d000662b81e3073a158c1cf838f1bd2074c0f280031e3a00046ac8ef10fe6362c65c86e98af200c437447f3806a3c9c3a78f57163100061cf839d071e158c0008d391abe47dc8bb815307b2356a000cb190fe61fe47a987571e4e000401a8d8b1c2a3a9a6f4cd03073a0e7c3e88ef29b9b14ec8ad4d03809e401262bcc57009e40147a04c578406078c0f28003225a3d0259fcaa7018a3dea0f1c1e318ae079a0f1c1e3167e1d747a58f8b009e209446e81ef200a08d259fc1e3073e0e744e283f31a0527ee7b2824283c7078c001801d0022079c4e28da5073e0e740278357071a16045418d0283c727ec1cf839d18ae3c7459f81e323dd3516388901693f735144fd8c57873a0e7c0e18f1d167e16762ce82cf18ad372669e8d63089e31da6a2c9fb0b0a295c01b88dd1a8a08d2461c251118522d645a825512dd27ee1ab8da50006007400889fb03ce27141cf839d1a0536de2168d869b4b06bc01180029a073c746818b3e9b0f03e45624d81868a08e26bac6710e1a18c26a2c04f071a06dc7a5875d1f1603148e381ef11b935062fc84408ac749842b18d430ab23502689c61b0c421552651c035206a0d8264ccd690cb635b2643d20f1e1d2cfe7218b3f1c59315e163898a93f71924541495b84a227ea476c8ed04a609444ad4c51a4f2093c9064a0b928a09445054c3b814601fc0c54c159eca3e324dec9bd17df0cc44d14b859d2639fa52bc04f00bd265637682428b3b295c16b89948b23339c22c8f128433315c2268c5e801331dc6b380bb1fa1000e60a80030aba27141cf838f1e3a00247798d591632086401a91a080130e7c78e8c15000615744e2838f079e35ac6d280350af2164400387f918ba1d5c0048d131e4d087e2c086470719024e1dc8ee4800f45bc82b8f988007000c1ce8eb480070e740018007043e024c1ce8c31001306c40278357006e4ae2003c003073e0e7400481b11a72001c12bc3bd1a6d00264e28c150bc62e142ac838f0af216443f98f5b1ea600241ce8db88013167470a800903d5001e1ce839f1a72013c1ab86df23f5000e60a85e30ab227141ce838f0432000c793874f1eae16442bc8d8c800700c41ab804f071e0e741cf89c5182a2fbc01b82190bc615640038d8b197215e412b8591004e1fcc03a8f5b000636da003c03106ae013c1c7839d073e271460a8bef0432178c0038c8104ae1b7c1de8d8884af00dc0d8886904ae08ca003c38f000d2fbe10c855918763e647938bef185e001e2bc916f0fe63d4c0034c3b8bc615643a78f570b2215e46c58c3787ae2fba60ac39f073a24e41ce839f009e0d5c01b8c37004e06c412182410dce05f42938c151d4e3afc2f2884b080a22a260ac5530a823a8460a4c3780ee30547538b9f973e3afa60acc15173e0ee47754c159df60f0c76e49399272319449c8c1518a12e7e1e78b9e815302a47784c1592720f3c61a4b9f877a3a7a5c2c39d1b192e06237921c952f152c54b4b7386ae0e046fc4b6fa3ba025a59fc3cf1cad10de1ab838101f2123421b8554964f077c6c04b25879a372258ccef10e02366a588c23900ea08ca054c0a918b501e65c48079048d2c262d3822d0b912c1e0ee834d8ad60d32582c6bb22712bf635d915c8bcf390c2f38e5483c7078c0ee8d6895a3) (ReplayFast.packedGroup 6 0x11e0d781b104de310c6e08d4f1b323b14103806b03aa011c27f435b90ba20f443d8887032203d41ad46799106218444f88890cf20e9c3d8401f8dce3e840d884ef0ede007c42bcbd5111a03f200fc1b122a6007a42ac233046216d404289e890a33a4469882811bc9212633f86c685532794154480b888a010c1b7880a8fef00ec3fb48458c462b1a41fc46b1fe520d622a844f1c9d20462bc855f03ae164a3f2ca71081a24423dcc6450b0d1e5e7aa80c28ef30a0488e476b898613642678af28e6f1dc44e0469d906e20cc4278839221a210232eca0b04aa094c473463d9bd2230a312c0150c3a189487f409b8152026c1b94551a04e060c7fb40218c8200822a6c6ed0d8d0b4631e82d10cb9151e79d8c188a7f1bac3634359983e0f0461043559ff639dc73583c11d1d008620e8c00802b14fc010854d06aa0d6400a82030b9647c453044958f6e1e9c1f683a724d6403a213c2e124810e466a3877886b7044c1d387b886af0f1473c42f3866242bc83790c08267064c0898132838319d437f869c82e715ac0e04025836e246a00dce6f07263a2200ac015004a0e3c00d8060820b36ec1c883971da5039e2828503084d00962a8802500420d5400a835905e6039c42f85470ed604147588ee107863c2c8f8822f045a3a1c14282790522394c7058ce31faa09b413580e505ca418c50141058ed62394042835506b6041426884b90996229c4228895080a067c2398623114a215416d8172820b23940828849108a3ec42628850820b1dac4728105112e0d5c7d087970dca1c445938fa51132226c8f6889286af22b426288a0820b23941aa835906b63ec445084bf107e11cc23a86090c4603244558fd510ae074c1ab8197020a0b6c39b88110cbe157c6518e9b092a3aaa3b5c8e5010a21cc41a876b098a12e443b8fb110e91dae3b585510a7e0d54758851120da21d4222893d1f6218c22a3c85f010a039c25a81530a8e20d43b5851110ea3ec427688b110e11446202819f0a211dae050886e8a8f217c073815305e615441aa83590fca0a446258cbd199e15ac1e18ce70ed611142a38ca28fcb217c0738157096a0d54733895b0fc922c62a8853f088a18c451c485f8a7e15341aa835914d2298442f8bef0d82171a42fc35506b2298407382f30a7e15342e3835506b2298453486bb11620a4c42f48b186aa0d644588eb690bf1aec2788025002a2e5443840e7804a0d5400a835b1862308c6188025004200540738a3910e2217c04a8c4498970a4c1488ce8988b0d541ac8a6114d20d6c1948bef0d820d147b684fa986315441aa83591862312c534876b14c130c60108355002a0d6c6228475012a14fc2a6835506b2298435d85c697df0d541ac9024905b2fbc4164a61a196298474d83cb1861312e0108015012929a66258a691d360f246184c45804a005406f4c2381be11e25cac0e514712c9e1aa835b09da11ca3cbc5510a7e18ac87986308ecb38b41398dec8e2737541408e588a8f074c14882850036151c8a28ca5232a320c0eb8ce485e70d6c1ac8d5106aa34f401083c107860f146b38d6b17ca47c4116871319fe31dc6e4803305e63ed43b28797164e0d82179c3591aa20d5469e83c31ad60f145f2802123e208b467f822f1a5e154401282f105e609b46874713804200543894b278aba35a2530c3c314c12c961498eb68fcb0d541ac835b1a5e39cc7428e870ad61f940a98ca3089e32ca534c3c107b63112530c3dd188926ee2b58f269163317c1e28ee6914b12d426884b9116226ec4524a578dd61b8c3364a3986aa0d6c508cfe71d6e33a42278f04941f19ac506c6eb0d8926f65348a38913b05f44de487d8de2090a1abc35706b603bc078887d21a62272504cd7104fe3842501c5510a7e0d541ad862b08e5278e1e18eda937b080412249bb86b20d6c8d647b1a0261ec43f449b98112280a4d1c1ef0461045625c811492b7074c7ea4951830205ec0ae493d86aa0d6c475cf011d62113478648e9889e338a472c11d2129225e26a84bf114d20fe41f8255112d23361498d0e916b471c41280c101d12196300843a90a70c7c33b8b94905b268c4f18a608ffb392c6b082851d050bee33b82fa8003000403247f38fe60a4c51c47f38fe631fc13e8c688fe709ec14a8d168fcb399c1e28c248fa7087c69e475d83de3602084c6ff0211179e35a86a90de916e62b68b668b0b17f422045818b02194c1c244879d463bd422c8cd284df09bc5f0802f1a6d09be01680351859076e2c086470709076659381d903b5087e6a883c517c902a668488528003000413780a9009e121c10f8b9d0d4615b4944870d138a0d5c46e8585231a3eec3e9810284df121c4e2826f11de284a137c487138a09bc45a45858b722192137c04f0152121c10f88dd138a00041ce805f0022004c01b80390b0a090c123822b030605f40ac8199030e23740f7822b03d216d43ae86f704de06dc16285e7066226e22f3d07d06961e0c3c287750fe243344668255096a11f4473426f830e23740f7822b0b4e15b433385e705823e742a2826f0e2e26f416b87e48ebb19a433882e7238e0b0a2c2c6f10dce16849148fa90cd215b42c282e68bcf0d5c1c0916915890bfe2d085a30de90bb6592913f07aa30c2054cd0305da121c4e28001073e0e741c78a570072284446e88eb0406))) (q (q (ReplayFast.packedGroup 6 0x35e005813b1ecd002e0c2800b07a20a7a005c00b071e13d2005c18509ea2e941cf8b8d176a002c5d480d9089e035c0c4834d166d035e06b8bbc81b321cc5d88b2302fe2c3459b815306d5035e0c2844d0aba17c43cc87950e5e1fbc27b400b89ea2e945da839f171a06142f5887317621424286850b0836160c5b88f9f177a2c8c5ab803308b217c406b85ef0f221e643ca88070ed21cbc3f7865b0016097406c90e301de063c57480ed021513de0c28459006603241ae85eb10e62ec4284850b08363dfc92f847909ed035e0c288731762160c7cf8bbd01ae2d5a27ac50916c50dae0c285eb10e62ec4284850b09ea0264222820320d90d360c285eb03ae0d320c2cb7f112a2e9459b887317622dfc01d8185176a2e842b7836b071e474459185eb110d06165bf889517722e941de8b99030a0f5c58648958a1221e214fc29f1619223e3a788859eae45b214fc50b07720a7a06bc56701ad21fe2a2862e8c6311b490e45eb90fe2d5c2f58b230172223c4398bb102aa19bc8e545eb8bd62ef414b8b368bd72cdc2f58b7f111e21cc5d886bf10fe11ac2b886310bf62d5a2f5cbb506ba22141c791cd0bd522160c48bb503ae225444b88731762160c5d4844f110a181244ac895111d225e4478873176246f4591488f911e21cc5d8889908de2db444b8b36913321fc4398bb1166e22640bf8b2316ae2fcc586489985222db244bc2911645223e5de8b6d05262cda43fc87f04f22cda43fc87f111d22564398bb10d7e1424285815709f1223e5b6888f1645224e006908e911f21cc5d891bd166e0a045de488d858e22ea445c03923b1035e14180d6911300e406f46178ad20a0430b45eb8bd62e32443c0310fb122168cd8b0c90c306644304883928213344a9488187f62af243fc27f166d21ee2a5853d0b9521ce4398b9907822dfc4398b990a122d0c43cc3a1082121ce8dc887290ef15bc2e54875801a45e2439c50b1f222ee41ef8b0c80db0b6c03648719efa0a5c7a44829801e20a2437c03720f50d6e16c860d0b760d6a09cc6ff09b6022409c486d83ce0192434c467171d219e26884c514f1218e14b8c8490c303c48a84177822605da42fc19109b626e242ec28d1235216e21780db08e9015e02b915490b31ec40ad48578232056a422cd350506341a3afc8450ebd01d603a8b2e909f15a414681e122ea446c0da484b8ade3dc224ac4c50baa1252423c6fb0b7642b2421c6f10dce19aa420c4df0a4605ec39e4597867e05822cac0410176119c07245298b2e14a42ca40478afa4a0a010c047004110c621885fb018d20f616c92372221005600a8b668b7300542dc483b802a344a41cc015231920de00a90969067005454b4513802a144a0d4c01503511b7e00a86de8d0700543414125802a049238ac0150e2920be00a8f728eef00543bb4119802a0462415c015251d206e00a9296900b005454145c1802a17023ffc015220118ce00a86328fe7005487f47d5802a3eea3d8c01520fd1de600a8fbc8d9b0054366475b802a29323a2c0151035058e00a8162813b005404e4731802a3d3a2e8c0150ba1009e00a80268aab00542aa42a98f0e1e0c3b8877505511c1e7b283b324924a7a34ecbc3052e301233ccbd717d918fe078863e8c8317bc3bc462981d20d122dbc3170fe5154e286929a8a9f19fc3ff4549806a461217ac70505e9150601a89ba887306843144121824210e227fc64325110d3e1cd834e89f700a45bb44cf80522d3225ec0291661125e0148b90883b00a45d143af802a007c7f6400b8a06002a1adc6ff0b6d0b2e165875a85ef3cac55a42f585c2364a09cc19902710a8e16d873085431bfc6e5420785c231c20eac2cf1459067e387905082ef1324857411586320b1c3ea40f598fa09d468a401f81ea007c20a40f58546081c15180f5036606bc0d8910b04821bc42e986ed1096027c0c1818718920c543838115049e20ba08ac1a1107220dc2808115033e05dc42788330d3a0b1c24184bb099a07520bbc1a1067e20cc41582c704b604442418177099e12f442081d5907a1cf4421419f836606bc0d88de11b5e0a846c14115907220ec0d8831706b60c7c9128233109e458462a8115108503d615182f504aa0bc438581b1111e03d418b831f063a07544578863244a08cc88591610ba6315408a88a281eb02840cf81af0362442c12086f10ba61bb40c18187189221fc07a82cf10b103d63858f1909061e2c25a87b707ca0f8c1b883a5091e12c444f88a30c8203d424b42f584aa06cc0d781b122160904376886d11090a8e00f88a904aa211a150c2f505ee0a841518996840f081c42583f9111d081e00f83af040e211a1d7c01f081a0fec445435b90720c74415420787ee20ea0eac86906362212035c677098a0e9c80e4047875e201200fc1b1035e0904885817d0dce007c8708523008e13ac0354047835e06c488586e7048205f400f852321c2011c270806b8ede215a023c0130a820dbc0d781b122161b9c120817d0aa63a8400f852321c2008c27d844100d62f546798f8d008e219a035c5410a9e06c42e586c10461011e28180130a820dbc0d781b122161b9c3768241030605f42a98ea103660c5400f8523096a43843788c49030e027c2e9854907ce12347ce867906b6107402383a710f220ec440885b01ea064408887451009) (ReplayFast.packedGroup 6 0xe0e1c18026972b007c0134b918442306a5c6c223044a303a4b8cd5707963ce24b5c96b05b225c25bfc64702012dde15a82e8937b194c17448a3937a228c1468cda96e306fc1614b6fa34e10dc811456b8ace15ac7948d7696db0c043ac86cd0b65142e284850b08f12d9e17f85ca96c70f047724b57903619a25a6cdad1e1d2d0e1dc8c46966f1a2c90143f182960fc22e4c56d1b9a1722287c0cb0a1d2cc62858fca965f2fdc4b389a8964f1ab433f927301852c8e36680c2961b06fc08541d18dd60c1415f40518486091402881d0842b005c10a4b099a4e34141418c6a8497205c20a4045808a092a0f1cd2503c632aa574c23b05852b1e00083a283a309740e84a4d88aa1cba516c72f08b23af2501c0c7004d1a163758d8f0b461a142aa4215801a08523dac7b50c9e15524dccdf104fe330a437cd5f10de3b346b6437386e602a41cb8974921322e416789089283116462f43818702161a441c883096e12ec4a4493d808e3e72473c93707ee250a3facfa719a11dce5e48bd107862f2a335c9a9059e2a2a326c64d08aa115c71a464d9c5e116472e45d788a6329a2c8c65b1e11160622c84571d611266023838888670d041a386b710e64a620dfc6510c9a1552022c1bf008a3d0210ec4030439101600f85d90bae06a490343098e1a007c3328103107506fe0df8309040600dc9148b6e87e344b404b810100e50df62d6810a8613080c01b81e5248d08762029242837f01147a08203037e26e2102c7110a49078e13f8dd883ab164475a409b8cca199c085404583aa026c0f381c50386071c022838f03c63d441be41e38406007c33583f083ab026c0ea40a59ad234f41c98d48813701141c78d2b03ca01140f18203014a0b9491c821d0d561adc36086bd040a0124027877304820cf418088930135081691c838f03c6080c0308f51002200e41848d0b01361d64133894106020812184c03900220e3c1238873021605f4054852303b6105c08240a583ca080c0df824303c601e41808309048e0294022838f00c200e410e86b70d7a042c17492390b02026a10bc03700e90116022856f226e085c022839d040615bc47381e3086608743fa86bd24b510ce10181c703861264219837d94060df23fac01f048608743dc85a712b501e603c8242842f080c0df81e3008a15bc473821d0d561adc0858a4d042e007c0f282e904861944326869d8b4e1552022c203008a489a10bcd21042e305a1f8c5a7047624f40db4045808a0fc40f1821d0d7a06da1f8c1e3043a1af40f181e5043a1b0402e801f0d3a0fc423e920708e602ec41b469d8406391c12143f187e2080c0f1821d0d82481c5638079067a038a022c04503ab079c0e181bd040631440ea83f0808b080c0df81e50486078c03c8301048e028c0c3801f00ba20dc022805b18a20fc41749239058619347d9869d17a649dc395847c8d3b078c10185130d3a11cc06d86c1068d1a760f1820301c60cf42e6404580ba007c101869d008a19ac5b747439a7a31dc22a8d66808b080c02e81e30fea007c0f2874307e21d845168045048528b60f18aab067a2c242b68ac68d3b080c02e81bf16dd081610282170d3910ce00f85a7047a28b2127c403122d07560f18317049a093c0ea4045808a1f5427f8432958f48e40f1820308fa49dc0688a110eb6357a55ec36b028e04f449045cf8b9e19ec2aa4ab58a32042a54bd2571c392a0e2c3809c949b0934462466b8bb219aa3a1d21b0e8528e67b28a60945b256c2e44a03849e16721f8c24f07e1085600c882e83c7078c10a49e9830605f40ae41e383c6080c72389b8843705340a180ec842b085410d8d2e93cb284493b494198ea25023f2c7e514e526f64518c728cd71bc43738045037e1684219883b0cd526ee7d88414937347748f8493d8ada16e449e85c88f8b1f141744921820203b20eac1d51241265e05c887284cb09942aa4897912e3a0a4adc81b0311254e386866c928311ec93b493d8d5e142210ac20303c647cc10a48e79186066c8ee48c3807e025a10ac215118523961478d34918708146d848bb80e6025a10ec2030b99086e10e8d6a83c7086c0f148b38172009a458c1130cea4232457c57108ca3692456c8ad115e22e406988b2915f033406888ca915b22fc48880cb11a522ae0c380c69153027436148a7824a12ba452c28b051e35b2451c28b051e3582450c0fd048d227e063831304d1226e05e80ec9133356477a82811bf9225e14b8cb0912b0a5c746487389ea09aa437cd5f10b30a5c422c27f1c1d201e6698d5904fe37f23d8c66d0c8609aa3ccc2e5210d07ee4de884518d9048e0fd8123208e09123cac56f00291d6e180882481f3123407c80e48e5f1cbc3ad8ce108a632ea3adc44708923312397ccbf19d5059e0c982d702cd1bd614b92668d9b0ed41d985ad095d015e1cf848e8017002c02b46b1801621ba023c00b008d1a4600588588c97002c95445fd801630ea17fc00b05fd161600585848bcf002c2f345eb80161a42081c00b0205160e00586b08aff002c325450d801643b2039c00b00e5142e00585fc8a13002c94d44f780164ac227ac00b20b50dae00590bc817f002c05f434d80161ec214fc00b1d750976005857e8317002c366418980161d6a0c2c00b1ecd05fe0058f228217002c37a40ed8016062a06cc81b0cd9)) (q (ReplayFast.packedGroup 6 0x397c69e4a2d98ce30345f54a019ac631dc2288d6c8d1b1a3404d42af855e0c0c07649fd87ee33124facc750afa27d24aec5c318e116de18f8a9a83f716dc0fd4823a49e208a414c7d50bcd1f7e35786a316191d161ed8c40822b06043ef405f824a12ca003c11500be48a40038037189107668a28e1d1a5e0a2c659405f85ce001c4148037012a045402f804b11ba012462181d90c920b0c3a29049238d1d1608a8007006e481c62446b185221df2175c14b028203b20ecc007006e3f620e7c5391ff104560e782eb12d604544148007006e025462486e70d6248d208ac007006e017c026804911ba310c38b824103de08b4114826703b235344fe81151401073e17781ce87f3257457c83f915ad142e5b385cc839f001c01b805f009a012c64082c0800f001c3a281cf007247546248445080a0bbc28541cf800e073c3a2c3a100c91cbe516872f08ae293212ec6a304ba1d124cfc711133d304e17782e70e221924334496d947208d23dcc2c712d918f63ac886e835333440d445479e76151c65583c11825142e4b5800121621ee20e7c0011952073c32b850a839f32a40e7863d0e2e25ac32e80d1194932a603281cf088a0e3c31e871705ae1ee23facca91a4609fc6eb47b99caa34846828e2c8ee71dcc3fa83cb07ba32da0e7c1cf05de195c000850b8c7a1c5c32e80d1197a2f3c6648ce518ee3e640ef9124839f0bbc000850b003e237417384050136073c0d48c330b5e08d20e7c1cf0f71142e1778c43240e11f423c8d070e22137c949850b0885341e20a80068ebb1d7411a4d05808a077c30245a985fe16a2681c37d07612a260bf80e49137479c2a58a888183030444d4d0186fa0eda67cc4e321e1208e69c882317c516a6311915c86fb16a41be4cf7939e21ba679c26305851d4601d875099c323b43034ccd9b9a4572617cc2f07923a6214ec29d080e0fb4487429d92320fbc535424f853a4acc1274ac784fa0a4c68648119022157c8d04a07935e45724b5c2df179625aa4e2c623036d23b605d8888873302e492a400780ca0004563803b0732333438b863d071e23b417782db000d0e66563803b00be013400089c5140e3bc46cd8d59189a3b241cc8f98887b10f45084ac7958e019266dcc0504d93336388851f0ea249b49038ccd036d33462d785ab0135333627b82e6998b103449b4cbf89e211ca65dc64905fd30ce3338c328aff40242bf4257989a3b641e48eee8007095c201800284bf097c6694cab9e7630425e4c0351791328e8a591e8990b305411a4c838e1a0362640c6f1189131d627f883898e317144fa4c4583e6311262cceb319ca11647884b99805e2e625e4c02d00622f2261dc5771875315e2238f04989320a4621882e93eb1c345de49f393ba0c7c4f94881881a22024f6cf091d620e4c76848d793da235c1fc89f4988f1f541234b678ada1abc5b346158a721852003ce551c6e15dc0034c45839e155224fc54b093d310e0088fd2939f11144e74c3b83be41625f3d06d043d2f865f08be71a7e0f245ee4be787820f145f34be197c234dc1ed8d529867199417f81a897b334745ec83c51a351f7e0bd81588f2b007c3ca4625803e189200ac01f002916e600f85b88e2b007c38a43bb87ce0eea18dc31b0fbd272e19389ca86370c9c18d4847898a211a168c70505a1216e273885a906f442c41b48338a7620ca3f9c01f0fe51de600f8778860b180c18241238146048a2a4c0450a9130c61d08d2a985b128422f853b076e007429e8440972b017402d8b9492cf06648a84537888a259a1a8c3510a6d03f602280fc8d63053435843b99c5a38ec1dc8e428d63050c35843bf982e0efc71d47d185220a4c65642658fa23ad462e83d11de5047e08f8264984f3ac475b84571979308e640827f1af5228e23c847d09ce110a287c8a32209063e0c7850e98430a4c13e8d1087eb0afc1fa873094b30eec76d8c4f078a3a921ddc3bb14b129362258a4d1d5d301611a83010471300668f86051c51001e7218e55182e001c69046f98df240f2402c3f510092fbe16c82d71355267616b899c87ab2a345f783d51821294e2b891ce9323294c16382d713212ffe1e18e3c84cb007c132831297e715dc0034bef951a38ba4efc9df1f9e0ca452e49df9f9e277a5f6c31f0dfe3e125ebd145196634bc13f8de295332b8c18f8a989753465c5f24b438dfe470c7d642ed85da316477783d11d6109960fb8265062112362e8848c886f008c21b4a2d9d7a28b4756872e94b32ea452c8b4297ab191c2154bd3999a33e25e5c2e11b8d1ed63da810a944f315452249bf937e289a2c6c32b0b192f0e40d928c9783206c5ce4bbd90362d5c351810a860b0c14134407f80fe0eca5dcc3050a192ed61989218937f0cc44df4bb18dda1b224e5c32b0652272a0ddd13503752ea67528a5918652e9600f815f02c200e408c421197ce08446804ba38442082c5ff40838302020c39849d9864e0cbc4ec4395803a01fc1ca49cf887e284218dc31b065a273a5d0c313023e21cc187420d9b66309c1068d3092431cc401380ed01820b0a090c027234a04821e6c01d23490eee1ea83bb079a30b21cac29f124104166dd81051d2a0e54759457f8afe4aac2aa4b9980662f0216fc2d505be246a1c0c64f07012a365468e4507a2306215ac17f017e11e2080c2b50201) (ReplayFast.packedGroup 6 0x15f468587df127b013c7a847df803e1f7c00081e50b861714399824713f624f41dd457d800207942e185c500ba007c2be822b0d561adc21b8d1a8afb000402e81e50b86171469f822d1a8e10de2be84369a8f08b40008d4383ca090a69fc001003e01743ef804f0b8617141188d3f16df1bc493281f116de3ea269fc231003e170c2e28f65077634e635486b50f6a011c61f493d8d521ad43da893c8fbf0e7c20c43858d521ad43da80470709110e2398d230885179e2e185c5037e1f7c2f34d37871e104a40ac7792052253a029c053255a14e440a4d35967e0ba221bc243129e33d437884369a5305f42924937926e25141f78abe9a3b09544f7831d1535102e2058d1d1b1931060a28c409a47450423e4d1d9b4e11346d04d1b961a0ba2647c22d0485296652c829104f2323a4e9c8cb123a2464806890e92b31de4811894e861f0c3c4e9494f875e090211ec23d0c65250e4a189590982253a68bce69078a39d2541d1391afd228e7b28230856b0ad445145e78bce2a0a68ac711240e19a493682470c8e24f2689cf9d048d2bee8499044917f26a412a88be92bf2bec12a895e980f068c879881709da301a3b7c76f107133fe122841302fa441a40fc81f006633fa688cd0919fe34f475b8db9167a3a6a67fc60506c235447658cfe9a1331dc3028cbc904f3d9441348e391c60944129893092b706c40e3823d12b529fe12a8a7e8f7303743dc4d0784aa22e240eccb710390bde17b84031e59341612a8a86983f023c49dc091004d20e624f838d183e281a156c2ad03f5014e956877900a6090210ec21d1275181e41c809d0c0d340e27885968b53199433385a898e337345b882e882b3060c0be815890fb21f46384cfd880a090a679d24b0eb211e2664c2430ef2090437886ed075e02e49264cc5880a32fe1d78244995f01ec8d24c9d924a039439880b9058531c63bc8241030e33cc1d74c2b904a3fd465f91d8983f30cc8594c079e7a327437291c097b7243412a8a6284f709ec639493f9e7e1d6423a435799fa301c63883c506ae0a046ef493b927e24ec1f69242964b32bc67e48d18c0a3a8a2a6c6e70a991e2688d86168a7f2f6c3028c1e87ef1b9429f43cd87ee2342149cff1236d087e21d8fcb079a1e2210cd02504322c9469e42198432087c1e282931dcd27d64fa82e886af0d5c61549eb93d640da65bc149027e03b2492c00f225d16de2db8ae691a7234c18e8924995f18145a58cae92572ab412a892a98e334a46ee82811cd92a0e00f85c51505251e4f9860d15ca09544a34a838d8e1bb454148658cfe2192537c81f0ad2157c76049f395ce09544a44021897e0082475c9f311d512ee53a84bb14dd315e25c8a6e95430f241ed8e62953b0cac18c8a9c93a729c426989d293e72a8422989f29543315c75b4a5d896e133453e49d594ba0cac18c8aa08c031b946384067a36a45f4033430f8996135c4ea4067861e0c343008066995b219c5404af5881a2bd2655c4c1129e0954577411d823a12b22fec5fd082a0eea654c4cb097e29e2466c8cd22f932760b08fc716b523368da882490a323344284c819cce181467e4c75a2fa477c4124c218ada170c3ff87de958f11e43ac81fa93d72b1c70248cd984235c413c8e1084fb27ac63a827d119931d670782791ad927ae7468de3050234ba46ac8d711aa0fec4f54c718dd61bc43da49f388923aaa2fec5a5049217f457b4897912e27cc6b0829518e5288e83e8e651a5a225c83645ad8b5a3e3a4c0c91b05c2260245dc14511751a0e48d8a23142a438c4b944b38d0612ca60ec15513fd306e714844d1c81143605c850c935726ac16c898298330044598488d911a2422606ce4b183a0f4471a48a1808a22821f8c04517a5025e04c8097002e0fc24cec37d1ef125fe4bf899d123525064a08bce8c9b0a4c71a45d78c9a32742eb8cac8107061c0414bff82fa1ddc0ad49b197fe0b5c4d84481981a12041ed83dd1cb5120660d83d9183103ce079848098cf1a041a04c49a17e46d49394c439f9246d403f4c119e66307c73583df1cd12ffe48d82e1131126c616c89b08f271e4c60883d917fd310606d813b0016009a3c9ce331cb60f0471f419f833e1e4a617c61f0c4e1552402c091011e2012608ce2f078e389a607c073012930367198e2f07be30420fcc09500ee07e42d947b981b618ca166c2cd0f712fae7798c4d07be3bba56bd1351e4d281635d85cc890b10a42428d0293f315bc56b47b98f7227e2471c8e304aa28125c8c70f0d82147a5c6c6051c310b5616a8dd295ab2b5454646199ada359c2248d62844f0f0c7704225844e08945c88d24844f08945c682268c271864296861296870a4c70d497d850a32ca3dcc2d70f710b76139828d1c1d0b5672582811a3d0b3616a82dd059a25f256bc46b06cd2b566a18d2f051235b2546cd211c3a0a4c72c40c1818209b2112cc0f1a32089471143d587aa2a347144a5d94ba0c7c5404a95815e02c4703468d997a34f413f8dec8a13199c284868c94cb380413f8d5c94b7296c54a8a64953335ac673827f1c1929666f0827f196127ce14991d2912f225c69642a189aa0a82305c60b168524fe20392108e8b27cc198831d15390eee1dd8a590e8a30ba49bc3ed080e24da1fcc3f9127e25641fd8ad4927f0fdc206893e93fb2a644fe8b44949b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6fc07b82c3018a098c41484768a4f149c015803117c5149e639802d179912ce387809d243d123e4778b9f1425102e76d8d5b1b8a3be459e8cd4870f44ac000438599c63c342288f00808301040034375a3b20dd211ec1c504790c560e2863280cb220c4a1404180ca08ac00080410ade0dbc00f83150b8e127c419922b05ca0e147a38374870b036c662437581be0d1405b8aa4862b170c35b833f178614bc06f91d90b7a1f52032c0010ade01942e3801f00820dbc2d38833062308c48c3818581b6062a032c01f000201042b7836f0b862f0c8e8854d10d20ba41888065017220da032c3f7003e0b0c032818102f6061c1c2815f03090c461748f3103960bde1fb860680cb1534032423f9dde3bd42248eec80cb0fdc2c3860680030004003401b8036399a000c0010ede0192090c1ef1059033e8528147027a0a7a032c0cf00ca079411f822b04820124852818704861bc409082f70672481c08282e92142209424789cf08f224aa17bc0cf024204140f2823f0456090c3768241030600041a28315019e019402490a5030e05f437386f10242080c29381d31e5e123c4e7843c847f0794032823f006e08b4056894e847f01940908001046207c40f780cf03ca041452d89fb2049033e0328412815b00442f4408394de20c2032c0ad00ca0004090800703ca01742bf801d070e16848ae849f0dda1b9c378801f0746348c7128415043e148c7d088eb02fa45dc120822b03de1d148124065800202b42d0915d240e001c0f280ad0b4204841d191f500ca020c2bf920b22ed020e05685a10002001c0f2812123ea01941168c9b0aae457437882e91f06017400f8c9d03a60e3c101857f01ee42844e78d111a12427c40f8d3c80cb000409080ad0b42457464d855700ca08ac067800700ba0794378801f05d2020c85083990afd033e003805d03ca074c378801f071e080c90e824101460e1c0c38e2505d242844e78d111a1222fc06788e080cb04841d180ad04621054003805d00b60794378801f0a3607c411f8064843323b423940ad815a08ac6a18006815b001c056821903ca090c123822d02b102b6003821905ee000424f838d003e074c0f2805d05ca0c441c78243093e08b42d385c70aae02b40f78268815b07ec7b2837508f2111410188370aa202b4217882d13a614fc0448b2486eb07ec2a8882d20fa2382188cc330e91086600382190456350a10cc00703ca090c01c80070002048417b81e5093e0b947a3831103a60e8c101822d0b4e3d94259915d0b8e155c905911f04fa0864470431183a60e3c101918701c622241188445016e169c8ae926d062220b41ba42f7800e07942058001093e42cc17b800703ca04841d182e91f0617042fe849f216611f400f8243106607bc952920b045a179a2fec49f087e3f2c21d801d258a27ec1218415045a11fc2f3c82d2049170623c8a1111c2090c0f78a9d128e3a3217bc001093e42cc003805d00b60bdc47687b9223d12ce02d8ba50346105217bc00703ca323c00381e509660bdc20588a28967001c02e805b017218ca17bc00703ca0bdc205c22b04850bde00381e503a60484000849f0462169c2e3855704620e8c17b841486eb399c3028d2e85ef0e3c10181ef04320bdc603882d19010bde13e88e08433086420583750fa5048609082f71a15049609284b285ef001c0f281210b4200048ae920705ee34d42bfc05d172a126e0f8894e870f209c57b42f78242013c7d4412180020484027838d07110486000876f000e0bdc0f2812100020e1c1c782031a2a090c12381ef043a08ac1168159105a288a1c3c001071a0bdc003805d03ca0e1c41b8db71a250e1e003805d03ca447c34c8d871a250bde17b82e9070e014c0f782ab0fc110f64688d58870b007c8c3808f18810bde000800703ca017441b82e9167e0e3468942ed998209fc6f74121873e104a000c00703ca00041c7801f0b861714090870f05da1bb469b8105009e011c1c5849b13e90bb600081210b86171469b838f0fbe0412090c38f0b86171420c8105009e3d44685838f070a0bb2000c01f00021c342e185c516ae1a8c184406592420ba2000c001024208b401b80071ea2079400c894e80030484032800105ee1b9c2e185c5003e104c2cf851f0a4e2b3c35d817b02fa15fc49585c100c2006440e843c8b83004401c843c85ef048400381e505ee170411586c1048205f40c385fc8b8310441188f651afd04862e2800703ca0174090822d12b104865b7800107460194003805d03ca007c2e287d50bce048411589588243016c02e801f0dda1b9c118823f03e22e5409087ff243d04862e287d50dda04842ec8fb10dce170429186c702f205ec2fd927d2001170637885c50d76146c37985c10c0d346e2af90d892b321f417445e780ba2564811857d83e22e52297c5c30b8a1aac68d406580ca000400f857d0e1e001c0f285e705d1102e205852e80cb2dbc17b841900ca1ccc0f2824313f608b46bf4b6f800210541d146df803e45dc36f400196de00025dec01f12b92dbe38685c30b8a13fc00f926517791f7e387851f070b007c1c2457d8b86171435586b71a3510de0f280068003170c2e2800103ca15f421b8d0b0e1e007c1c284131a52091a21bc70f0002013c2e185c500ba0e7c28f801f0fbe2dbc21b47df873e170c2e28d388afb) (ReplayFast.packedGroup 6 0x3e0a451d0c50bfa246a2dec5bd12352286492911f091922560338041036d220e4418a7109aa2a02441c4cb09a229d2440cdff1cfa09e46ad48699d1a3a142288cb28aa3154473d44f59a6237941398e1e8423084427a8dda861f39f46588d2d1bc209fc1874849905232aa131c26104c520ce7298c1707b638b2418c4631ffe03a494245938abe435c2c94829896e133457a44bb8976297454084c114f1209e25c84d115bd12fe26584bf09aa2bca326c2850c991b7e86e86de903f3d94624481d9eca310a3fec39f19451f7e00f8c468fa3007c4194795836622ca34ec1b10d390c0e1818b6c8b23115c2c847898d562c9a342c6e30d091d9e26488b081af05e406b44bb897629c2206cb451102239a17bc90714a10af615e91d91bb5084615e8f471bb5083617b821104190f3646b88d5081a235c1e688d48e2b091c03c818318f11bce06e80db004d1a5e0d187148c0f272412a88c88443131c4e3420b84422fe410583c117f5160e07e80788afb23ec12a8a3c89cf03f4121407592020954525406780ea019c277407589ce01d4445827c89e71c3c270884889cf019c23fc05109dd062e6548c5714e101d603385cd031611fc0a2803d225a039438c887b00ea418c5ad8415043a27ac277447f800e062c033847f03f613ba23fd12d10f61734136906300ba01d20c5c06711ba019c0c5847f09de17341fb8f3d1bb64284174418b88fe019c2e6818b10f62d6c833806710f602e42e6854d0072139c277c04524fd139e20a821d0bfa464c41b447f80ce17340c5801f027e0524278892508fe011413e927e88ff02e41a642f797460832010ca17143e287451080211429062e0c582e90316019c2e6816109de0af41278067008a1a0a0c5c18b05de019c0ac81f1838622820c5c067146623720b2c3af0faa0912090cc011836392a033c04105ee127c033812102ca062c0d1847f0e2e07c401e808f027646942739217023a1b8c40b911e89cf068c29186e71e4a1ee45c78fd711d623820f8c2311e6e07c40bf8b9488ff068c0a984ed0462249438b8b9502fe08ec0f3418b82ca1d1417b824f031614bc20a8e4b1c361a5c722418b80ce062c0b2812102a6052427382310e2e079c11d85828317059412780670e8a048417b87170a5e219c0c584151c89062e0a984f30462036c2be416582420bdc24f80671bb62d6c05c8f4703de08c485f818b0dd62012090c2f7093e0e3403382bd0e8a04840d1847f045a0244297860702ca0ab2303c4ed11c2165e6ce8e5888ff11fc0d182bd02c2056477484ed0f2a11044cc88e082430af4101838f049e04842d39269082a155a15ec607057a165c4728c6c8b2f0a241438c7e88cf1f44693829518d50bde020859700ce20242e2801f0ece1c5c519909b08ce08b40a9803d1992062c0e380bb05ed119e03388090b2e007c2e287670e2e28cc84d874504060e3c1188789200e2e3c2338f370de60bda3c4cd21182e3964716906d08a60f1472985b11c751d9e2cb8067101242ec3b1ca33000d165e033876309de15342cb822d01220ab23b1c74515aa093c20a8e428e8b25ac519898c8bfb17f43fe8289051a34b22fec7fd1686347a033c06700822b5438b41bf971a3462033c041146606fc02080670bfa1bd620a821d0a1d17f68c389a32175019e0df824f123626340208067024208b40f78ca51c3a305c2f489df0256438c4e64121840608c48b084151c72328468f8da9167a392a033c98d00ce11140e98041230e08c40f7909b02421a3c72c8c171baa34840168789228d0af61458285051a32d2033c98d0082038c0288066837f06fc00342bb857a0aec2ecc6e5244106fe0208a33037e010424f85fd0242176490a45fd84d609a48bb89a2824301046ed82311236048454b45d99bb646244168a97123506fe0df85fd0bb11bce2a287f28c0f396470e8295194917f60208a8c8bcf347446945d98e2e06fc02085c5003e019c38c84b302fa17643b1406781c6238472c8ca50bce11440f780671c9917a6683898a8bcf038c70e8ca513c2095445641bf808217142e1801f131a25ac0df9087038607c4160805d0e6117060e582c08b7b0b844b145579942392c68f86f51c5101460288c4b1daa31da2a8ccd31dda02c46ac8c4d1a363bc229fc56f0ece340a12fc5a31ec62e8415882fe824b356477a825f1dd9014665988951a5d010607b80410e2200042ab92691976168c2b78c9b024a08ac00f883303ca0142297c91d04aa2a1227cca0919d5010610e85570002010409284150a5608ac1018b1882870c3c1278e7c824b00042b781430b8e169c64d8125008208c401f82ada3ba09144f480948287049407b870d24da1b1a092c551000203dc020856f0aae326c2e3849f0b46169c092871119760b9c29f9081007e117c8838ba102f213e2092c0010ade155c2e385a70b46127c1c6852b01ee01041189081007e117c09290bf028613e4000856f0b8e169c24f8041003e1c5c29782ad0ef113e617282690fe622ac6624125803e437409284f88aaf00042b780f7003e170c5e04551800203dc29f9081045a00fc20a84ed22ee331229fc00101ee007c2b7920712ba171c2d382308a5f171c1c6849f10664a9c00a43879196134c48b40f781ee0bba131cf35004d03de1c38041003e00042b782e9038620cc695857f0b8e)) (q (ReplayFast.packedGroup 6 0x192a342c02d1e4d19a60a190a48af715ec6ca8ed28ca3026447c84188263064404481308c7f49b49454633834206644c443ff89d61b2a1feca3d0b1628fa164c3fd05910fa61ff83e9147518a61e38e9a85930b2451a46259a56000230ec56f00010ff61fe83ff1495183e22f836e804321bc01045d18e12259a110c4d304410ad623e821b0ba20ad22bdc5770af6368a2f3c6e70dda1b122edc70f0d8917266ba81b68717011c1c545b98b16197a2cbc8711c2e35dc13f8cf08ad715ac76145938b260efa0d7c1af00b2009a2c9cd3b06350db62b8836c8b1f38bc41a8ca68aaf14e443f45538ae242d2248c601092114ae81c8eb2877f272c1df44ff864e0ca44e144f587b22d8a1dfc3bf137d1296252807e8977000411a44ad92e230a2255c4ab186a31941ec8c60895712ac75f83db1e2912ae1ef83dd1d71127e87c8628885b3c5c1408e128443088452243d5a1f23f14100868709550ea62b8913684f72964686827b1a590e062ed858e8257314c66c812b1d0107ae1d48748828707ac00381e500be007c07e838102860f5432386670b061a141c643d5828615b400381e503d6017c07e83810b921abc2a9849e8287017c07e804503d6001c02e81e5003e10b40a182e50c8e19a412388370e22000c0c38db71b0e015c450875912e9050e003842d008a017402f8067028612b41ea92770006121c83b88988973447c47544ad83d60e7c8b1448d9496293c4bc90cf145510b602f84ee879b0074216848c86231aec08f41eb80be001c0f281eb01fa18546894143800e01bc0f2805f00ce1b040a1833d0b0507ae1d1805f00de07ac188866516cd0dd653889830c7e29b2188c00703ca01bc0f582e5062213fc02f84151f62038c1e6872b06e90f36279843b13c90c46386805f251a188c37883cd0e2a1cac239847d246a23b20f5c4ad00be07ac256806f00be047c2779277062233da256c06f000e017c20a871902fa08660f882e8828708640a1449f8d3a090a0f5c56d03d50f565c885cc879b0e6443943bf865a27621c6c0fd02150dd693b84ef0c7a1cba188c0fd24ee13bc47580bb087e2cc435b827c861f209c57184c515b50c2604c803d117509c636684ac84df04f406f41eb90f618ba0a1c47d023f1b0403340d98ca2040a037c5cd00bf007c02f806f0d7a170c2e286b70286036402f806f02861adc360811f1862147c10e8310823f017c117806f0d82050c3a2883280df017c003806f03d609bc08f852b036e017441f9183045e087412b426f986201ba0f5c01f10720102037c007023e017c11582710ada127c1c68c9b00ba01bc1d185b919ea32fc0c38ac51b6e370a037c27122ba15b464d800700be017402d822b140e01bc3dc837480df09c4503844500be001c08f8001073e45742b685992272195c0e9822f0456080c1c7830f04de01bc0f5426f8fa60a2c68441eb84de20043e98c3b1d8d01be40087d30b262f248e485770e9a36fc7ad806f03d509c608f8001036d047e666811e8243112c715411f80be0c24090852b045e047c3a283be823f017c1848121073a047c1178e431dea3564146827086231d147214271871e31346ac8ec9005a431461d8ef082430c2408f805f045e0484188874507aa2244606827109be1c1a188c3f9049e255c30683108243127c184811f000e074c02f822f04060e3c3a2855702420f5495f88908623317c1e88eb684e324dc6ce852f0c1e257a08fcccd00be0c4408f8271186208bc492921d234a1d142a3430f982e3eac7164271882a0c4408f805f093e001c61881e7038a28cc7a38271068a205c37387b884e3017c222822b166e46dc1c7820300be001c0e9822f0e8a09c4187411f823e0002188c309199a0c441e687451cb2348414b8ca4879b238429787450b2d0c461848c31199a11f420a84df236e1114003830f10de28cc679430f80be08bc101838f17ce1d147164309800249a46e68040855b222c670427197b2181471a82811b9d06fe62f8c0905022f920c6c4b91959050e35e8040823f3d54020405f803e22542b6805f0286001c0c69117003e050c44a856d00be170c35186af02ca001c3a2818d0c5e17e40e986bb04060e3c0df80e31f62105410e811f180106fe00f8143112a15b402f85c30d461abc0b280070e8a063431785fb1f9a17e40e986bb04060174433838f1016179c0df42319f62038a0c6c5c3032e30ba0b2c83b1036040a08fc415043a047a0a1c05f112a000435185c3061215b400f82e91842445a08fce451c52111c720405f800e1dbc44a856d0c12007c51988bf02ca0d7429588af1862065c0f38fb92452016c02e805f0c6620fc08f9183055a1d2484085fb046208ec0a180c902fe06341878e8700ca12ec138840d10920fe2187c9d5061e019425d827110522a72187c70b13a9050e0b0882d061e0f340a142ad8c4a08ec312861d198a11c40c181871f72227a0b2c007117e1dbc02e81e7032e22542b6801f093e326c50383110fe61a740b2817d030e08c46db8c3f181e482c15643118ada127c503869d06210f3627a83cd0ed6103245fcccd1129065e0e381e68157065c055476f8ede2252385c70b1dde11744fe486780b6219c0b048b3837e34640ef8e2091630464501486792a2046404780c7172910f6669843d1d46113c77644b990ce12e453e48ab96e6) (ReplayFast.packedGroup 6 0x3f412247038d96319c361444b838e1c0a224cb090892211467444498502218a1e4cca7178e0f2464f438588960e14674844919b91cf639e83d107ba367a39ecbf5079e2fc2214c73d085233ea3c0c05f0755114e22a84528eff09cc1458c9519120e4c645476b84e60a2c64a474384e60a2c6444721851a33a2381d29d0fbd173e01c8b2a8b47003c00e83148937003c24d45558672198a0e5c339039514261709044819f033c44444b1834613b47ef90611276058224dc01d09350c5618a883685cf186c31085a305cd0f0635f834703de204a063c0c7096249f21aac5cf1dbe0f0477b4279910209ec1aa8d6f04f237ac1ec8e0289ff1424316445388a633a21acc4ff14320cb44e8420d83de205209ac4c90cea044c0c9878b0f0a1cfc3d387f1026a403c1e5878084172f84106820b0aaa0d62186ce6707ba3a2a0e5c1ef061a060c0e546d9993234820e2c1c5129d198e0f782328b032c4490a823888af196c67442638bf6098a15ac4650cc505360a68077094244f405f84a30a960ad2057c459015d112e1c2845708963c122b3cc270b02115478640af8ace02bc2f791808aab2a8468b42ff8aaa027417f86c88cb31fbc4074633985a117c1b7800f0022226a178c2f11049187e1d0821a8c1f0e842f0c0d72149130e26188008b9f0f3c3b544cd8e1e13320fac6f103e9171617280068b870d743dc43038d120c0a2d0cb5318e107e60fc809884bf168412f4013802632722d1c1b11889161620383ef155114fe41d928a8a23137c94044cd8cfe40ea265c2c7123d04c60508113074e04c439c87af0f9e0f8c36c87e886ab1b2c7aa83548983015c8d4440d8c3a171a1fdc2971d81019620683f9099a13040328acd07f62bba220cfb9245216ca05fd13d0942152c251844123ae02fa07dc03b01f5077e01a855f008a077c8e4905721a912de0e9800688bb00dc8cc445b8b4a12848f39249003a11042c2853d0d6a44e221fc3cb199d086e7a891430092012c10d42218442181a21dc18302fa056a215c6ed238a462a1fac1530d95062682f874903110db603b87fc866f11c41b642df8abe011486b916e859b3ec451342c19ea209be026833484c711ac55d4227816e09ba0ebc1d7102107d637282b110e5072e8348fcc835f183c22f8c18822f168c2e740fb809e0e7403040f38abe223c08640d79126012400680d7028a0a7a058c73314cd027e04f825d024a400c12e809f024a38b472b808f07b20f0c7298e3b09d20eca04fc25d067e027c4c6870d141e027c4c6825d059a186c31087f301460cfc00f87d524e21c347c483b30162058c21540b18cfa40c204fc25d024a0cfc00f809f09e249bc313905f0c4625ac07d80b10396027436480f30122023c0c283f513ee009a079c33f04ba13c482f8125003e340c79e80dd057e098c61540b1900a3cf4160409f8ff203547d889b112d6007c05880f308ba06bc042808f118a1cc4265835f12fe2e542888117013e086c0768f01028a23a20dcc2271e1506be12e919e81e7097419f843b01aa0cfc88f81b901e62f5c41280c5119a10fc0fa83f3035e3e0a0dcc1251fc606e462c40f39236049412e911f016203547d889b105be0cfc32d833701e63a346598e8b07ba41d422a83c3184a3a1c89e8e72866f1d0c6b681b989d245f47c5927c81e7196432d855d1f6218cc20d82030d1e04a40da875323fa1dfc19b84cb0bc20bc417087e3104a1f343e38f8b08b6261407981b881630974092833f1cce1174058911f197a0a1c48d852b23f9117619f825d0877024411c40b19e9a049412e8eb524b20cfc7338eb301aa3ec44d8812901623f4425b82850a5629ea06ac9ab17de0b8448d40b19d56399c4d882df040634f414281b50c66246c3aa87030cb61cb422e803101620b8406a43cd96222e5212ecfb100be1044003805f024a00043938fb100be001c79781250002170c2e2833f003e0f3401c886d02c2097457e88a2879b0004030804d03cd0976386825d19050496092805f0a7d049619f83cd024a467c89d89e90ae21fec30f87f3000d0f367aa8125867e08e419f883913763ddc93786cb0e42054c7d8868f02521fdc028843b049e04921c1ce25079a0e0a29fc53f203520e63728a0c9067017c11c453f875614fa3fdc09106dd1c962b28ad68d43007c0088019225a215a334c6810e4916ae2a1853b20ea22a2219cc8d0786322219ac1e7000d087e10085430b56062208fca570d8501fe7c8807f02b5015e2b780571066047c4498668823f17342b6856f00ae050c277886f01fa1064387897b0ff649da02bc4130b9a15b40db811f1066026402b856f0a760ec45344057873e10542e6870f0ada06dc08f852302f21a848d2817b00ce20cc2b7853d00ae1bbc4bd40578b9a1a848d2801d1eca0cd4355821f1f06015c3788432906723e420a47fb9422273c3ac88250ff645f2414c1b722bd209e3ac90f9214d202e845836685570aac553480182263e6a0f5c6bd03d51fae27b8b7e8f1b1fac3c690c081e303c494841698b4a05a23d1c153230d008e7d887a28027004c01180e48fa7362c61b8d908f732f245cc470b8e163c6a3c0c6ff0d3d1dbe7548e99078e3a923b5c3d913c51d263738bb08e171c2c6de8eb48e170f6c1ec8c5c8ac302fc2b046c589be10a442085230dd61e02343c10b0562))) (q (q (ReplayFast.packedGroup 6 0x18c7d886c100ce1944058cf2f112e13ba039c02101ee018c03989e90d8e1a0455587ae80e7008407b80631f620cf4355814b0162042c343807302861944797897509dd01ce4618b7700e502c601080f701f900867d8802100aa097403480fd05ca1c3403184ef016246a42b781430832225c4ba833d0c9502c67d890630c962f7a034c0450005008602a82e50e1a018c9038b9d107227fc323833f067a055c27484f10c963d04010406380c600a402a8fb103ca01a4365926f0bce13a40589007218e14ec3e591a3049101a602a80630176079401c80b302aa0ba45d68069002502ee5ce80b3983a20e2058c243082a3052034c0db106d018e0318069028602c40a3813d016603b2058c0b100d2050c03190a5016632dc2a690988167012c85240b180aa018c1728b9d07ee191c2788149027e455c2f5406980c615bc09291a90f5d018e00f80630eee2e3a031ccaf1f62050c7978419030e000418483bb02aa1aa435a84ef071a27ac05c81f480ab237419f809f04ba2b24177402f803e1cc2014c15107e9009e613856708a6338a005c4f5037100160738029000a1074005803700c607945a08b35004e1ea42a44005800a2e2a014cb5d01ce2ecc2ae800500162e2c20e8b35073e00d40f080270f5a1d5c79381731692080c1428b2101622daa013c00b083a00145c5836d00d22e5a007c01f017600f48ab8026800b003c0058037000a00a45d391211641003e007800500162e9c5d987d300aa1e7c22284550f5600bc034c3c3075a2edc10b8b4e805f002c5d780bf172d003e5be80290ae200140058f1f08ca2e9a002c029000a15c48e7841c800b2df40058005089e111c59087a3175d001600287910f36003a002c5030a0a00bc3dd80690842107c002852d06c20e3c0058b2116aa00f439980d70f2900be3df879d001f1f4c5d9400b81ce003c0058b8b005e2c842278055176500be014841d016607b40ba851b04362e9a005c029083a05d405981ed0846146428d84a5001612640b5802e84371284251856083db2ebc07383db161500be073802f161505d620a841c801f003c059c0e7097a2c2a007c0b3001e05d20b8c6c50dca05c20c0c4890bb2122a007c0b30052003c23481810051003e01485a503da15b4059821b0bf2359488a84a70952007c3da8af70336326c007825d1061086e01480b3030107b62b686af0b8d06062d2856d0526171a059c02901ce2c2c1ee80b3176d05d60738b0b07ba0f6c5df41718dc610a20b5c6bb00dd039e5be80e70839053627183b281cf294c01440b38ada2c12034c5f30166039a02ac39306f617c2019c423156900a602a8b0b006610740148445218d00a620e8033218e01a401980291776140c280814d08be2c845db8baf078e1a4c5cb845d0dbe2cd41018129059a1f720a6c06908ee107430f803280d31074307803396fa01a40198bae80d300a41ec8bb680672df40348033071e086a019c029176e01a400f803717761e8c5908033161e0f0c5d38b97029a1b7a034cb0b00ab107417e83dd05fa01541e28baf07be0bf202acb7d089a07b417e82f1177601545c992bd0f861d5c1ef8b9b06f22c748a68b2c80ab2df422681ed05fa0bc45dd834f02e2015483c806902d60f7c5d785050a02139422d416b974e122c244817503021bac2578379164101a61a7806921921b9436240698052133417e80850a0e14147b28acb0b7e08d451b40558a0e140c2828ac3069e141c281816b13422e9c2f692bd0f861d5c245848902f61b94327852306f205d45898b1b005a1f048b98069162e074c02a8b1482eb4af43e18757229a2cd20b8c7a50f421d5c7ac92bd07be05c45d5914d06f22c7a0b5d0d30a0614045588a8f081e2bc44d682e3171605ac3d287a10eae3d648b992bd166505ae169816b02ea01a485590de88b72bb42dd8aea889b0f2c17e41ed85fa0bc40f643c596fa18cc1e58b9683db07b4222907880d3141c282806885e300a41788bb685fb00a45db42f1874207b61ee8b7c82e32cb459c8633166500be1ee8bb6805305c45be8029005e0f14585402f972e10742d2802f00ae172a017c02f02e330c420e402f805e00045ae834916d500be0008b5d17660bc424b83c507b608ac18b8001089a080c2da8bbb0a0e140432d802f165a2ce42d283b1036e2b0426f8ad2805f196c1ed802f0db605c436a828d08b6213c320874d0ea614cc7ad87ef0c261a7c40c877505fa07b45a742f1892e0004226820317762e0c5ac865b09ba08ac5948b47005a116c42786410e9a14cc2f68b511eb607b41788b7889bb2eec0008b5916c20a244148b82899f007c40d44bd878a2e5a24bc029161511360148bbb089a2df222dc56903ba1a12226d2c11616113422283c5172e116c5d3437b8e3a0dea166c7550fb61372014c2cd045e080c31480290f0200043fc84cf097a13ec2fe877d0e9a3d741d69161092d1fe602f8412859b17348b080450132140c28082cc8fa70e4c1bd4629808a08b42808075045a23e482641df8bc6077a27ac4f50c523ad20dcc1b91d611cf639e87d28a17173428589528ecf099c8a7826889ff26bc27f419183221d9a24ec41b09391fde00082388fe70cec3408f210d9110d60138435114d1fa607e91dc8fbf1f7c4c982c713051f7e16b82cf14a91f1e5398b8715c91ee618086868f5f) (ReplayFast.packedGroup 6 0x1bbc1d987970e3205ec7ee801f09d61c3c08a88a906c615ca06bc01f09d61c3c08a80d712f505c626f817082cb2fdc370416380422a120b0c3d718b5056e1f4922681830abc06041599772042a0a4c29518f904fe2498f7882370084071411984162f4c2a34117882a045600f805f0232050c2b78159027e1304037819b10ee185408b870f0216045408d872b140a474407f84eb035e097c02286490ece15f42c9886882371c3c08d413f80be046409f8142823305240db805f00de1c3c07f85230232147a0acc02100dd052602f806f0e1e047c35d85230233130408c413fa2562b3c2e6411f8e1e1aec28f411b8a4604660be87ae822b191c4de40ff862201ba07bc03f013202543c08b1081d3060c5ff40e7979a32e41ee8cd880c300ec137806081b30c2c10040d786c622a202ccfef00b210d2024d0dd00960122063cc7708b235b2062c4310c55012602482ea817f0a2c39040a786aa1dba04fc1ef09dd01e6065923a80e71c3c8d940118d7e004435e80a722120c0449f86270bf6018c3bc82b900f1004600880fd000e01e404f82b100e5027e35e809f0042173c2fd80c503661afc35985ab002209ac4138045003a2f4c4b082e9017d031635f86b30d7a1a9c2fd81b30c42031427b8079226609ac413881b060200741d985b2818b03f4008c5fb067609b4008851506761afc45a86bd013e1c1c06140bf876e0f22053c5fb014e09a405f8079057215c435986a703662c3401087d1068102fe2b885fb03661f52058c96905b2258a053c0a70022145405880790bf6428c35f80a7018a03a4130801d06760c042b8809f004206cc31191cf159e02fc1818600817f19542a183b7043a083c1108ef71db60f2c62740b1867603f2053c5fb04d60c042b880a70bf61de2053c33b057203f403c409f8042027c19d8098813f17ec01090da80e70ae40f34063803e1f52010c0070042029c04f80b08043029c01080730d7a1aec0318187061227a2053c02100e61aec35e8f37014e02c603187ae814f008403986bd0d7605842b686a30d5e029c2fd8f3f01b21a72053c0730b4e008435186af00c6007c85c8201014e042c3ff8924814f169c2b686f10bea112c34e409f804201cc2b686a30d5e007c55585a702ca42e42fd869d038e03644354005800a0e0204bc005221d01f600280a680f31acc353810a80e7018c02280791f6201cc0018fb100c601d4010862318a21c140228bd309de189c21c8609003e2dd428b92190fc60c6440682d100fa09545178a431456418c0fe88aa80fb0084311862700c623f447988f501fe418c0fe8fdd12dd01ce03192271f620114164802100f2188c628870517a613bc03e80730c1201d490c9041062e0c643f1905f101a16e41688903145e25e451590f50812046c84280c9010a02fc0ad4075808a01d203cc07d00e6018c01086091f62027c0228079012e02c418b86b3021618d45e9843922fe3142058c04500c601e45e9802120ea027c03e816113d207c43d782e91eea42e42fd80430c5d025e031802120ea1a9c340816113d23dd43d7407980fa01cc0318021003e1c34310861b0cd201e433e844b013901e603e870d0cd20084310807300c6007c085809b09ee1b240b1864703ce192c0268079006e025a03cc09f00fa01cc0318021003e01e4058811910ae05f41228fc503fe031c41740b180fa00ec385409fa2ae429404f81e5013e2494031802100e6007c02e9077217202c43108665043e090a058d0750402090a04fc1e700c600840228197124a455c03e801f1f62070c2898f4d013e1c343108ad11076062455e823b0766110204fcbd30006166c246407d813e3ec403e84150f95027e0318875225a00dc7a88b9523f201c43d74079822a1afc8d5407381fa018e04f8063024a00047d8821d082a0cfc11985b122f5018e03987c5024a00040398021067e08cc3108cd100c501ce0928001067e1d240928021003e3ec44048243048e27a43bb8f651fea105410e8c5506aa09e40c58ea480c7256c173405586fe25ca010c0550042027c07e40558042027c03980630042015484281c313fe0fdc19e807880e7018c01080b100e602ee386811e80e702c4039833d0042027c7d8898d0176054484d8eff00061a0c20a82d481772634039833d0042027c03180bb04ce09a400e86a10a96227205dc021013e112427740b180e60cf4010809f0d6e192c058898d1f6210540108fb12542087462a8e3905aa011450d40b1804206da039c02100c61b2c1fb807312a6019a039c021013e3ec420b804509de0b242fe4063937601cc03180211f6208742fe84ee80fb13a438340738042027a031cfb102aa0cfc01086f509dd00867d8806301620cfc19e89bb00421ae4356821d09de03f43438974804302c419f80bb00e600840318055175a01f405fc17d2456091a03ec15b245601f205dc0b1067a0cfc01080552456160a058c07300c602c411c8159017502c6039806302c200847d880f700ce3f0c058407380c601cc19f833d02ae02fc03880d7104a039c1c2927681cf230c23d40d780e60cfc0318fb1008a13bc0018bde817f01cc19f80bb8042086402a407380e61b2c05d85b100c63ec423f812500a2093c20a917a817701cc2f3802100aa02ce82782e880e70084031805501ee02cc03986b713d20862059c02101ee)) (q (ReplayFast.packedGroup 6 0x1c3c0a682c501fa064c51283410d02042c00a84b509d6138451e8a4701a604cc39c873b0f9e1e141a590450d9e293c26186471485005609d8a4b02a6053417480fd0e1e042c04d86450c864a2c940918300ae05f400a4153944a054c528814d0276292c1748979120643c409c860682a7294409d8a4b02a6138c523867509da28f44bc84b5144a18448df41538c0e28ac0a6897901de294416292410f0e1cd40b38a24829b28ac4bc82cf008504ee4bc8a2505ae04ec0a684d30c0d053601084d114a105160a28606827728947b0813b236105160108a5082773d84010826e80cb019422440a581320eea032c0a5051a0862005c70b133a002a014c96b0085004e00380130386054c01490f105d1004e0098029882a00a201ec32b050d004e0a981450a461b948788065011e001c01e82e9029a004a032c0290c1e00842e6803d2332054c005402982a205140a9802920c2007c09d829f069a307c3f44029851e051401e911f151203946c38029004213f40568f551f3a0e8a014c03d02a241dc3748293005209f43f2402985260a3c01e911f02a241dc374815311d64204014926d238a0192149c28f007a447c0728d8702a241dc3748153058a27ac11f8374851f00f488f803d20ee1ba40a88153004218b413e88e1049e08fa032c06510a2093a144c23302a208d2143c31f14bd09e61868c2484eb321c021426f86520c9c303425f85ba1c4a0adc32102b505de199817684bb10342e641c5801a0712098c3ef02610946200858480ef01dc233402b8b8600aa117c781013108b60088b5284430664284421f8ae20ad210dc7eb021500162ef80048263131c09841b180f60e520d4c1b10351056643982b902b1086613b828f18d102966748e0f04ea1122046c77f0149022e0458905011a236210bc4d10df9083e1a180210681082e5e589b705b2263a100c4611a81071e145897c8233173401c802101be008400382010386026443d8f4709de007405b8c7917121ebc65780e3003a001c10081c310f63d1c05b8c791712011401086070652071c105853b041e3d5435d862305d20462107c01f1bb612cc0d7420b803e172c617856f06ad080607e8039106e02e438a41ff899624320fec193033a232a0fac2d712d107b63ad847283c3061c57441df848e0acc07641d184aa2baa0dcc6eb03a2143415f41b381c600844d741098a72151432285c880572f245ee802b18dd01b60d9838f008a04240368a4b05921e34916406d8366162c0364109821206e40d9860d008a2f4c0cc832b22fe01b436b863b0b161be45218171098a291a0dcc1b30212011403682a307f906ce6288109836604240dc84b521e106e608481b321e649dc30880d106be300c86041b383660e3c02282d706560b2490c41b3800e011416b90c10f0e1cd448080f120ca29045bd8a28821301140848606835f011400184ef008a06bc194832b0c0e00840c441af80ea06ae162921881b3001c07e82e903e2070c3f086530146090c08585af01b1066e02288b712f1065e7b287ca831726340214189808a0bda0adc111213905362f0902b01b62e52049c14d0126056c1d08b851cf608748618581008a0dda0adc14d012606242098e7b218601142c0815a831308742088e7a829b34ac6188e7b00be04540344093829a41e41ce83a1071e00ec7448e6f0aee39ec1b7857115aa024a0a6c18901c6062483c83a1007632cc7f9814c8313062483c83a11a8a087473d40939a5e3a2404982de831341e41ce83a10076062483b8e7b1cde3a242bb8553196634bc018838f00a21f620c4d07907420e741c7818923aa038c21b81d30af6008473d8e891a5e0b7c316827c831341e41d0839d071e32cc73d8e6f1d1234bc5eb8577110d022e044808b0c0d06064998255156d05d64b0871e829b2e1459741178c5a3674674407785120a1c6744043808605348e783351a4205347168e5500ee395c0ef8e37073e4ab203bc14d022e053403b8651182e38b403b80430b9616947d5414d829a05d4716414d808644dc0228077029a000c721414d822a395c7218077077a053422e8e3a82eb0d74721807707720f4422e8c16829b395c60b804307ae400c8e78e4280ef05d402180771c5a473c01d836f226e390c861805f1cae0f5c1de8c1717fa38ea03bc17500ee395c02f814d182e0f447c3414d80be080c116822f0bc234846d58e1d194a1ac43a68f5b0356458471d407786ba16d41e183d9200638ec7298077029a1b7a0bac415043a390a090c58f106a04820b9c8ad04aa2cba081c9a902060b1433582e1133e2b92081cabf128a02841d283e7071e06740b9817515b2040c3c3878b0ee21edc4d483e307c21b741b882511f060c1c82a8a8a82e70c5c0b989ef1f62207c2db4175957e25140508f65074a0f9c0ba87870f161dc43db83e30ba6197412181bd0386439c5454175928a067455f80a11eca0e941f38fad208a0d2c573865d24ee2b94369870700be1e641f184e10fe629cc54587b30e6e2a6a0b9c31706620c74573881d1535040e08a801f1f5a41141a58ae715ca1bdc38386471056040c270837d0a7d035e0b984eb02ea11d438c817b1fba035c08a86230e1e05c40c08f83090a002a0c0c98d05d212047c8879282eb1c640bd8fdd02e6035c56784eb073611940c0417389d63ec40b88115230e) (ReplayFast.packedGroup 6 0x2a9c8f68aae81972f6c0c082d90096067412a81351572183410a83190cee1be425a90450f061dd491388e3017a070c24d8259104a032c5af8d9713ce2acc0f4811d0856090a09ac04b11c602f40e1825517b60604010819304460bd41558aae817b012c12a819d17b6060416c88e303a62a1c09a82150632096c191904515721e1c3c18021053e1dc43ba8193054e270417c80bd060e07a40298dd0826b012c12a8bdb03020b640428123824e0cac55c404b97b6060416c8c63244e012c0918127126a0cac0b381cb02ca064c49781351461059e0c08bdb244e0b640258123024e24d44988167000215540c841678302012c5ed922705b2048c09389351262059c5f4833903230d6c0c94167815a27c2093c29f0085048e0c0804b17b60b64147811180420a52025cbdb11c6012c51940bd84aa337c5438c63003e2f6c3ac8329146202143c3821504d2099c3b889c10a8a152c29e8019017a2abc1c484908197096418e811121de1dec39f885e810b489c4718255033a07bc0298167032602143cc8a8701962acc093816516762f6c3ac825915720b1c37f834b0f0e1dc4848840f155d032e0b381930226095491380cb06762f6c55c84c905e6088a065c49302ce064c12a9227155207bc0ce812303220c4c0c182452316032a0c8c1ef0d022ae437f885482cf09549138aa90672494c8f081230d120edc55980cb882609446da408584aa298c0c082d90086318c0c082d914621e1c3b68129244e0954000925115721d74306808503222acc0b2825902ce0a6a025c001058a011449888f711c6070c172870900960604111892324a2155449a88db03262bec306828301961f2214cc9350042233a025c931058a0114384831911c6070c17289290302088c2ea82210f0e1e2c3c187850eda1edc3ba87f10506012c0b78111119e008449a860d0cee365c04b82990d3618e431b85650bca0d44809428383320964553892d0c762184141917e809743bc0258934853f0084000922724a20b1414ac19300fb01f4111423f87da0f9203ec041042a01f40778d04842b09545494041923e010449141678196088a025c021228608fc000922724a2000491382e9015a070c0b3878f226e012c10a853d0de22552149c2e9008501f6065832100f90a3e48f8933121a248c19189348447266c12a88bc825f088c34a812e818f031c69e4287868a20b4659421b884612941d99249094603b400b801d043508fe4bf8042834f15647af8724805b00b421b8ea31eaa010c77a90c5036e0a1a09fcf55036d00b6751802d1eaa3bd2016cea3096e0a3c14981a70b2a00043048ef11b3637f46ac8ef31132156c2bc86311dda0d4c2f786091dde08fc34983c70c2e17dc76c8803005a1ef43a58c4d084a166409f4293800202e4318853517d50a3e30481b7218a010c143c85d1ab109de3ae834684bb00e43ca420d80be0f3209dc13b1365081e106882c83eb0b644d341bb94be42dc53d419393ce095446740f581ea34920b6c28b04e6325a0b2c1ef166d056e009866e829b343c13b8d6c8287050c4b182cf1399050e16b82c712c902c62de80b105b607d2097c565037504860908ca4820708747c780a681e3282c06c8193020604bc34780f10f8e18b40718b2f19d104be0818ae50e0a26a44a280f113de2b9c5398b2f0652059419d8a9b022204ba081c0f102062b9c0ad89a901e227bc1728a7301c62cbc5458329008232cc19d8a9a820726a407889ef128a04e453940f1935229cc0818aad128a008457386ff033a0cac86082d70f0e1e2c3c187350fce1dd407890e915b22b840a18ae5059616341038a8b24f616d40b687e104b215548778a9a8287068c87581039352050c5708fb104ba1f1c5738a7321821e143f8832b029a2b74271924516021b8c081901484bb49dc02f814315c23ec45738a7321821e2c3d38711248a2b7455f806b0aaa2a6a0a1ca73126e31ec0a141ad8aea47120c9c9a905ae29ca0adc0e3165e32920a1c02115cd04be044812e8083044416b8193065203bc12d82a906961b3c368839102b500060a1800100be06ba000c0410002449c0d685a9008106b6020800104ba050c0038465088a27e419b83ab0ada074c797855119a63bc46268eef1ab208b454a812d0abe201c5a54001828600040d741a7834e06b46864041828601040d7425d8832050e143853b04ba0a4c5678293050e15b429d825d051e13cc30e8fb10ade050c071927720fa28441ac84ef22fa0dca149c2870c3a015a143c287052646a43d782930b9a1c3c835428f851e0a4e02f8624851f173438786c10a3e0a1e2098c31028509f618d8681077d045e347811684330ccc7f241c18e1a283a0c7c0e3115a32920b3c4131909054e11a84e6828b00e483b413b880e2312067c0ad019d04ce2f180d9808a0052069c5651ae5005609d8a4b01a604cc0a28a43002a1c3c06c4015944a00540a9826f0c0e0514521897901a6293c5288347031e05948418a4682a70514521801512f228940698a4f00422944860832b0c1a1e143f882a3147a420c523814d898a07020a2c979033228940698a4f0c760bd441e8144826728940698a4f05b2010a069c007002a25e41728a2505ae010a00ac13b1496054c7d8801501a625e4512826f02ca13ac3af40d385d2053200ac3170276292c0a98fb10c0e)))) (q (q (q (ReplayFast.packedGroup 6 0x44643868047013619fc332804d00aa002a023c007009a186c31086230b92133c7dc8021008e00dc0fc40478c42188c0318367008d018e010862301c6017402a804d0c361884084851501863f6c11a8045009a02f47f58014808f188430d86230b9219245ea8fb900aa0464010804701c602b408e89910242050a02ac61b0c42018c31086a50e1a042c267864709ee046c06280550042001c35f86a50d760174049841503f212b4270851b03620eca08dc4130189013e0a0804f0035011e386804723d1031602a86bb0d7e0464311802101c632cc5c2853680ab188430d80630c461a9438686bf0236188427b811f018a026c35d80210296050c19680548297026411281748237046c35d8623004227840b98fea8237188c08d40c58c421a94386809b09ee1afc010826f06320ca408f80c513b505061c7838b00350466311811902461c3404d84f70fbe010a091c61b0c42018a08fc4f702162e840fb84ce8233188c47086810d4e188c010811901c6019a08cc3190652277208bc04d1531045653f8916820b111408b40ff85ca267a050c6e30141034e00991868197009c61880d3019502be0e8894a814b100c10b40a18dda06e2045c18304e1020e000855480df07c4003406782e632ca030c8c5031d014e021825f029901360308067000201a40268ddb019e0192026c06900c234ac0418001036e019c48d86d900a601bc02284ef0e2e027c519822b03a6079c09181b5009a00f43a687550ea6162c3b4872d0fde26348528e311cc2375c0578ca480df01a4020405380d201040348d2b00a50186034806f00c2009a037cccd0ada009c03790fd193633fa033c02700ce022c13580010bfe27c487b80010315022e0568069822a009a033c067056e0ae40009205000d019e000833480c3104c08f4057909a394a013c0670042018404c8069004e028407f80450006022c02b85cb0b4a29a2045c0990002010c62680a5011605a4677406980ce008401380a100c201a44258c31045e03fc12b4027804e018400081b70c461732033c0610b99009e0309277000e02840008105036e0174033811901fe12e401341198002010c1c7835d00d230c4840839d1ab200b47788cef1d92149c05f8c3a820b018408280a102d601842e68061008a008430380751fd2066a082c1eb0231028603085cd00c200840508f2f083202640228041189a00543eb808a8143000400381e700c210642858647202202842b789c510150186003805f08320004082805f00c21c9c9148bbd036e15b47978a82820b00040c580010ec5040e48482d7111903161638042816712ec0008a38814f115c652403d807a058c4f0409180b208ca047c255118101fe04c80590002160202cc00700fe01c402c86e70dca05040a5808f05d2077c0e1820f030e48bc273408f845202ca03fc0590e2206bc11486e71a8501660388157246a01c40a580c502ae0814120808f012208a40098001043a01640f28cfd04862bfc9034059814e028403f85ad00b227ea062c07100420594316824b00e200843168241011e02440a081570026052c0008525020a0bac6e683af020615c4062416580e209040ab814b031a0714292807106722094047809104520114010814102ae004c00082e91e62012443e89fb043a09c42b9836302ca102a0e2c41523ca01c20c6c18d00e200840ab8013029600042cb923512ea14941fc895707a608fa0c6c0710482023c11480210282055c0a5829d04a21494777818d110609c421781c5042909462918414848301c40ab8fa1035d0416048802f05d101260248f50812b07942bf40538826014c0824071806e025403892a3086e090211fc60d09f108b68ff8efc803f007c4584223803e0e0a074c01f01d1085600f8c1e80b3007c02c41ff803e12c20f1c01f05fd072e00f8b70837b007c3794193803e16820c8c01f1785060600f8690813b007c04e4177877e09f4364416d85ae26020b3c24f05ae0faa07ac1e302da03d20b2c4bf061d04860908c3c826f34040614135a022079a097c4eb0e0504b626c8136824f167491f4123952e0092090c723025a27b208ec5d722d60482088c571045903be339812f0ea614cc32c406987ce032c0698f2f07ce032c069805f00d1034e08a8acf2035032e0378d2a817b13bc0cd80d124ed028608283a3008102162b480d280fb299466b404b83de2654929404184462f6c03e808511c6489c025804103de1e640ff8127126a44443c5873f0f0e1dc448f80a104b2072c0b2819302ee24ba050c05321220a9449681bd0482061c943404180fa0214498804b17b6238c0e98923063201043cc8929123e07fc2ea825b21521e1c3c587710f6e270411180ef054a0aa4183816f047d02160cc8222808301f45ed81e9010a088c48f8923033201040508298810b012c06588e280fb012c5ed88e3033a0954042821500fa07a405e80cb83860b9443640bd950e0b1c05081111571028612d82c706320bec888407d97b6021410a831904aa067402588e303a61e645548a8701420b1c12d807d13ce008455c8677222244343c3878b1e861dc43db86dd04460a9418383ef07c9021612a804b17b6489c47181ef010a1e641a481228097489c471804b017a070c06581ef010a090412183170306411a065c8e3017a070c025825517b6060409a8ab90196) (ReplayFast.packedGroup 6 0x3ec40398061005213840508ca5016202ec09882d905c2261a019c029002e1afc012401781be3ec40398017009a015403f804d00f1005e06f8085000600a4270851b00b2015c03b8033094a0ecc4de8016810b00a40238059000601cc270870f0a36086c7d8804d02e602f203cc1730ee5015e0268a6080ab023c014c05500523ec4053805f0b0101560268029008e01cc3878fb10d961b2482f85570cf6078c2b8817701323042014c04d014e01e401487c5019a3ec4014800300e21c3c03982e90a4605ec02a86c3218e1e2202acfc100220b0c0e586f10ae2030c7b28248805301cc00190c700aa021402180730e1e035c014805701a900a6021802907e6263206bc0430052004415d898c805300a402a818a814301cc7d88172813b03ac48d40298e1e48843878029057e004436180a1004a029a014c649038600a2042c23100e713ac042800b01ae0b144c6896b00e600440e182ba80e7021400580d712d62634162871902f6013431384eb00e6417c2e0809c81af029c38c8179010a013406b84eb1f62010c06f80e122b203a48bb8059033d03a602684eb0e15038623a91870dde2c8a06fc0a70742000a06ed17701bd029e2098002810b0134275870f0d8619ec2a780030826035c1d0844280af1b0c432872e80073ec402b838f159e038c2cf8b650006026486e917700fe40141018063004a010c0e98751040204ec21e400380ae2d942cf8fb1159e038c02680030ea2009460981e502a6468c3e5400380ae2d942cf8fb1159e038c0268003000e07947c691a302a5000e01280031f19015e0268fb122862b3c83c8264804b009436c81b7008631dc452891a804b01a40128057010a0e8478e408598b2178c0ea4057804a010c05f8045036e246c03480850086077405f81b50e9e3d5c1c78275014e015c62c916d0cb6034476b83cf073e121a02bc069010a07741ae83a119de0ef402b865b01a1015e7888ee30b2211443198f02804b01a404280450086077405f81b50e9e3d5c3a987ef071e2c1c06e8025014e00c4788806904ea010c0ee8085008a06d43a987ef0e9e3d5c1c78b0701ba3acc1d08cef1e3a0ef41e980ef1dc6015c049803702c1009602180bf004903761c780d10cb614c48ba40d180d20e3c78985e322da3b5c1ce8eb6814f029c67240b787f63302057c9391046075c39e404ba2ee038201bc03702ae2c0a006c02103460134297804b016e003406890f30e224a04057924502ae1c1c05e400d891e06240d180dd015e13b440b81ff20c21b9c006831481bb062465983490632329404180ec816f012c026802101ba055405b40dda1e203461058292816f00840c484ed226208e2025c0210a5e013424781890386126c02580ed010213b44fd8319015e02dc5b48155047102de6598157017902be0578255118e03444a440af936a0344078408189363e8437286e7039a090c12381e104ba27a4114843a803b313476c83cb1de5000e01086df0006139400590750d7e008405780b70d4a1aec1da801d0102464423191c7043a08dc626827b255d000e8d186bf0d7608cc00583b120ea13c4235846f015e02dc35f86bb013201143038003189a3a8c1ee812a816f1054057c6bb0d7e023e27091a3094608cc3d7407780ee492203ac0d300df01bc03a80e280ef138420a407588e211a4237806f0002030c01c86ef01be02dc366406f80de06bc00080130472051c09e828900ea036c2378471018602040c0406f80ea037406d846f21e63e8417486e705de0c5400980e900dd01d6010862d0cca032401c912101f201d418b815521e206bc19c821d087218b400382e5058a01dc0939219015e2be454f910d152101de0d58115011e084c2e840758026000403a8239004218b407e81af19f213fa03ac0210c5a19940a28667124a004c0008f55258a34045304065808a08e40328607066601d40d7818904fa176a03ac2bd007201da032c32b004208e40c440538472013e022801500ca014c026819b031216ec6998c5121e6013c3034065835e0192036c06d0081019656a80450006019403a88790a1d01d60328075241211f203ac1b7009a0fc420a8e4880cb01343b08065082a0992032c04500060d7443c802c80a7041c0328021007247640d7805280cb041c03a8045000e03f400181af00ca143c20c83a103ce11f41cc86b902b1041e010870f09d601343814075809a1b2c25a83ff008e00840228c5100ea16243034101824a1472076c92704aa2a8a036c189033601b427740cd801618fa03dc33f008d005e00b801d00f6040407640c5863e242a05ecbcf087e339a03cc00b00f102ee0b681f51301026e6a582811bed01e6034863e809f0b5c094804f013605d2027c71105ae04a41378445009a02ec1a380c500f24a04377817b017a11a42388107158a03343758665009e22ca05ec129009a02ec1a38711018a02f433688430c920842083d28102f205f423484af07aa1bb412240cd82521bbc8448136818b12d426f80c502260bcc17b40c5949204e447f40bd8252000404d80bb068e01e4388928102fa04a4377834701fa23b43d7806f132e00540c483d510a2095426488fe81771c44005812e813704a41379277002a181c06684d7058a1c240834063801606da02ac00b0175011e005804700022b22023c00b009a0702005c1230c46)) (q (ReplayFast.packedGroup 6 0x1402180bf0516004413183a907420094013ccd307a6338a012c0050516032c673400d808a12dc006838f004e00e40158075004a1814222921d097100960128027005601d452680048057009c01c8025001a0e3c0228005096e010c16e802b0c0a11140198151009500ce891803900d22e0407280e3124a06cc061836b01160eda015c0250079009e0138059000e00341c78045096e01a4012802700ae00ac2b18f270e9e3d5c01b8605088a079401986571d2e1c2a019c38f008a12dc01580690ac63c9c3a78f57015e0e7c01940378ac6001425b89b905da178c003870103ca308a013c025001a01a4002804301ea009c139828b07ba10cc1ec8bc5006e324a012c00d00d2009401c9077017214d4024843700de47640aa81ed02a501260068025017214d401c9077008601243b18f3e809301a42b58005051a12dc022838f088a181461c86850e9e3d5c0688ec0804b0034034838f008a12dc0248605088a009402c80550022018c316405592820f740ea4025801a0e3c02284b7009215043a78f570c0a11140028043004a0a2c008862d0cae01542948ce480ab001414580691fd50126024805900c1012600680610092004403480630c5a001c02e806701b2301425d913322120f040a7805480cf01a429540638b8a199c3329133060a30141c6404980d2012405980d880c30014021828b1979012600280b70bc6330c14b8f12807b1d940024027800a1d0c021400d801a009c0678059000a1a3408b83cf07ba104c626400d8092033c013804d000a03d4006803d0bc626cc021405790de0012013c0ad004e015c21b80590e8e01340a94057815a009c4f88747210e001a013c0cf004e016402680cf004e10dc51c815280ab00442fd82b10c5a073c06080a3075e088c1308c3f068a482c884401780b6222c05c8214801b010c056804d000a0a2c02a8711133e19c4006801713210156797841901cd00f63b587f4806715ec7df91ea805308643034027808602fc0024023851a39b200bc1db011a42c2006c9f10f61001600282550bd20034002801700062a144eb833100461e1c3c587cd0e7e1ca404484db2206217c096816f021e044c52f80f114f61a2c26f8171095e29dc20d90e51236460c1f380aa8047005c0018a85001a275c19886ff0bd200140ce822106961c5c48d800f92ee1672006c017001a00a40028255004e1bfc002819d002e003c48d91fd06961e143f8878b0f4e1e1c3e6824d002a008c52f806b14f60a8427180f1002e262c40b81710dc606b453b400f8dfe009c00b8005033a1c4492290f1096a00a40078a7b049a0e9c003801501fe16741a5878b0f4e06ec011c339004500a6002825514d5009e00b800d09de0c7c00283170046095452f40238046020c7dc92528047001412a80170046412c40b4023802e246c8fe80030c5a03c46ce80831cb1003e12a80059232001412988de800b003c00b80051232000c48e804d0b7600a446588db09b6009c01189150a22137c7b481031cb500a600b8003123a001402684ef19f224540148027802e2464001891d108e208424a890e8047005c002800f000605cc071818f050e040c04f8798801f0b1400b8003123a003c46592410f0a1fc446d84ef0002246426d88470e82245448591df00e209da007c017000a43cc48882c5002e22e40cc89190006247426a85bb09de020c485867717d9001645c80231236246400b8003123a1bec02688c5004e003c46588db09b2109c26489110f0e1e0c48a880d02e2244c31d866121a20014745400f804e005c01184b5000624747d0800f065e0c7c478904b1215003e00b8023096a3e8437386e30346009c462804d1236000c48e82210f061dd4277823324a63d140f4890b203e00cc4298915122612bc0af815d23b6003a013c017004612d40138fa10dc6246c18b82210f0e20340cc88c50006247448c804511e20ce448586770066244c01e891523b624446ce860b0bc6197a01ec0170046000c262891c806708843c3880d0f06246400b8003123a1bec31d86610bba025a013c91b002e008c25a831704421e1c3e68003123a232c1a284d90992244448a8171004d00a618b831f046607bc4854027929a244a011c4ef0046246c45c88c500860ba4465801700062474213878b0f4e1e1c39a87ed122207f401390191225009e00b8003123a05c47bd849d1229008e00b8003123a24644628717004613b401382e9009a16ec72d4027802e13b40e180808047005c45c81991236000c48e89110c5a367472c8083121619dc18f86f8802f00a400b88c50052009c48e80551196015c0114027802e0b1401480631189008e014891d004604544658195121619dc19280a4802f00a414e8115002e24745da803d1195005e0148033053a04540138021002e232c485831d070e120a02bc029053a04545da8717013e0b148438102807b00f402ac02900ae015448540578066009c2aa40558052045401981a100f62474011831f0cee029201ec91b005200cc14e8115004e22e46bc8317004208cc48e81ef018900ce0118045242500a612a8023849e008a00bc33b002d008e08a8045002a009c003802900464862014c2c514661672011c317007a005e04f82328007000c014851b0046029c0398fb1002e018c01980671f6201cc02a891b013a329419480b080ab) (ReplayFast.packedGroup 5 0x1d4008800d000a010c14282731bc5005600b80150022003400280d31bb5005e006800500222f5a00ac00d000a005400b8075009a010c142809304f1005e008800d000a07640008239035e000c011806c802b004400680051bb6000411c80651d1204cc78982811bcd00460068045000a12dc0088015007241dc03a804d088a11c400d838f008618141428e6b004a3a240998017000d009611c81331d11006e008801500ea0b040088015007241dc2378471009a12ac00a804d001a08e400891231e7e3dec01c907708e201d40208007026604d45a64015803600440068025008a0014049829101960e849198015106644ec0138ce6804b006c1d4801080370014006801b1d120a44672401b800a00340e3801b008601a41c78045096e009401485e3005a00d42a086050e9e3d5c29481a70cae0412016c01b071e01a4002800d038e010c0128cbc8053006c0348ce6804b158c0068045000a12dc148810d0e9e3d5c74585e3000e1c040f28d84804701a4002800d038e010c0228239000e06bc02e805b00061a5c0c480290335006e011801b008224f4391401b808200340028291127a006a011c04d001a08e401181af000601b2011c00d000a071c0214011801a011400284b7002200e405c9077009a1114016838f0c0a008c049828500ca034c0214023802200940ad800d000a010c3268022805b004401c90770bc20096026800d00a60012008c00d00a20012006c00d06ba004401883a1005a009403a80430c6226948dd8166804b00340088025000a0b740218059001a0044018835d074200b40198161001a004401280cb085a0012019c011001a00c4002802506ba0e84016803307ae06fa019c00d06ba004401883a1005a0e741c78025019600147898a2d17e6026a018c0cf0021009601d80cb06ba001483b80b908e2033c1d08535005a013c66d86030bfe087486182ac8023009402c80108057087c00588ae80230034012802b0022032c0028033071e0e841ce8031006e33b40b0807c806f032c91984b70abe00dc5e78f9907ae1d3c4428cc6806f2f4466c8bf3199500c6065800504fe00c460580871c2500c6002827f0062011425b855f23921d3c7ab80370bc6001c079870103ca35f201bce0322e237da019c00d075200aa008c0cb022200442e2826313e244cc05683a12306016460281ae8057009400680cb000a00ac2cb885919d20a040198059178900ce0028281010d00ae012800d005601641d080cb008a00140198015032e08d2015c02500b200aa019c22d052e48ca015c00d0076032c0028369226e013c29e8c05015a09b2012c005008609cc1458c91001a))) (q (q (ReplayFast.packedGroup 4 0x5602f8239000203dc879821c80070004002800705ca017c00183a100761454005cf1d01e218f402240038002001402f836300b210dc1d08003001611ac00a8011843a2faa001c059046a49b490380030f721c447a289fb043a0072001c597006a0f5c4ba400180020b143a2400180860bbc174805f000600440718039002608e4000921d0102105410e802280230044001805f003e0084316800d002f00c407840118006001402f804b04722c44012810115fe07ec00b8c75008a004200fc1730059000e02f801f0006034c11c400380b2017c4b6801f00720bbc02f859508da034c41982270006036c04a4003846a127c8d180370005007e0028053003e017c588823304720bbc106921510b6468c01480030786009a00fc05f162208e417782e906ca0d8c07b8101005e01440158b530326072400f405380b2012c02f896c809f02a401a83dd0b2d012e02f8059046a0e840cb404983fe01fa006c00d018d01160068a00807b003430c4037801a2ea201ac00d0cf100260068008806700341044031801a488a016c00d18ed00a60068d3c804f00346a84025801a34ba011c00d1ab1006e0068d68802f00340a48d76802b14848c1817b0325000e0068d6a8003000411a823b047a0dac0bf827700060692008c0f10b7627ca006c017002a) (ReplayFast.packedGroup 3 0x642002c005000e017c0218335038600c42ce4005801e0014000800b00be001c17280590cc644cc5eb400b8016000c006805f002d002e001800b000e016c0088023002a08a4024821c802b017c048401180be0992005c0010006001402f800b0cca003c02c8233035210dc1cf84050b0d003e001805f147212ea005c00705ca11e456380590eb2013a001c001000604fc001805f00ea002c07180130742165411c8f1d0c6200f4078400b8002000c23680d30742460c236805f0021000e0018001000e017c02183a11e3a003a001c001000a001c172805f0006011c11c8025007e10dc1d08023002a002c2b887fb040d)) (q (ReplayFast.packedGroup 2 0xcd4001803920ee1a6405a871b01c6032402f804305121f7c11d8cb70011002e0028039000e0cd4005818501b9002e0008005000e06dc237800300be1c2a003c0050006001c071801300be1fdc90e870a800f00140698001000e0014001805f00ea15cc90380390b460c5400580190379002e25d875d03e6) (ReplayFast.packedGroup 1 0x26800100620362000c0050002010401980fb000200140018040800b000420940038046006c1cb80288003000400280070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26784 : (runProg 6 (evenMask 217) (s26784,get4 s26784 0) p26784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h68 h72 h76 h82 h87 h88 h90 h96 h102 h103 h108 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s26784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1074,(R Z5255 u120 120),Z1074,Z1074⟩,⟨(R u38 Z2043 38),(R Z6943 u116 116),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2955 113),(R Z7615 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4482 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1297,(R Z5583 u90 90),Z1297,Z1297⟩,⟨(R Z2212 u44 44),Z7058,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3154 127),Z7716,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4795 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1478,Z6043,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7198 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z7833 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4971 u76 76) u90 90) u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1799,Z6555,Z1799,Z1799⟩,⟨(R u113 Z2634 113),(R Z7340 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,(R Z5335 u90 90),Z1093,Z1093⟩,⟨Z2105,Z6984,Z2105,Z2105⟩,⟨Z3002,(R Z7640 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z309 15),Z4696,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1355,Z5704,Z1355,Z1355⟩,⟨Z2326,Z7111,Z2326,Z2326⟩,⟨Z3203,Z7746,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4835 u72 72) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,(R (R Z6151 u44 44) u108 108),Z1506,Z1506⟩,⟨(R Z2502 u108 108),(R (R (R Z7233 u44 44) u82 82) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3331⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5031 u76 76) u103 103),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u68 Z1857 68),Z6624,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2727 113),(R (R Z7383 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4026 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5404,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2134,Z7009,Z2134,Z2134⟩,⟨(R u63 Z3037 63),Z7667,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4747 u72 72) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1392 u95 95),(R Z5821 u103 103),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2354,(R Z7134 u116 116),Z2354,Z2354⟩,⟨Z3223,(R Z7767 u116 116),Z3223,Z3223⟩⟩,⟨⟨Z705,(R Z4884 u72 72),Z705,Z705⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6275 u44 44) u108 108),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),(R (R Z7254 u82 82) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3458⟩,⟨⟨(R Z940 u23 23),Z5076,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u38 Z1929 38),(R Z6884 u82 82),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2775,Z7462,Z2775,Z2775⟩,Z3703⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u76 76),Z4166,(R (R (R u68 Z189 68) u72 72) u76 76),(R (R (R u68 Z189 68) u72 72) u76 76)⟩,⟨Z1273,(R Z5531 u90 90),Z1273,Z1273⟩,⟨Z2168,(R Z7031 u116 116),Z2168,Z2168⟩,⟨(R Z3096 u44 44),(R Z7686 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4772 u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u32 Z1413 32),(R Z5847 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2377,Z7162,Z2377,Z2377⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7808 u44 44) u108 108),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z722,(R Z4905 u76 76),Z722,Z722⟩,⟨Z1736,Z6495,Z1736,Z1736⟩,⟨(R u49 Z2546 49),(R Z7277 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3519⟩,⟨⟨Z985,(R Z5135 u120 120),Z985,Z985⟩,⟨Z1999,(R Z6909 u82 82),Z1999,Z1999⟩,⟨Z2871,Z7581,Z2871,Z2871⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1080 24),(R (R Z5289 u103 103) u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2048,(R (R Z6966 u44 44) u108 108),Z2048,Z2048⟩,⟨Z2965,(R Z7620 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u38 Z262 38),(R Z4626 u103 103),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1301,(R Z5628 u103 103),Z1301,Z1301⟩,⟨(R Z2236 u108 108),Z7097,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z4813 u72 72) u90 90),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1482,Z6079,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7217 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R (R Z7843 u44 44) u108 108) u116 116),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4975 u76 76) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1814 u103 103),Z6572,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2653,Z7354,Z2653,Z2653⟩,Z3617⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨Z1110,Z5348,Z1110,Z1110⟩,⟨Z2110,Z6990,Z2110,Z2110⟩,⟨Z3012,Z7645,Z3012,Z3012⟩⟩,⟨⟨(R u24 Z369 24),(R Z4710 u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1364 u31 31),(R (R Z5765 u103 103) u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2339,(R Z7115 u116 116),Z2339,Z2339⟩,⟨Z3211,Z7752,Z3211,Z3211⟩⟩,⟨⟨Z671,(R (R Z4860 u72 72) u103 103),Z671,Z671⟩,⟨(R u32 Z1512 32),(R Z6195 u82 82),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2509 49),(R Z7238 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3397⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5039 u76 76) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1874 38),(R (R Z6656 u44 44) u108 108),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2738 113),Z7427,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4036 u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5411,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2142,(R Z7013 u116 116),Z2142,Z2142⟩,⟨(R u127 Z3051 127),Z7671,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,(R Z4752 u72 72),Z459,Z459⟩,⟨Z1397,(R Z5826 u103 103),Z1397,Z1397⟩,⟨Z2358,(R (R Z7140 u44 44) u108 108),Z2358,Z2358⟩,⟨Z3227,(R (R Z7777 u44 44) u108 108),Z3227,Z3227⟩⟩,⟨⟨Z710,(R Z4888 u72 72),Z710,Z710⟩,⟨(R u32 (R u24 Z1617 24) 32),Z6312,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2533 113),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3465⟩,⟨⟨Z951,(R Z5085 u120 120),Z951,Z951⟩,⟨(R u38 Z1933 38),Z6891,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2801 u120 120),Z7472,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3716⟩⟩,⟨⟨⟨Z194,(R Z4302 u120 120),Z194,Z194⟩,⟨(R Z1283 u90 90),(R (R Z5562 u90 90) u103 103),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2172,(R Z7040 u82 82),Z2172,Z2172⟩,⟨(R (R Z3118 u108 108) u116 116),Z7693,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4779 u72 72),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5853,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2384,(R (R Z7166 u44 44) u108 108),Z2384,Z2384⟩,⟨(R u127 Z3251 127),Z7813,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4919 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1760 u102 102),Z6511,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2550 49),(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3553⟩,⟨⟨Z1023,(R Z5166 u103 103),Z1023,Z1023⟩,⟨(R u38 Z2031 38),(R (R Z6914 u82 82) u116 116),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2880,Z7587,Z2880,Z2880⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1084,(R Z5310 u120 120),Z1084,Z1084⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6972,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z2984,Z7629,Z2984,Z2984⟩⟩,⟨⟨Z290,(R Z4646 u103 103),Z290,Z290⟩,⟨Z1305,(R Z5647 u120 120),Z1305,Z1305⟩,⟨Z2241,(R (R Z7102 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3182,Z7729,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4819 u72 72) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1496 u95 95),Z6095,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2476 u44 44),(R Z7223 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3296 127),(R (R (R Z7847 u44 44) u108 108) u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4981 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1819,Z6603,Z1819,Z1819⟩,⟨Z2670,Z7360,Z2670,Z2670⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3988 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5374 u103 103),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2119,(R (R Z6996 u44 44) u108 108),Z2119,Z2119⟩,⟨(R Z3016 u90 90),(R Z7649 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4732,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1371,Z5779,Z1371,Z1371⟩,⟨Z2345,Z7121,Z2345,Z2345⟩,⟨Z3215,(R (R Z7759 u44 44) u108 108),Z3215,Z3215⟩⟩,⟨⟨Z693,(R (R Z4865 u72 72) u120 120),Z693,Z693⟩,⟨(R u32 Z1516 32),(R Z6207 u82 82),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2515 49),(R Z7244 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5052 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1918 u102 102) u103 103),(R (R Z6676 u44 44) u108 108),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u113 Z2745 113),(R (R Z7439 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4048 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5416 u120 120),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2146,(R Z7019 u116 116),Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z7677,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z475,(R (R Z4760 u72 72) u103 103),Z475,Z475⟩,⟨(R u32 Z1401 32),(R (R Z5832 u103 103) u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u38 Z2362 38),Z7150,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3233 63),(R (R Z7787 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z714,(R (R Z4895 u72 72) u120 120),Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6411,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3491⟩,⟨⟨Z967,(R Z5105 u90 90),Z967,Z967⟩,⟨(R u38 Z1937 38),Z6899,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7569,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4396 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1289,(R Z5568 u90 90),Z1289,Z1289⟩,⟨Z2182,(R Z7044 u82 82),Z2182,Z2182⟩,⟨(R (R Z3122 u108 108) u116 116),Z7705,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4785 u72 72) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,Z5864,Z1447,Z1447⟩,⟨Z2393,Z7172,Z2393,Z2393⟩,⟨(R u127 Z3257 127),(R (R (R Z7824 u44 44) u108 108) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4935 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,Z6536,Z1765,Z1765⟩,⟨(R u113 Z2575 113),(R Z7289 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3575⟩,⟨⟨(R u87 Z1052 87),Z5176,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2035,Z6925,Z2035,Z2035⟩,⟨(R u49 Z2930 49),Z7595,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1089 24),(R Z5330 u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6978,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨Z2991,Z7633,Z2991,Z2991⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4668,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1310,Z5689,Z1310,Z1310⟩,⟨Z2304,Z7106,Z2304,Z2304⟩,⟨Z3198,Z7741,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1501 32),Z6131,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2494,(R Z7227 u82 82),Z2494,Z2494⟩,Z3322⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5013 u76 76) u103 103),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R Z6612 u44 44) u108 108),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2700,Z7371,Z2700,Z2700⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4002 u72 72),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5393 u103 103),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2128,Z7000,Z2128,Z2128⟩,⟨(R u63 Z3023 63),Z7660,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4737 u72 72) u76 76) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R Z5787 u120 120),Z1382,Z1382⟩,⟨(R u38 Z2350 38),Z7130,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3219,(R Z7763 u116 116),Z3219,Z3219⟩⟩,⟨⟨Z697,(R (R Z4878 u72 72) u103 103),Z697,Z697⟩,⟨Z1534,(R Z6219 u82 82),Z1534,Z1534⟩,⟨(R u113 Z2525 113),(R Z7250 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3451⟩,⟨⟨Z888,Z5061,Z888,Z888⟩,⟨(R u38 Z1925 38),(R (R Z6684 u44 44) u108 108),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u38 Z2761 38),(R (R Z7448 u44 44) u108 108),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4110 u76 76) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,(R Z5519 u90 90),Z1235,Z1235⟩,⟨Z2156,(R (R Z7027 u44 44) u108 108),Z2156,Z2156⟩,⟨Z3080,(R (R Z7681 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z484,(R Z4766 u72 72),Z484,Z484⟩,⟨(R u32 Z1407 32),(R Z5840 u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2367,Z7156,Z2367,Z2367⟩,⟨(R u63 Z3238 63),(R (R Z7798 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z718,(R Z4900 u72 72),Z718,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6455,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3498⟩,⟨⟨(R u24 Z975 24),(R Z5114 u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1941 38),(R Z6905 u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7576,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4438 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1293,(R Z5577 u90 90),Z1293,Z1293⟩,⟨(R Z2186 u108 108),(R Z7049 u82 82),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3140 63),Z7711,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4791 u72 72) u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1468 u31 31),(R Z5870 u120 120),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2398 u102 102),(R Z7191 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3265 63),Z7829,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4949 u76 76) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1785,Z6547,Z1785,Z1785⟩,⟨(R u49 Z2598 49),Z7300,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3593⟩,⟨⟨Z1059,(R Z5222 u90 90),Z1059,Z1059⟩,⟨Z2039,Z6936,Z2039,Z2039⟩,⟨(R u113 Z2946 113),Z7604,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3842,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,Z5257,Z1076,Z1076⟩,⟨(R u38 Z2044 38),Z6944,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2956 113),Z7616,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z244,Z4490,Z244,Z244⟩,⟨Z1298,(R (R Z5584 u90 90) u120 120),Z1298,Z1298⟩,⟨(R Z2214 u44 44),(R (R Z7063 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),Z7717,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z586 u4 4),(R (R Z4796 u72 72) u120 120),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1479,Z6059,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7200 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R (R (R Z7834 u44 44) u108 108) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4972 u76 76) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1800,(R Z6559 u116 116),Z1800,Z1800⟩,⟨(R u113 Z2635 113),Z7346,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1094,(R Z5336 u90 90),Z1094,Z1094⟩,⟨Z2107,Z6985,Z2107,Z2107⟩,⟨Z3003,Z7641,Z3003,Z3003⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z4698 u120 120),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1356,(R Z5706 u120 120),Z1356,Z1356⟩,⟨Z2329,Z7112,Z2329,Z2329⟩,⟨Z3208,(R (R Z7749 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z658 79),(R Z4839 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,(R (R Z6152 u44 44) u108 108),Z1507,Z1507⟩,⟨(R Z2503 u108 108),(R (R Z7235 u82 82) u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3392⟩,⟨⟨(R u79 Z788 79),(R (R Z5032 u76 76) u103 103),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6635 u44 44) u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u113 Z2731 113),(R (R (R Z7389 u44 44) u108 108) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3649⟩⟩,⟨⟨⟨Z88,(R Z4030 u72 72),Z88,Z88⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5405 u120 120),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2135,Z7010,Z2135,Z2135⟩,⟨(R u127 Z3045 127),(R (R Z7668 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1393 u95 95),(R Z5823 u103 103),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2355,Z7135,Z2355,Z2355⟩,⟨Z3224,Z7768,Z3224,Z3224⟩⟩,⟨⟨Z706,(R Z4885 u72 72),Z706,Z706⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z6276 u44 44) u108 108),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),(R Z7255 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3460⟩,⟨⟨(R u87 Z948 87),Z5078,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u38 Z1930 38),Z6886,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2788,(R (R Z7469 u44 44) u108 108),Z2788,Z2788⟩,Z3706⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R Z4178 u120 120),(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1277,(R (R Z5548 u90 90) u120 120),Z1277,Z1277⟩,⟨Z2169,Z7032,Z2169,Z2169⟩,⟨(R Z3097 u44 44),Z7689,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4774 u72 72),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1414,Z5849,Z1414,Z1414⟩,⟨Z2378,(R (R Z7163 u44 44) u108 108),Z2378,Z2378⟩,⟨(R u127 Z3248 127),(R (R (R Z7809 u44 44) u108 108) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z723,(R (R Z4907 u76 76) u90 90),Z723,Z723⟩,⟨Z1752,Z6496,Z1752,Z1752⟩,⟨(R u49 Z2547 49),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3521⟩,⟨⟨(R u24 Z988 24),Z5137,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2001,(R Z6910 u82 82),Z2001,Z2001⟩,⟨(R u24 Z2872 24),(R (R Z7583 u44 44) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1081,(R Z5295 u120 120),Z1081,Z1081⟩,⟨Z2049,(R Z6968 u116 116),Z2049,Z2049⟩,⟨Z2977,(R (R Z7623 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u38 Z263 38),(R Z4634 u103 103),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1302,(R Z5635 u120 120),Z1302,Z1302⟩,⟨(R Z2237 u108 108),Z7098,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z7725 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4814 u72 72) u90 90),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1491,(R (R Z6083 u44 44) u108 108),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7218 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7844 u44 44) u108 108),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z4976 u76 76) u90 90) u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1815,(R (R Z6583 u44 44) u108 108),Z1815,Z1815⟩,⟨Z2664,Z7355,Z2664,Z2664⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3978 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1111,(R Z5349 u120 120),Z1111,Z1111⟩,⟨Z2112,Z6991,Z2112,Z2112⟩,⟨(R Z3013 u90 90),Z7646,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z375 u4 4),Z4716,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R Z1366 u31 31),(R Z5767 u103 103),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2342,Z7116,Z2342,Z2342⟩,⟨Z3212,(R (R Z7754 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨Z688,(R Z4861 u72 72),Z688,Z688⟩,⟨(R u32 Z1513 32),(R Z6196 u82 82),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2510 49),(R Z7240 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5040 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1879 38),Z6659,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2739 113),(R (R Z7429 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4038 u72 72) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5412 u120 120),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2143,Z7014,Z2143,Z2143⟩,⟨(R u127 Z3056 127),Z7672,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z471,(R (R Z4754 u72 72) u90 90),Z471,Z471⟩,⟨Z1398,(R Z5827 u103 103),Z1398,Z1398⟩,⟨(R u38 Z2359 38),Z7143,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3228,(R Z7779 u116 116),Z3228,Z3228⟩⟩,⟨⟨Z711,(R Z4890 u72 72),Z711,Z711⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6320,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2534 113),(R Z7263 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3467⟩,⟨⟨Z952,Z5087,Z952,Z952⟩,⟨(R u38 Z1934 38),Z6893,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7481 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4303 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),(R (R (R Z5563 u90 90) u103 103) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2179,(R Z7041 u82 82),Z2179,Z2179⟩,⟨(R Z3119 u116 116),Z7695,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z512,(R (R Z4781 u72 72) u120 120),Z512,Z512⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5857 u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2386,Z7169,Z2386,Z2386⟩,⟨(R u127 Z3253 127),(R Z7815 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4923 u76 76) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1761 u102 102),(R (R Z6515 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2551 49),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3561⟩,⟨⟨(R Z1046 u23 23),(R Z5168 u103 103),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u38 Z2032 38),(R Z6915 u82 82),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2912,Z7590,Z2912,Z2912⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1086,(R Z5311 u120 120),Z1086,Z1086⟩,⟨(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),Z6974,(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2988,(R Z7630 u116 116),Z2988,Z2988⟩⟩,⟨⟨(R Z294 u72 72),Z4652,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1306,(R Z5669 u120 120),Z1306,Z1306⟩,⟨Z2295,Z7103,Z2295,Z2295⟩,⟨Z3194,(R Z7730 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4820 u72 72) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1497 u95 95),(R Z6103 u82 82),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2477 u44 44),(R (R Z7224 u82 82) u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3317,(R (R Z7848 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4984 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1821,Z6607,Z1821,Z1821⟩,⟨Z2671,Z7363,Z2671,Z2671⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3994 u72 72) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5378,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2121,Z6997,Z2121,Z2121⟩,⟨(R Z3017 u90 90),Z7650,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4733 u72 72) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,(R Z5780 u120 120),Z1375,Z1375⟩,⟨Z2347,(R (R Z7123 u44 44) u108 108),Z2347,Z2347⟩,⟨Z3216,(R (R (R Z7760 u44 44) u108 108) u116 116),Z3216,Z3216⟩⟩,⟨⟨Z694,(R Z4866 u72 72),Z694,Z694⟩,⟨Z1519,(R Z6211 u82 82),Z1519,Z1519⟩,⟨(R u49 Z2518 49),(R Z7246 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5054 u76 76) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R (R Z6679 u44 44) u108 108) u116 116),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2750,Z7440,Z2750,Z2750⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4090 u76 76) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5511 u90 90),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2153,Z7020,Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R (R Z7678 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z478,(R Z4761 u72 72),Z478,Z478⟩,⟨Z1404,(R Z5833 u103 103),Z1404,Z1404⟩,⟨(R u38 Z2363 38),(R (R Z7153 u44 44) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3234 63),(R (R (R Z7788 u44 44) u108 108) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z715,(R Z4897 u72 72),Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6420,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),(R Z7268 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3493⟩,⟨⟨Z970,(R Z5108 u90 90),Z970,Z970⟩,⟨(R u38 Z1938 38),Z6900,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2806,Z7571,Z2806,Z2806⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4404 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1290,(R (R Z5569 u90 90) u120 120),Z1290,Z1290⟩,⟨(R Z2183 u108 108),(R Z7046 u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7707 u44 44) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4786 u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1452,Z5865,Z1452,Z1452⟩,⟨(R Z2395 u102 102),(R (R (R Z7183 u44 44) u82 82) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3260 127),(R (R Z7825 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4938 u76 76) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1770,Z6539,Z1770,Z1770⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7290 u82 82) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3578⟩,⟨⟨(R u87 Z1053 87),Z5177,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2036,(R Z6929 u116 116),Z2036,Z2036⟩,⟨(R u49 Z2932 49),Z7596,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1090 24),(R (R Z5332 u90 90) u103 103),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2083,Z6980,Z2083,Z2083⟩,⟨Z2992,Z7636,Z2992,Z2992⟩⟩,⟨⟨(R Z298 u102 102),Z4672,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1311,(R Z5690 u120 120),Z1311,Z1311⟩,⟨Z2316,Z7107,Z2316,Z2316⟩,⟨Z3199,(R (R Z7743 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4824 u72 72) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1502 32),Z6135,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2495,(R Z7228 u82 82),Z2495,Z2495⟩,Z3324⟩,⟨⟨(R u15 Z765 15),(R (R Z5018 u76 76) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1845,Z6615,Z1845,Z1845⟩,⟨(R u49 Z2706 49),(R (R Z7378 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4018 u72 72) u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z1167 87),(R (R Z5394 u103 103) u120 120),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2130,Z7002,Z2130,Z2130⟩,⟨(R u63 Z3024 63),(R (R Z7662 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4738 u72 72) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1388 u95 95),(R Z5817 u103 103),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2351,Z7131,Z2351,Z2351⟩,⟨Z3220,Z7764,Z3220,Z3220⟩⟩,⟨⟨Z702,(R (R Z4879 u72 72) u103 103),Z702,Z702⟩,⟨Z1535,(R Z6220 u82 82),Z1535,Z1535⟩,⟨(R u113 Z2526 113),(R Z7251 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3452⟩,⟨⟨Z889,(R Z5070 u120 120),Z889,Z889⟩,⟨(R u38 Z1926 38),(R (R Z6687 u44 44) u108 108),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u38 Z2767 38),(R Z7450 u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z177 68),(R Z4158 u103 103),(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1236,(R Z5522 u90 90),Z1236,Z1236⟩,⟨(R Z2159 u44 44),(R (R (R Z7028 u44 44) u108 108) u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3086,Z7683,Z3086,Z3086⟩⟩,⟨⟨Z492,(R Z4767 u72 72),Z492,Z492⟩,⟨Z1410,Z5843,Z1410,Z1410⟩,⟨(R u38 Z2368 38),Z7157,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3239 63),Z7799,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z719,(R (R Z4901 u72 72) u120 120),Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),(R Z7274 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3500⟩,⟨⟨(R u24 Z977 24),Z5115,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1942 38),(R Z6906 u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2860,Z7577,Z2860,Z2860⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4442,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1294,(R (R Z5578 u90 90) u120 120),Z1294,Z1294⟩,⟨Z2187,(R (R Z7050 u82 82) u116 116),Z2187,Z2187⟩,⟨(R u127 Z3151 127),(R (R Z7713 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4792 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1469 u31 31),(R Z5872 u120 120),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2399 u102 102),(R Z7192 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3266 63),(R Z7830 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4950 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1786,Z6548,Z1786,Z1786⟩,⟨(R u49 Z2610 49),Z7322,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3595⟩,⟨⟨(R u87 Z1063 87),(R (R Z5232 u90 90) u120 120),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2040,Z6938,Z2040,Z2040⟩,⟨(R u113 Z2947 113),(R (R Z7607 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3847,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1077 24),(R Z5274 u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u38 Z2045 38),Z6945,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2958 113),Z7617,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,(R Z4502 u120 120),Z247,Z247⟩,⟨Z1299,(R (R Z5585 u90 90) u120 120),Z1299,Z1299⟩,⟨Z2229,Z7095,Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R (R Z7718 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4797 u72 72),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1480,Z6063,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7215 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7836 u44 44) u108 108),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4973 u76 76) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u103 103),Z6563,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2636 113),(R (R Z7348 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R (R Z5337 u90 90) u120 120),Z1095,Z1095⟩,⟨Z2108,(R (R Z6987 u44 44) u108 108),Z2108,Z2108⟩,⟨Z3005,Z7642,Z3005,Z3005⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4704,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1362 u31 31),(R Z5761 u103 103),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2330,(R (R Z7113 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3209,Z7750,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),(R Z4842 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,(R Z6159 u116 116),Z1510,Z1510⟩,⟨Z2504,(R Z7236 u82 82),Z2504,Z2504⟩,Z3394⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z5033 u76 76) u103 103) u120 120),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1871,(R (R Z6636 u44 44) u108 108),Z1871,Z1871⟩,⟨(R u113 Z2732 113),(R (R Z7390 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4032 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5408,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2136,(R (R Z7011 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u127 Z3049 127),Z7669,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4749 u72 72) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R Z5824 u103 103),Z1394,Z1394⟩,⟨(R u38 Z2356 38),Z7136,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3225,Z7770,Z3225,Z3225⟩⟩,⟨⟨Z708,(R (R Z4886 u72 72) u120 120),Z708,Z708⟩,⟨(R (R Z1549 u90 90) u96 96),Z6280,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),(R Z7256 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3462⟩,⟨⟨(R u87 Z949 87),Z5081,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R u38 Z1931 38),Z6888,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2797,Z7470,Z2797,Z2797⟩,Z3708⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u76 76),(R Z4242 u120 120),(R (R (R u68 Z192 68) u72 72) u76 76),(R (R (R u68 Z192 68) u72 72) u76 76)⟩,⟨Z1280,(R Z5550 u90 90),Z1280,Z1280⟩,⟨Z2170,(R Z7034 u116 116),Z2170,Z2170⟩,⟨Z3101,Z7690,Z3101,Z3101⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4776 u72 72) u103 103),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1429,(R Z5850 u120 120),Z1429,Z1429⟩,⟨Z2380,(R (R (R Z7164 u44 44) u108 108) u116 116),Z2380,Z2380⟩,⟨(R u127 Z3249 127),(R (R Z7810 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4908 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1753,Z6503,Z1753,Z1753⟩,⟨(R u49 Z2548 49),(R Z7279 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3524⟩,⟨⟨(R u68 Z1004 68),(R Z5149 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2002,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2002,Z2002⟩,⟨(R u24 Z2875 24),Z7584,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,(R Z5304 u120 120),Z1082,Z1082⟩,⟨Z2050,Z6969,Z2050,Z2050⟩,⟨Z2978,(R (R Z7625 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u38 Z267 38),(R Z4636 u103 103),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1303,Z5639,Z1303,Z1303⟩,⟨(R Z2238 u108 108),Z7099,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,(R (R Z7726 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z4816 u72 72) u90 90),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1494 u95 95),(R (R Z6084 u44 44) u108 108),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7220 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z7845 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z758,(R (R Z4977 u76 76) u90 90),Z758,Z758⟩,⟨(R Z1817 u103 103),(R (R Z6584 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2667,(R (R Z7357 u44 44) u108 108),Z2667,Z2667⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3982 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,Z5350,Z1112,Z1112⟩,⟨Z2113,Z6993,Z2113,Z2113⟩,⟨(R Z3014 u90 90),(R (R Z7647 u44 44) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z406,Z4720,Z406,Z406⟩,⟨Z1369,(R Z5771 u120 120),Z1369,Z1369⟩,⟨Z2343,Z7117,Z2343,Z2343⟩,⟨Z3213,Z7755,Z3213,Z3213⟩⟩,⟨⟨Z689,(R Z4862 u72 72),Z689,Z689⟩,⟨(R u32 Z1514 32),(R Z6203 u82 82),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2511 49),(R Z7241 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3418⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5047 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z6660,Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z7432,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4040 u72 72) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5414,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2144,(R (R Z7017 u44 44) u108 108),Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R (R Z7673 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z472,(R Z4756 u72 72),Z472,Z472⟩,⟨(R u32 Z1399 32),(R Z5828 u103 103),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2360,Z7144,Z2360,Z2360⟩,⟨Z3229,Z7780,Z3229,Z3229⟩⟩,⟨⟨Z712,(R (R Z4891 u72 72) u120 120),Z712,Z712⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6323,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),(R Z7264 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3488⟩,⟨⟨(R u87 Z960 87),(R Z5102 u90 90),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u38 Z1935 38),Z6894,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7567,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4304 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1286 u90 90),(R Z5566 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2180,(R Z7042 u82 82),Z2180,Z2180⟩,⟨(R Z3120 u108 108),Z7696,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4782 u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5859,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2387,(R Z7170 u116 116),Z2387,Z2387⟩,⟨(R u127 Z3254 127),(R (R Z7818 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4924 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1762,(R (R Z6516 u44 44) u108 108),Z1762,Z1762⟩,⟨(R u113 Z2572 113),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3566⟩,⟨⟨Z1048,(R (R Z5169 u103 103) u120 120),Z1048,Z1048⟩,⟨(R u38 Z2033 38),(R Z6916 u82 82),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2920 49),(R (R Z7592 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1087 24),(R Z5327 u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),Z6975,(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2989,(R Z7631 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4656,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1307,Z5671,Z1307,Z1307⟩,⟨Z2300,(R Z7104 u116 116),Z2300,Z2300⟩,⟨Z3195,(R (R Z7736 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4821 u72 72) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1499 u95 95),Z6107,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2478,(R Z7225 u82 82),Z2478,Z2478⟩,⟨Z3318,(R Z7849 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4988 u76 76) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1824,Z6608,Z1824,Z1824⟩,⟨Z2672,(R (R Z7365 u44 44) u108 108),Z2672,Z2672⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3996 u72 72) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5379 u120 120),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2122,(R Z6998 u116 116),Z2122,Z2122⟩,⟨Z3018,Z7651,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4734 u72 72) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1377,(R Z5783 u120 120),Z1377,Z1377⟩,⟨Z2348,Z7127,Z2348,Z2348⟩,⟨Z3217,(R (R Z7761 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨Z695,(R Z4867 u72 72),Z695,Z695⟩,⟨Z1520,(R (R (R Z6215 u44 44) u82 82) u108 108),Z1520,Z1520⟩,⟨(R u49 Z2522 49),(R Z7247 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3434⟩,⟨⟨Z886,(R (R Z5055 u76 76) u120 120),Z886,Z886⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R (R Z6680 u44 44) u108 108) u116 116),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2753,Z7442,Z2753,Z2753⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4104 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5514 u90 90),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2154,Z7021,Z2154,Z2154⟩,⟨Z3068,(R (R (R Z7679 u44 44) u108 108) u116 116),Z3068,Z3068⟩⟩,⟨⟨Z480,(R Z4764 u72 72),Z480,Z480⟩,⟨(R u32 Z1405 32),(R Z5834 u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u38 Z2365 38),Z7154,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3235 63),(R (R Z7789 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z716,(R (R Z4898 u72 72) u120 120),Z716,Z716⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6431 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),(R Z7270 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3495⟩,⟨⟨(R u24 Z971 24),(R Z5111 u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1939 38),(R Z6902 u82 82),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2814 63),(R (R Z7573 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4408 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1291,(R Z5571 u90 90),Z1291,Z1291⟩,⟨(R Z2184 u108 108),(R Z7047 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3127 63),Z7708,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4787 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1464,(R Z5867 u120 120),Z1464,Z1464⟩,⟨(R Z2396 u102 102),(R (R Z7185 u82 82) u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7826 u44 44) u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4939 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1771,Z6540,Z1771,Z1771⟩,⟨(R u49 Z2596 49),(R (R Z7291 u82 82) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3589⟩,⟨⟨Z1057,(R Z5187 u120 120),Z1057,Z1057⟩,⟨Z2037,Z6930,Z2037,Z2037⟩,⟨(R u113 Z2940 113),(R (R Z7600 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1091 24),(R Z5333 u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2084,Z6981,Z2084,Z2084⟩,⟨Z2994,(R (R Z7638 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4680,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1314,Z5692,Z1314,Z1314⟩,⟨Z2318,Z7108,Z2318,Z2318⟩,⟨Z3200,Z7744,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4825 u72 72) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1503 32),Z6139,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2496,(R Z7230 u82 82),Z2496,Z2496⟩,Z3326⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5019 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u68 Z1848 68),Z6616,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2707 49),(R Z7380 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4022 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1168 87),(R Z5400 u120 120),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2131,(R (R Z7004 u44 44) u108 108),Z2131,Z2131⟩,⟨(R u63 Z3025 63),Z7663,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4741 u72 72) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1389 u95 95),(R Z5819 u103 103),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2352,(R (R Z7132 u44 44) u108 108),Z2352,Z2352⟩,⟨Z3221,Z7765,Z3221,Z3221⟩⟩,⟨⟨Z703,(R (R (R Z4880 u72 72) u103 103) u120 120),Z703,Z703⟩,⟨Z1536,Z6256,Z1536,Z1536⟩,⟨(R u113 Z2527 113),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3454⟩,⟨⟨Z917,Z5072,Z917,Z917⟩,⟨(R u38 Z1927 38),(R (R Z6688 u44 44) u108 108),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2769 38),Z7454,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3697⟩⟩,⟨⟨⟨(R u68 Z183 68),Z4162,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1259,(R Z5528 u90 90),Z1259,Z1259⟩,⟨(R Z2162 u44 44),(R (R Z7029 u44 44) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3094 u44 44),Z7684,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z503,(R Z4768 u72 72),Z503,Z503⟩,⟨(R u32 Z1411 32),(R Z5844 u120 120),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2371,(R (R Z7158 u44 44) u108 108),Z2371,Z2371⟩,⟨(R u63 Z3241 63),(R Z7800 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z720,(R (R Z4902 u72 72) u120 120),Z720,Z720⟩,⟨Z1712,(R (R Z6475 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u49 Z2544 49),(R (R Z7275 u82 82) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3505⟩,⟨⟨(R u24 Z981 24),Z5131,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1943 38),(R Z6907 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u24 Z2866 24),Z7578,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4456,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1295,(R Z5580 u90 90),Z1295,Z1295⟩,⟨(R Z2188 u108 108),(R Z7051 u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3152 127),Z7714,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4793 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1470 u31 31),Z6031,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2400 u102 102),(R Z7195 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3267 63),(R Z7831 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4966 u76 76) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1789,(R (R Z6551 u44 44) u108 108),Z1789,Z1789⟩,⟨(R u113 Z2632 113),Z7323,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3596⟩,⟨⟨(R u87 Z1064 87),(R Z5244 u120 120),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u38 Z2041 38),Z6939,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2952 113),(R (R Z7613 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3848,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1079 24),(R Z5288 u103 103),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u38 Z2046 38),Z6960,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2961,(R (R Z7618 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u38 Z256 38),(R Z4622 u103 103),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1300,(R Z5614 u120 120),Z1300,Z1300⟩,⟨Z2230,Z7096,Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R (R Z7723 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4798 u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1481,Z6071,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7216 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),Z7839,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4974 u76 76) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u103 103),Z6564,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2645 u116 116),Z7353,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,(R Z5339 u90 90),Z1096,Z1096⟩,⟨Z2109,Z6988,Z2109,Z2109⟩,⟨Z3008,Z7644,Z3008,Z3008⟩⟩,⟨⟨(R u24 Z356 24),Z4708,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1363 u31 31),(R Z5764 u103 103),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2338,Z7114,Z2338,Z2338⟩,⟨Z3210,(R Z7751 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z660 79),(R Z4848 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1511 32),Z6163,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2505 u108 108),(R Z7237 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5034 u76 76) u103 103),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1873 38),(R (R Z6655 u44 44) u108 108),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2733 113),(R (R Z7391 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4034 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z5409 u120 120),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2141,Z7012,Z2141,Z2141⟩,⟨(R u127 Z3050 127),(R Z7670 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,(R (R Z4750 u72 72) u76 76),Z455,Z455⟩,⟨(R u32 Z1395 32),(R (R Z5825 u103 103) u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u38 Z2357 38),Z7138,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3226,(R (R Z7771 u44 44) u108 108),Z3226,Z3226⟩⟩,⟨⟨Z709,(R Z4887 u72 72),Z709,Z709⟩,⟨(R (R Z1552 u90 90) u96 96),Z6311,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2532 113),(R Z7258 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3463⟩,⟨⟨(R u87 Z950 87),Z5084,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u38 Z1932 38),Z6889,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7471 u116 116),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3710⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u76 76),Z4294,(R (R (R u68 Z193 68) u72 72) u76 76),(R (R (R u68 Z193 68) u72 72) u76 76)⟩,⟨(R Z1282 u90 90),(R (R Z5561 u90 90) u103 103),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2171,Z7036,Z2171,Z2171⟩,⟨Z3110,(R (R Z7692 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R Z510 u90 90),(R Z4777 u72 72),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5851 u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2381,(R (R Z7165 u44 44) u108 108),Z2381,Z2381⟩,⟨(R u127 Z3250 127),(R (R Z7811 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4918 u76 76) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1759 u102 102),Z6504,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2549 49),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3546⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5154 u120 120),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2030,(R Z6913 u82 82),Z2030,Z2030⟩,⟨(R u24 Z2878 24),Z7586,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1083,(R Z5307 u120 120),Z1083,Z1083⟩,⟨Z2055,Z6971,Z2055,Z2055⟩,⟨Z2981,(R (R Z7626 u44 44) u108 108),Z2981,Z2981⟩⟩,⟨⟨Z281,(R (R Z4638 u103 103) u120 120),Z281,Z281⟩,⟨Z1304,Z5643,Z1304,Z1304⟩,⟨(R Z2240 u108 108),Z7100,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,Z7728,Z3177,Z3177⟩⟩,⟨⟨Z618,(R (R (R Z4818 u72 72) u90 90) u103 103),Z618,Z618⟩,⟨(R Z1495 u95 95),Z6087,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2454,(R (R (R Z7222 u44 44) u82 82) u108 108),Z2454,Z2454⟩,⟨(R u127 Z3293 127),(R (R (R Z7846 u44 44) u108 108) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4978 u76 76) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1818,Z6588,Z1818,Z1818⟩,⟨Z2669,(R Z7359 u116 116),Z2669,Z2669⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3986 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1122,(R Z5360 u120 120),Z1122,Z1122⟩,⟨Z2116,Z6994,Z2116,Z2116⟩,⟨(R Z3015 u90 90),Z7648,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4726 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1370,(R Z5776 u120 120),Z1370,Z1370⟩,⟨Z2344,Z7118,Z2344,Z2344⟩,⟨Z3214,Z7758,Z3214,Z3214⟩⟩,⟨⟨Z692,(R Z4863 u72 72),Z692,Z692⟩,⟨(R u32 Z1515 32),(R Z6204 u82 82),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2514 49),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3420⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5051 u76 76) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1917,(R (R Z6675 u44 44) u108 108),Z1917,Z1917⟩,⟨(R u113 Z2744 113),Z7437,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4046 u72 72),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5415 u120 120),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2145,Z7018,Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z7674,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z473,(R Z4758 u72 72),Z473,Z473⟩,⟨(R u32 Z1400 32),(R (R Z5829 u103 103) u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2361,(R (R Z7147 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u63 Z3232 63),(R (R Z7782 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z713,(R Z4894 u72 72),Z713,Z713⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6331 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R Z7266 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3489⟩,⟨⟨(R u87 Z961 87),(R Z5103 u90 90),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u38 Z1936 38),(R (R Z6896 u44 44) u108 108),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2804 u102 102),Z7568,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4392 u90 90) u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,(R Z5567 u90 90),Z1287,Z1287⟩,⟨Z2181,(R Z7043 u82 82),Z2181,Z2181⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7700 u44 44) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4783 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5863 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2390,(R Z7171 u116 116),Z2390,Z2390⟩,⟨(R u127 Z3255 127),(R (R Z7823 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4934 u76 76) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1763 u102 102),Z6519,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2573 113),(R Z7288 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3572⟩,⟨⟨(R u87 Z1051 87),(R Z5175 u120 120),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u38 Z2034 38),Z6922,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2921 49),(R Z7594 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1088 24),(R Z5328 u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6977 u44 44) u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2990,Z7632,Z2990,Z2990⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4664 u120 120),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1308,(R Z5683 u103 103),Z1308,Z1308⟩,⟨Z2303,Z7105,Z2303,Z2303⟩,⟨Z3196,(R Z7738 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4822 u72 72) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,Z6123,Z1500,Z1500⟩,⟨(R Z2479 u44 44),(R Z7226 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3320,(R Z7852 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z763 15),(R Z4989 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1830,(R (R Z6611 u44 44) u108 108),Z1830,Z1830⟩,⟨Z2673,Z7370,Z2673,Z2673⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3998 u72 72),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1126 u88 88),(R Z5391 u103 103),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2125,Z6999,Z2125,Z2125⟩,⟨(R u63 Z3019 63),(R (R Z7655 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4735 u72 72) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,(R Z5786 u120 120),Z1381,Z1381⟩,⟨Z2349,Z7129,Z2349,Z2349⟩,⟨Z3218,(R (R Z7762 u44 44) u108 108),Z3218,Z3218⟩⟩,⟨⟨Z696,(R (R Z4876 u72 72) u103 103),Z696,Z696⟩,⟨Z1525,(R (R (R Z6216 u44 44) u82 82) u108 108),Z1525,Z1525⟩,⟨(R u49 Z2524 49),(R Z7249 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3437⟩,⟨⟨Z887,(R Z5056 u76 76),Z887,Z887⟩,⟨(R Z1922 u102 102),(R (R Z6683 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2756 38),Z7446,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4108 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R (R Z5518 u90 90) u120 120),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2155,(R (R Z7022 u44 44) u108 108),Z2155,Z2155⟩,⟨Z3071,(R (R Z7680 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z483,(R (R Z4765 u72 72) u120 120),Z483,Z483⟩,⟨(R u32 Z1406 32),(R (R Z5836 u103 103) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u38 Z2366 38),(R Z7155 u116 116),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3237 63),(R (R Z7790 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z717,(R Z4899 u72 72),Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6432 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R Z7271 u82 82),Z2541,Z2541⟩,Z3496⟩,⟨⟨Z974,(R (R Z5112 u90 90) u120 120),Z974,Z974⟩,⟨(R u38 Z1940 38),(R Z6904 u82 82),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z7575 u116 116),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4420 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1292,(R (R Z5574 u90 90) u120 120),Z1292,Z1292⟩,⟨(R Z2185 u108 108),(R (R (R Z7048 u44 44) u82 82) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3128 63),Z7710,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4789 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1465,(R Z5869 u120 120),Z1465,Z1465⟩,⟨Z2397,(R Z7190 u82 82),Z2397,Z2397⟩,⟨Z3264,Z7828,Z3264,Z3264⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4945 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1772,Z6543,Z1772,Z1772⟩,⟨(R u49 Z2597 49),(R Z7292 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3591⟩,⟨⟨Z1058,(R Z5205 u120 120),Z1058,Z1058⟩,⟨Z2038,Z6934,Z2038,Z2038⟩,⟨(R u113 Z2943 113),Z7603,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1092 24),(R Z5334 u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2104,Z6982,Z2104,Z2104⟩,⟨Z2997,Z7639,Z2997,Z2997⟩⟩,⟨⟨Z300,(R Z4682 u120 120),Z300,Z300⟩,⟨Z1341,(R Z5702 u120 120),Z1341,Z1341⟩,⟨Z2319,Z7110,Z2319,Z2319⟩,⟨Z3201,(R Z7745 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R Z4828 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1504 32),Z6147,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2501 u108 108),(R Z7231 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3327⟩,⟨⟨(R u15 Z767 15),(R (R Z5030 u76 76) u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1851 68),Z6623,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u49 Z2719 49),Z7381,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4024 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1171 87),Z5401,(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2133,(R Z7006 u116 116),Z2133,Z2133⟩,⟨(R u63 Z3031 63),Z7665,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4744 u72 72) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1390 u95 95),(R (R Z5820 u103 103) u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u38 Z2353 38),Z7133,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3222,(R Z7766 u116 116),Z3222,Z3222⟩⟩,⟨⟨Z704,(R (R Z4882 u72 72) u103 103),Z704,Z704⟩,⟨Z1546,Z6264,Z1546,Z1546⟩,⟨(R u113 Z2528 113),(R Z7253 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3456⟩,⟨⟨(R Z939 u23 23),(R Z5074 u90 90),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨(R u38 Z1928 38),Z6695,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2773 38),(R (R Z7456 u44 44) u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3699⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u76 76),Z4164,(R (R (R u68 Z188 68) u72 72) u76 76),(R (R (R u68 Z188 68) u72 72) u76 76)⟩,⟨Z1260,(R (R Z5529 u90 90) u120 120),Z1260,Z1260⟩,⟨Z2167,(R (R Z7030 u44 44) u108 108),Z2167,Z2167⟩,⟨(R Z3095 u44 44),(R Z7685 u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4770 u72 72) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 Z1412 32),Z5846,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2375,Z7159,Z2375,Z2375⟩,⟨(R u63 Z3242 63),Z7801,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z721,(R Z4903 u72 72),Z721,Z721⟩,⟨(R u38 Z1723 38),(R (R Z6476 u44 44) u108 108),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2545 49),(R Z7276 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3517⟩,⟨⟨(R u24 Z983 24),Z5134,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1944 38),(R Z6908 u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2870,Z7580,Z2870,Z2870⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4458 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1296,(R (R Z5581 u90 90) u120 120),Z1296,Z1296⟩,⟨Z2189,(R Z7052 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z7715 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4794 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1471 u31 31),(R Z6036 u82 82),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2401,(R (R (R Z7197 u44 44) u82 82) u108 108),Z2401,Z2401⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7832,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4969 u76 76) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1791,(R (R Z6552 u44 44) u108 108),Z1791,Z1791⟩,⟨(R u113 Z2633 113),(R (R Z7338 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3602⟩,⟨⟨(R u87 Z1065 87),Z5245,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R u38 Z2042 38),Z6942,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2953 113),Z7614,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26784 ok26784)
