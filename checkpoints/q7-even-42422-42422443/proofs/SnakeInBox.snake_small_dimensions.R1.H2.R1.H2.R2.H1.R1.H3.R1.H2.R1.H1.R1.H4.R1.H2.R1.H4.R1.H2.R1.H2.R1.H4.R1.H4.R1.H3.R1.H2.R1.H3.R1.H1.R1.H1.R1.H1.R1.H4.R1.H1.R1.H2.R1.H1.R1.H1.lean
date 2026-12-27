import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s24176 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810743601377476654) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 14362968150) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672045589) (lf 851980) (lf 64327672045589) (lf 64327672045589)) (lf 8255135803)) (node (node (lf 79174032212100) (lf 131955086876784) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929061900174174208146) (lf 738671709124853780) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1135028616763637916) (lf 972858890352525332) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3178773)) (node (node (lf 46732801155093) (lf 864791188308672536) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719541) (lf 9126903816) (lf 106115288719541) (lf 106115288719541)) (node (lf 13282196222757368004648) (lf 9003074047650059616292) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3178833)) (node (node (lf 221207) (lf 12885426216) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 7969885227341442498568) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 891813888269008952) (lf 16577880275) (lf 16577880275)) (lf 878287698908119056))) (node (node (node (lf 1204363) (lf 864791194952532022) (lf 1204363) (lf 1204363)) (node (lf 3959775243) (lf 119861129461846) (lf 3959775243) (lf 3959775243)) (node (lf 1108004270019068054) (lf 1062968266563715084) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 14020102025499227619436)) (node (node (lf 13624500363) (lf 702640708586242064) (lf 13624500363) (lf 13624500363)) (node (lf 99517816152213) (lf 882796792805621798) (lf 99517816152213) (lf 99517816152213)) (node (lf 1925349) (lf 7231889378995314442276) (lf 1925349) (lf 1925349)) (lf 3178789)) (node (node (lf 3691192343) (lf 16643981336) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078634) (lf 6272631650169745866760) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15772246187) (lf 134151559610406) (lf 15772246187) (lf 15772246187)) (lf 3211609)) (node (node (lf 855771900466610318) (lf 11677630510) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 120960038027460) (lf 9003074032256896827400) (lf 120960038027460) (lf 120960038027460)) (node (lf 139104933028083) (lf 13556842570) (lf 139104933028083) (lf 139104933028083)) (lf 107214597963800))) (node (node (node (lf 4630814725) (lf 981886984287633466) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594819598) (lf 1135024767532761174) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357895706) (lf 93468420816916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007711)) (node (node (lf 11745239183) (lf 102264245534736) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 15838576735) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315726437) (lf 8707691955289546227748) (lf 7315726437) (lf 7315726437)) (lf 3162419)) (node (node (lf 84628054252200188107210760) (lf 8855247889082935050268) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1441222253865320480) (lf 747672311913824264) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1135039063399416012) (lf 8707691958588081111082) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3309929)) (node (node (lf 319523) (lf 981883680853753908) (lf 319523) (lf 319523)) (node (lf 22549217296) (lf 972867685371379724) (lf 22549217296) (lf 22549217296)) (node (lf 8121147447) (lf 8117477227315245695044) (lf 8121147447) (lf 8121147447)) (lf 819744752848519196))) (node (node (node (lf 13355786375) (lf 13826023502) (lf 13355786375) (lf 13355786375)) (node (lf 16107552912) (lf 972852292678778888) (lf 16107552912) (lf 16107552912)) (node (lf 68725718605909) (lf 7305793440084505690132) (lf 68725718605909) (lf 68725718605909)) (lf 3162371)) (node (node (lf 5570207763) (lf 112160655245336) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558569) (lf 1062960569982378058) (lf 35737953558569) (lf 35737953558569)) (node (lf 1099008066820014244) (lf 8707745998485074772004) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3547567)) (node (node (lf 51129237069845) (lf 810743593928343592) (lf 51129237069845) (lf 51129237069845)) (node (lf 11953940565910645915652) (lf 7969822176946659196936) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040714415) (lf 11946229810) (lf 16040714415) (lf 16040714415)) (lf 3506553)) (node (node (lf 1026919682161262724) (lf 1080966172667183162) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 64327403610195) (lf 945849385739436044) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305946681) (lf 9002956974950468698186) (lf 66528305946681) (lf 66528305946681)) (lf 1116999920441557020)))) (node (node (node (node (lf 155655) (lf 13087653934) (lf 155655) (lf 155655)) (node (lf 31338833174537) (lf 16913105020) (lf 31338833174537) (lf 31338833174537)) (node (lf 47834326425623) (lf 972885277557686284) (lf 47834326425623) (lf 47834326425623)) (lf 16980598971)) (node (node (lf 9664798852) (lf 963883583041880142) (lf 9664798852) (lf 9664798852)) (node (lf 64325255864371) (lf 81370840555540) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832836769) (lf 6272640672762163413028) (lf 14832836769) (lf 14832836769)) (lf 3375385)) (node (node (lf 83418980840616371454885892) (lf 12482723864) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105565532897460) (lf 945830694041518088) (lf 105565532897460) (lf 105565532897460)) (node (lf 7449976939) (lf 765703203097755686) (lf 7449976939) (lf 7449976939)) (lf 3293521)) (node (node (lf 516111) (lf 13825065000) (lf 516111) (lf 516111)) (node (lf 120410416455883) (lf 8117513223126915891208) (lf 120410416455883) (lf 120410416455883)) (node (lf 16309182643) (lf 972878681561825336) (lf 16309182643) (lf 16309182643)) (lf 864780748316999696))) (node (node (node (lf 1597587) (lf 107214598209590) (lf 1597587) (lf 1597587)) (node (lf 1053937981793255562) (lf 136354072559706) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526426882133) (lf 90169885884436) (lf 66526426882133) (lf 66526426882133)) (lf 14020102025498824900700)) (node (node (lf 1946263557) (lf 6641530507245635469328) (lf 1946263557) (lf 1946263557)) (node (lf 134702591025317) (lf 1062942977796333610) (lf 134702591025317) (lf 134702591025317)) (node (lf 1925351) (lf 765702103586127908) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 14429642899) (lf 117661435084824) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 7305649318299359805448) (lf 532543) (lf 532543)) (node (lf 7584194661) (lf 9002893904764476096550) (lf 7584194661) (lf 7584194661)) (lf 3391835)) (node (node (lf 4362346525) (lf 918839889179967540) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 945837291111350284) (lf 1695823) (lf 1695823)) (node (lf 139104933028021) (lf 14496366680) (lf 139104933028021) (lf 139104933028021)) (lf 13691805720))) (node (node (node (lf 11074183301) (lf 12886237248) (lf 11074183301) (lf 11074183301)) (node (lf 11745419407) (lf 981902372551442516) (lf 11745419407) (lf 11745419407)) (node (lf 138003542139083) (lf 7748461254658811691028) (lf 138003542139083) (lf 138003542139083)) (lf 2056439)) (node (node (lf 13892968591) (lf 9664364560) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 945863680263340100) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852630117) (lf 115459727441956) (lf 7852630117) (lf 7852630117)) (lf 3359035)) (node (node (lf 6107389979) (lf 13691486236) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 93467615510536) (lf 581699) (lf 581699)) (node (lf 7584211023) (lf 11409358890) (lf 7584211023) (lf 7584211023)) (lf 3285391)) (node (node (lf 1368227) (lf 105565330604086) (lf 1368227) (lf 1368227)) (node (lf 50033618231379) (lf 765703198936973324) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 945863680867319876) (lf 16712130791) (lf 16712130791)) (lf 10469269532))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (node (lf 32439284441139) (lf 90166329114636) (lf 32439284441139) (lf 32439284441139)) (node (lf 1567320846287716436) (lf 8117450179329202356244) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3285391)) (node (node (lf 12013707411) (lf 100059182333976) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 1098993765584617535) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047274535) (lf 909817291662245924) (lf 7047274535) (lf 7047274535)) (lf 3260741)) (node (node (lf 10478164980977407000588) (lf 12080021544) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125357547602052) (lf 107761266884616) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584194665) (lf 108863999754296) (lf 7584194665) (lf 7584194665)) (lf 3375485)) (node (node (lf 56628540153895) (lf 119859653066816) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132995624981) (lf 12348489740) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955257345633878072) (lf 990907373722501202) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 102265520603176)))) (node (node (node (node (lf 1138821) (lf 107214061338670) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 131955220676686) (lf 57728185999397) (lf 57728185999397)) (node (lf 135804250415315) (lf 108858631045132) (lf 135804250415315) (lf 135804250415315)) (lf 16846250171)) (node (node (lf 2885787659) (lf 119859854393428) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 891802892548751396) (lf 31339638464533) (lf 31339638464533)) (node (lf 1802400) (lf 7305658340891777351716) (lf 1802400) (lf 1802400)) (lf 3391773)) (node (node (lf 85771907383428) (lf 1116998268757737496) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261812) (lf 6051198663690790535176) (lf 136352328261812) (lf 136352328261812)) (node (lf 16040960235) (lf 7969822193439333613606) (lf 16040960235) (lf 16040960235)) (lf 3227987)) (node (node (lf 1319055) (lf 16107044904) (lf 1319055) (lf 1319055)) (node (lf 8634004080183119200394) (lf 972852293282758664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727597867109) (lf 118760409858116) (lf 68727597867109) (lf 68727597867109)) (lf 112163273441296))) (node (node (node (lf 1409359877) (lf 1135007172595253302) (lf 1409359877) (lf 1409359877)) (node (lf 7315218469) (lf 138555109113976) (lf 7315218469) (lf 7315218469)) (node (lf 1549304248486510676) (lf 8707601874500905631764) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 139105000128748)) (node (node (lf 3154255887) (lf 9297861653864642740240) (lf 3154255887) (lf 3154255887)) (node (lf 1098979476296319140) (lf 13288333382) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1990891) (lf 8707664933691781955620) (lf 1990891) (lf 1990891)) (lf 3522857)) (node (node (lf 963870385950048390) (lf 138546787287064) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581247) (lf 8117306057544056471560) (lf 1581247) (lf 1581247)) (node (lf 132507057873101) (lf 9002956955159259398182) (lf 132507057873101) (lf 132507057873101)) (lf 3293533)) (node (node (lf 10805813393) (lf 12080283700) (lf 10805813393) (lf 10805813393)) (node (lf 113813078204559) (lf 765702099425329164) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298276040563618513076) (lf 134155183489116) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 117660831105048))) (node (node (node (lf 1006706695) (lf 927848738507571264) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971407) (lf 107764958093380) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410684874907) (lf 108861583835156) (lf 120410684874907) (lf 120410684874907)) (lf 1958079)) (node (node (lf 1140957193) (lf 138548129792016) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 1062957271447494724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564517) (lf 129753378816036) (lf 7852564517) (lf 7852564517)) (lf 3506491)) (node (node (lf 14698127515) (lf 131951865233436) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 8707628889501600137224) (lf 1630403) (lf 1630403)) (node (lf 16175194347) (lf 8117459198623085019178) (lf 16175194347) (lf 16175194347)) (lf 3539313)) (node (node (lf 3557105701) (lf 12214501430) (lf 3557105701) (lf 3557105701)) (node (lf 102158438020455122562727954) (lf 891803990382395404) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 990899677141106756) (lf 16577880247) (lf 16577880247)) (lf 927831143905607708))) (node (node (node (lf 22541666164743) (lf 16107724912) (lf 22541666164743) (lf 22541666164743)) (node (lf 92487031319405306755432466) (lf 107758515421196) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16980353243) (lf 9002902902068126203924) (lf 16980353243) (lf 16980353243)) (lf 3227913)) (node (node (lf 12013756563) (lf 138546786926616) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023605) (lf 120953259155548) (lf 66524816023605) (lf 66524816023605)) (node (lf 16577781959) (lf 8707809048879858073636) (lf 16577781959) (lf 16577781959)) (lf 3211591)) (node (node (lf 87971467575444) (lf 981883680853491752) (lf 87971467575444) (lf 87971467575444)) (node (lf 12027736546106338197510) (lf 9127657480) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990771) (lf 12348883000) (lf 1990771) (lf 1990771)) (lf 3539325)) (node (node (lf 88859811084653856798556166) (lf 927853686309896256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51133264076869) (lf 1062950674377408524) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905641107641) (lf 1098993765584797778) (lf 136905641107641) (lf 136905641107641)) (lf 13691543592)))) (node (node (node (node (lf 1138823) (lf 1135002774548742190) (lf 1138823) (lf 1138823)) (node (lf 10920940896786378440712) (lf 14630469716) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 135804250415255) (lf 990907372917112844) (lf 135804250415255) (lf 135804250415255)) (lf 68727732084845)) (node (node (lf 5033517067) (lf 981902379597906006) (lf 5033517067) (lf 5033517067)) (node (lf 11363716797751741415444) (lf 990882084351082532) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 942183) (lf 747687705076613156) (lf 942183) (lf 942183)) (lf 3408159)) (node (node (lf 98966516703364) (lf 688152) (lf 98966516703364) (lf 98966516703364)) (node (lf 138001260109995) (lf 7748299118475156291592) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040943819) (lf 115459861659686) (lf 16040943819) (lf 16040943819)) (lf 3424599)) (node (node (lf 1564827) (lf 136347495596072) (lf 1564827) (lf 1564827)) (node (lf 130305886871749) (lf 8707854069482969071624) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329169461) (lf 134153572876356) (lf 68727329169461) (lf 68727329169461)) (lf 107212852920344))) (node (node (node (lf 2483134469) (lf 112162669617210) (lf 2483134469) (lf 2483134469)) (node (lf 164933992218636) (lf 1135020369486250062) (lf 164933992218636) (lf 164933992218636)) (node (lf 1794139) (lf 7305658332095684329492) (lf 1794139) (lf 1794139)) (lf 1056891)) (node (node (lf 5301723143) (lf 95667175669776) (lf 5301723143) (lf 5301723143)) (node (lf 1098979476296204436) (lf 14496292952) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1990819) (lf 7453313358275015016484) (lf 1990819) (lf 1990819)) (lf 3359023)) (node (node (lf 48929945329673) (lf 85767544438812) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 6567788562548890320904) (lf 1581121) (lf 1581121)) (node (lf 139104396091597) (lf 97867943788586) (lf 139104396091597) (lf 139104396091597)) (lf 3228003)) (node (node (lf 1319057) (lf 136351522422836) (lf 1319057) (lf 1319057)) (node (lf 130855776862350) (lf 882795691481792524) (lf 130855776862350) (lf 130855776862350)) (node (lf 2023543) (lf 8117459212916736180292) (lf 2023543) (lf 2023543)) (lf 89620666974236))) (node (node (node (lf 4765048839) (lf 1135014321366990912) (lf 4765048839) (lf 4765048839)) (node (lf 16174669969) (lf 9127321608) (lf 16174669969) (lf 16174669969)) (node (lf 1126020867820241050) (lf 120956211920916) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 8658067521)) (node (node (lf 10805715081) (lf 1134986279256752144) (lf 10805715081) (lf 10805715081)) (node (lf 1515577) (lf 945866978798223434) (lf 1515577) (lf 1515577)) (node (lf 15906676901) (lf 7748515306650433257508) (lf 15906676901) (lf 15906676901)) (lf 3440961)) (node (node (lf 14698373275) (lf 112160655704092) (lf 14698373275) (lf 14698373275)) (node (lf 1459221260487139394) (lf 101164197019656) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040943823) (lf 1062942977796407338) (lf 16040943823) (lf 16040943823)) (lf 3375481)) (node (node (lf 98967120789636) (lf 1080963973643927606) (lf 98967120789636) (lf 98967120789636)) (node (lf 1089988771729391762) (lf 1062940778772611084) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9150697582724241866934) (lf 9003074065242245660740) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 981874339434151964))) (node (node (node (lf 9740061028098481635332) (lf 13691543636) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 133603213615283) (lf 118753631862796) (lf 133603213615283) (lf 133603213615283)) (node (lf 16980353229) (lf 8117513229723985657876) (lf 16980353229) (lf 16980353229)) (lf 3293453)) (node (node (lf 1220629) (lf 12080021528) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 738665108095467528) (lf 35737953443865) (lf 35737953443865)) (node (lf 66528037642343) (lf 990882084955062308) (lf 66528037642343) (lf 66528037642343)) (lf 3162443)) (node (node (lf 270363) (lf 12214255656) (lf 270363) (lf 270363)) (node (lf 963883583311200390) (lf 7969876220142187741192) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577896691) (lf 882806689014251576) (lf 16577896691) (lf 16577896691)) (lf 3506559)) (node (node (lf 819750800901554310) (lf 1080969471202066496) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933972254741) (lf 13556596748) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905573990584) (lf 1099008059235991656) (lf 136905573990584) (lf 136905573990584)) (lf 119859854393384))))) (node (node (node (node (node (lf 90117) (lf 819750800632234030) (lf 90117) (lf 90117)) (node (lf 31338833174565) (lf 14631403610) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327135043605) (lf 15838576652) (lf 64327135043605) (lf 64327135043605)) (lf 16980599027)) (node (node (lf 79174032212100) (lf 131955087138928) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929061901273685835922) (lf 882786897200971796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778331) (lf 9002983966861419020308) (lf 778331) (lf 778331)) (lf 3277077)) (node (node (lf 46732801187861) (lf 12214255640) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614297269) (lf 882780298318807048) (lf 136901614297269) (lf 136901614297269)) (node (lf 13282196226605860044840) (lf 6789167522324991524902) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3211601)) (node (node (lf 221199) (lf 1116998268757737512) (lf 221199) (lf 221199)) (node (lf 12175328519692063694914) (lf 8707754990291166740488) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880243) (lf 7969903268128231079992) (lf 16577880243) (lf 16577880243)) (lf 89619861667856))) (node (node (node (lf 1335435) (lf 13087719478) (lf 1335435) (lf 1335435)) (node (lf 7181131819) (lf 131955757547606) (lf 7181131819) (lf 7181131819)) (node (lf 1108004270018969750) (lf 1098997064119549964) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 14020102025499227619420)) (node (node (lf 15944059559947) (lf 810727101253746704) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702322573477) (lf 1062940778773078054) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990885) (lf 7305676355290286866468) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 5838675991) (lf 16912449560) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078618) (lf 6567779555349635563528) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1941613) (lf 7453367402570055188518) (lf 1941613) (lf 1941613)) (lf 3227993)) (node (node (lf 1318945) (lf 131953073193006) (lf 1318945) (lf 1318945)) (node (lf 129756131049668) (lf 738671705165299724) (lf 129756131049668) (lf 129756131049668)) (node (lf 136905641320629) (lf 129755928952906) (lf 136905641320629) (lf 136905641320629)) (lf 107214866432024))) (node (node (node (lf 10000343173) (lf 981891933633462330) (lf 10000343173) (lf 10000343173)) (node (lf 11745452199) (lf 963883575726997582) (lf 11745452199) (lf 11745452199)) (node (lf 121510733439179) (lf 97866467393556) (lf 121510733439179) (lf 121510733439179)) (lf 974959)) (node (node (lf 13892722831) (lf 105562780467216) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 16375513183) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852597349) (lf 107763145932836) (lf 7852597349) (lf 7852597349)) (lf 3424565)) (node (node (lf 84628054252200188107194376) (lf 105563585773596) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12953526433) (lf 8707610875103090622472) (lf 12953526433) (lf 12953526433)) (node (lf 1135037413930598604) (lf 107763548586026) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3195245)) (node (node (lf 352291) (lf 1080962874132299828) (lf 352291) (lf 352291)) (node (lf 184725470298128) (lf 90166933094412) (lf 184725470298128) (lf 184725470298128)) (node (lf 7986798679) (lf 9002920942854914785348) (lf 7986798679) (lf 7986798679)) (lf 878301993364799516))) (node (node (node (lf 11208351879) (lf 688163) (lf 11208351879) (lf 11208351879)) (node (lf 131954281660560) (lf 990866691188293640) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398294557) (lf 7453367392674450538516) (lf 51133398294557) (lf 51133398294557)) (lf 3187075)) (node (node (lf 5570453523) (lf 85767544340504) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 990907373118521426) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892455) (lf 9002893903664964468772) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 51129237020685) (lf 11677319208) (lf 51129237020685) (lf 51129237020685)) (node (lf 125907840311429) (lf 8117396129536604045320) (lf 125907840311429) (lf 125907840311429)) (node (lf 8855513644349823500462) (lf 129754318340146) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539321)) (node (node (lf 1368103) (lf 13691781184) (lf 1368103) (lf 1368103)) (node (lf 48933972369429) (lf 972870983906312204) (lf 48933972369429) (lf 48933972369429)) (node (lf 66527500640313) (lf 9003002010946742485066) (lf 66527500640313) (lf 66527500640313)) (lf 1135014318951071772)))) (node (node (node (node (lf 155659) (lf 112161864310830) (lf 155659) (lf 155659)) (node (lf 57728185999399) (lf 13825114190) (lf 57728185999399) (lf 57728185999399)) (node (lf 103367511432038939215151126) (lf 107759119400972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16846315739)) (node (node (lf 1138699) (lf 981897981551394894) (lf 1138699) (lf 1138699)) (node (lf 29140480991253) (lf 1062930883168428052) (lf 29140480991253) (lf 29140480991253)) (node (lf 1802456) (lf 6789149506826970382372) (lf 1802456) (lf 1802456)) (lf 3424537)) (node (node (lf 99516339626131) (lf 12885426200) (lf 99516339626131) (lf 99516339626131)) (node (lf 1116998273120780468) (lf 990866690986311688) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7315742795) (lf 8707628905994274553894) (lf 7315742795) (lf 7315742795)) (lf 3342673)) (node (node (lf 86441664369572614215221262) (lf 688168) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206509478091) (lf 945830695518486536) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224480056519836713138) (lf 990893080071340088) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939924496))) (node (node (node (lf 7158066364012550996100) (lf 981884785264377910) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 138553095848026) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48934106603545) (lf 7231862348601457147924) (lf 48934106603545) (lf 48934106603545)) (lf 139105067245805)) (node (node (lf 9887580933094851559428) (lf 85771570872336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134702591025301) (lf 882803389875388466) (lf 134702591025301) (lf 134702591025301)) (node (lf 1990887) (lf 8707628904894762926116) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 12282159239) (lf 981897974504865816) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 7453223270889304653832) (lf 516155) (lf 516155)) (node (lf 8389533805) (lf 891803992664358950) (lf 8389533805) (lf 8389533805)) (lf 3490139)) (node (node (lf 2214797329) (lf 864790090139303988) (lf 2214797329) (lf 2214797329)) (node (lf 5302214727) (lf 990873288056143884) (lf 5302214727) (lf 5302214727)) (node (lf 136905641205941) (lf 129756868477016) (lf 136905641205941) (lf 136905641205941)) (lf 113262784528408))) (node (node (node (lf 13221666949) (lf 13087801408) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 1080983764853276756) (lf 16040452263) (lf 16040452263)) (node (lf 121510733373595) (lf 828743702276407316) (lf 121510733373595) (lf 121510733373595)) (lf 2056431)) (node (node (lf 7600842263877932630150) (lf 119856431841296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 972885278027612228) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315693637) (lf 118758262374436) (lf 7315693637) (lf 7315693637)) (lf 3391803)) (node (node (lf 10537361555) (lf 113260167282716) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 7231889363602151653384) (lf 614467) (lf 614467)) (node (lf 7584210991) (lf 129753781469226) (lf 7584210991) (lf 7584210991)) (lf 3441009)) (node (node (lf 1400995) (lf 9150449851752004452406) (lf 1400995) (lf 1400995)) (node (lf 63227757764691) (lf 828753594659684364) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130775) (lf 9002956971651933814852) (lf 16712130775) (lf 16712130775)) (lf 10940022812))) (node (node (node (lf 13356032135) (lf 14631067738) (lf 13356032135) (lf 13356032135)) (node (lf 32439284424723) (lf 97862910623756) (lf 32439284424723) (lf 32439284424723)) (node (lf 1567303803656110108) (lf 882786897804951572) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3293443)) (node (node (lf 14161191059) (lf 105557411561496) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 990910671653404760) (lf 66524279136281) (lf 66524279136281)) (node (lf 6912794663) (lf 8707773020082839044132) (lf 6912794663) (lf 6912794663)) (lf 3293509)) (node (node (lf 10478164982626875768844) (lf 112162266054696) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1026932878448541828) (lf 108860778528776) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13577380161132323242088) (lf 111063023042616) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3391869)) (node (node (lf 56628540137479) (lf 131954281152576) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327135158341) (lf 882806686598234124) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554777) (lf 8707854110164899299410) (lf 136905775554777) (lf 136905775554777)) (lf 105564055535656)))) (node (node (node (node (lf 1204357) (lf 981880387217866798) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 136353267253326) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311441748119) (lf 1062958370958917644) (lf 119311441748119) (lf 119311441748119)) (lf 16846119099)) (node (node (lf 5033271307) (lf 131948912214051) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864357) (lf 909817291058266148) (lf 64325255864357) (lf 64325255864357)) (node (lf 1769632) (lf 7453232293481722200100) (lf 1769632) (lf 1769632)) (lf 3490077)) (node (node (lf 98966516703378) (lf 1135012667535654936) (lf 98966516703378) (lf 98966516703378)) (node (lf 1531963) (lf 6567707497755597504520) (lf 1531963) (lf 1531963)) (node (lf 16846266603) (lf 828753597881057318) (lf 16846266603) (lf 16846266603)) (lf 3277139)) (node (node (lf 1564833) (lf 16643981352) (lf 1564833) (lf 1564833)) (node (lf 8634058123378647646346) (lf 8707836055084459556872) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727597867093) (lf 120959433146436) (lf 68727597867093) (lf 68727597867093)) (lf 107212048072720))) (node (node (node (lf 2483101701) (lf 1135014320695902262) (lf 2483101701) (lf 2483101701)) (node (lf 7315218445) (lf 113263388557390) (lf 7315218445) (lf 7315218445)) (node (lf 1549287205854937112) (lf 9002749779680795328532) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 139105000128732)) (node (node (lf 5301739535) (lf 9664004112) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476296319124) (lf 13556768842) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1925315) (lf 101166076067876) (lf 1925315) (lf 1925315)) (lf 3391789)) (node (node (lf 13745439023113) (lf 810733698323644444) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564859) (lf 738665112659066888) (lf 1564859) (lf 1564859)) (node (lf 139104127639757) (lf 972868785957175334) (lf 139104127639757) (lf 139104127639757)) (lf 3318163)) (node (node (lf 12953329821) (lf 117659824472116) (lf 12953329821) (lf 12953329821)) (node (lf 130855776895174) (lf 801730896981164044) (lf 130855776895174) (lf 130855776895174)) (node (lf 1135043461982863540) (lf 15838576744) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 119859854393368))) (node (node (node (lf 2617319431) (lf 981890282822516800) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 74773166129160) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855771) (lf 111060607123476) (lf 138003407855771) (lf 138003407855771)) (lf 137455464202430)) (node (node (lf 2214731789) (lf 112159850397712) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 909835982755938374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6778560549) (lf 134151425392676) (lf 6778560549) (lf 6778560549)) (lf 3350935)) (node (node (lf 12550627475) (lf 136349911810076) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 97865662087176) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 8707755008982864412714) (lf 16175194343) (lf 16175194343)) (lf 3277173)) (node (node (lf 2751766533) (lf 117659958689846) (lf 2751766533) (lf 2751766533)) (node (lf 133605361377491) (lf 909818389160312844) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 9003002007648207601732) (lf 16577781975) (lf 16577781975)) (lf 927848736091652124))) (node (node (node (lf 22541666230281) (lf 16644595832) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816619602099) (lf 108858027065356) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832853149) (lf 7748542319452104507412) (lf 14832853149) (lf 14832853149)) (lf 3293449)) (node (node (lf 14161240211) (lf 11677319192) (lf 14161240211) (lf 14161240211)) (node (lf 31339638497305) (lf 1062970465587028060) (lf 31339638497305) (lf 31339638497305)) (node (lf 16577781927) (lf 9002956954059747770404) (lf 16577781927) (lf 16577781927)) (lf 3227975)) (node (node (lf 120957017759898) (lf 1080962874132037672) (lf 120957017759898) (lf 120957017759898)) (node (lf 12027736550504384708614) (lf 129751499767816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852679251) (lf 129754720993336) (lf 7852679251) (lf 7852679251)) (lf 3359103)) (node (node (lf 88859811120682653817520134) (lf 112163071623232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327672078421) (lf 1098979471933243404) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905708437720) (lf 9003074072938827055186) (lf 136905708437720) (lf 136905708437720)) (lf 113262784528424)))) (node (node (node (node (lf 1204359) (lf 1135014320159031342) (lf 1204359) (lf 1204359)) (node (lf 10920940896786378424328) (lf 16107044948) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 135804116164807) (lf 115455700910092) (lf 135804116164807) (lf 135804116164807)) (lf 70926889558125)) (node (node (lf 11476787339) (lf 1135024766928781398) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 90166933577764) (lf 101716973740197) (lf 101716973740197)) (node (lf 942187) (lf 8707610890496253411364) (lf 942187) (lf 942187)) (lf 3440927)) (node (node (lf 1237015) (lf 14362001432) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 8117233999950018412552) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040943787) (lf 120957419880486) (lf 16040943787) (lf 16040943787)) (lf 3490135)) (node (node (lf 1237135) (lf 138546787287080) (lf 1237135) (lf 1237135)) (node (lf 130306960629963) (lf 9003001974662858768392) (lf 130306960629963) (lf 130306960629963)) (node (lf 112434676557187077582389300) (lf 118760544075846) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 13086556184))) (node (node (node (lf 4630618117) (lf 112163273785402) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 117661435084884) (lf 1433647) (lf 1433647)) (node (lf 51133398278219) (lf 7748380189865518874644) (lf 51133398278219) (lf 51133398278219)) (lf 1056887)) (node (node (lf 5301985295) (lf 98965710602256) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 852031) (lf 1499191) (lf 1499191)) (node (lf 1597603) (lf 7969822192339821985828) (lf 1597603) (lf 1597603)) (lf 3408175)) (node (node (lf 84628054144109948558278664) (lf 7084360458003596869660) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1441187619047669792) (lf 6789149491433807593480) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 139104127590605) (lf 101166478721066) (lf 139104127590605) (lf 139104127590605)) (lf 3309923)) (node (node (lf 1581217) (lf 138550545711156) (lf 1581217) (lf 1581217)) (node (lf 1071970524325265550) (lf 891802890870751244) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147507) (lf 8707755023276515573828) (lf 8121147507) (lf 8121147507)) (lf 107212853018652))) (node (node (node (lf 9597689991) (lf 1671331) (lf 9597689991) (lf 9597689991)) (node (lf 16174817425) (lf 882780300131205128) (lf 16174817425) (lf 16174817425)) (node (lf 1126020867820175514) (lf 9932963860) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 8658034801)) (node (node (lf 87970662170760) (lf 9298140877041540218896) (lf 87970662170760) (lf 87970662170760)) (node (lf 35737953558581) (lf 972888576562495562) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443547845) (lf 7969876235535350530084) (lf 16443547845) (lf 16443547845)) (lf 3473729)) (node (node (lf 8043618171440365453450) (lf 963882480913006620) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459212463387459588) (lf 7231952413996934955016) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040943791) (lf 101167015591986) (lf 16040943791) (lf 16040943791)) (lf 3408249)) (node (node (lf 125356406513826) (lf 12482936890) (lf 125356406513826) (lf 125356406513826)) (node (lf 1089990970752647314) (lf 11408850956) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2039929) (lf 9002956972751445442630) (lf 2039929) (lf 2039929)) (lf 981891931620196380))) (node (node (node (lf 9740061028098951421958) (lf 13691805780) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 6863008549520194945170) (lf 120952655151116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832738461) (lf 945837292588253204) (lf 14832738461) (lf 14832738461)) (lf 3326221)) (node (node (lf 15944596496403) (lf 112162266054680) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023593) (lf 747672307484426248) (lf 66524816023593) (lf 66524816023593)) (node (lf 66528037642281) (lf 9003001990056021557284) (lf 66528037642281) (lf 66528037642281)) (lf 3195211)) (node (node (lf 270359) (lf 1116992771199516712) (lf 270359) (lf 270359)) (node (lf 1035941177349128326) (lf 8117450172732132589576) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846332147) (lf 8707746009480191049784) (lf 16846332147) (lf 16846332147)) (lf 3539327)) (node (node (lf 1035927981531652258) (lf 1135012667535818816) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 64327403610133) (lf 14093533196) (lf 64327403610133) (lf 64327403610133)) (lf 2056315) (lf 136352529055784))))) (node (node (node (node (node (lf 548869) (lf 837765199141748782) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 16107798640) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 16375513100) (lf 1761367) (lf 1761367)) (lf 16980599019)) (node (node (lf 9195012228) (lf 138552156905596) (lf 9195012228) (lf 9195012228)) (node (lf 1482805) (lf 909808494965243924) (lf 1482805) (lf 1482805)) (node (lf 778327) (lf 9003001981259928535060) (lf 778327) (lf 778327)) (lf 3293461)) (node (node (lf 83418980732527781374738436) (lf 1116992771199516696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136902151184567) (lf 891787497707765768) (lf 136902151184567) (lf 136902151184567)) (node (lf 13282196226605860028456) (lf 93469628776486) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3244369)) (node (node (lf 778267) (lf 1135012667535654952) (lf 778267) (lf 778267)) (node (lf 12175256455500754599946) (lf 8707773004689676255240) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315731) (lf 909828286778523704) (lf 16846315731) (lf 16846315731)) (lf 783715955024183312))) (node (node (node (lf 1597579) (lf 112163273752630) (lf 1597579) (lf 1597579)) (node (lf 837765199679471754) (lf 136353804124246) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1108003719927611542) (lf 1098999263142838284) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14020102025499227553884)) (node (node (lf 1946263563) (lf 9663873040) (lf 1946263563) (lf 1946263563)) (node (lf 134702322573461) (lf 12819185706) (lf 134702322573461) (lf 134702322573461)) (node (lf 1876163) (lf 7748398213060121411620) (lf 1876163) (lf 1876163)) (lf 3260709)) (node (node (lf 5838921751) (lf 113263388508184) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998013082) (lf 6789140484234552836104) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7584194667) (lf 7748515307749944885286) (lf 7584194667) (lf 7584194667)) (lf 3277145)) (node (node (lf 2214830105) (lf 7084369478396991160372) (lf 2214830105) (lf 2214830105)) (node (lf 129757137707210) (lf 9932275724) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104664576181) (lf 14093713490) (lf 139104664576181) (lf 139104664576181)) (lf 1597464))) (node (node (node (lf 11074084997) (lf 1135009371618508858) (lf 11074084997) (lf 11074084997)) (node (lf 11745452175) (lf 981897974504915022) (lf 11745452175) (lf 11745452175)) (node (lf 138003542139091) (lf 101165002326036) (lf 138003542139091) (lf 138003542139091)) (lf 974943)) (node (node (lf 13892706443) (lf 13691387920) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 891820484734795844) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047258181) (lf 108862657576996) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 3959660571) (lf 864776895999770652) (lf 3959660571) (lf 3959660571)) (node (lf 106115624272032) (lf 9002758780282980319240) (lf 106115624272032) (lf 106115624272032)) (node (lf 1135039063399366860) (lf 108863060230186) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3260781)) (node (node (lf 417827) (lf 1135006070466052148) (lf 417827) (lf 417827)) (node (lf 184725470298128) (lf 1062939679260966924) (lf 184725470298128) (lf 184725470298128)) (node (lf 7986667575) (lf 7969939303522319876164) (lf 7986667575) (lf 7986667575)) (lf 837759151358033948))) (node (node (node (lf 13355835527) (lf 688195) (lf 13355835527) (lf 13355835527)) (node (lf 16107700368) (lf 1062924286098661384) (lf 16107700368) (lf 16107700368)) (node (lf 68725718605853) (lf 7748515297854340235284) (lf 68725718605853) (lf 68725718605853)) (lf 3219847)) (node (node (lf 10134659219) (lf 1080949679992307736) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 115455701016658) (lf 66524816023607) (lf 66524816023607)) (node (lf 7449944167) (lf 891802893152731172) (lf 7449944167) (lf 7449944167)) (lf 3195205)) (node (node (lf 10478164982626875818004) (lf 819754091852234792) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125358017388738) (lf 828737105206640648) (lf 125358017388738) (lf 125358017388738)) (node (lf 1974385) (lf 134152364916786) (lf 1974385) (lf 1974385)) (lf 3187075)) (node (node (lf 30239724216359) (lf 113262583201856) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132995625029) (lf 93465468026892) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950812216) (lf 1062960569982451786) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 95668450738216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112163273687086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 117661569302606) (lf 57727112241161) (lf 57727112241161)) (node (lf 103367511432038939215052822) (lf 1062957271447273484) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16846315707)) (node (node (lf 1006739467) (lf 1135020368882270286) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412517) (lf 12819136548) (lf 64324987412517) (lf 64324987412517)) (node (lf 14765719712) (lf 91270471270436) (lf 14765719712) (lf 14765719712)) (lf 3490073)) (node (node (lf 99516339626117) (lf 112163071459352) (lf 99516339626117) (lf 99516339626117)) (node (lf 136351858475188) (lf 74773770108936) (lf 136351858475188) (lf 136351858475188)) (node (lf 7315742763) (lf 97867675353126) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 1319067) (lf 14362001448) (lf 1319067) (lf 1319067)) (node (lf 113813212455051) (lf 8707809033486695284744) (lf 113813212455051) (lf 113813212455051)) (node (lf 2007157) (lf 1062950674377801784) (lf 2007157) (lf 2007157)) (lf 13087408144))) (node (node (node (lf 1089541) (lf 981891933365026870) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 136355548954736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526426882073) (lf 7748371182666264117268) (lf 66526426882073) (lf 66526426882073)) (lf 139105067180253)) (node (node (lf 1171471) (lf 702640712344371216) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 12819300408) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892547) (lf 9002776810074652622884) (lf 1892547) (lf 1892547)) (lf 3309863)) (node (node (lf 14429642887) (lf 131948912214040) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 7748371176069194350600) (lf 516151) (lf 516151)) (node (lf 13429788193594314408036) (lf 8707755006783841157158) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244381)) (node (node (lf 4362346521) (lf 13691682868) (lf 4362346521) (lf 4362346521)) (node (lf 7449731147) (lf 1098959680723648524) (lf 7449731147) (lf 7449731147)) (node (lf 139104664461493) (lf 134154915053656) (lf 139104664461493) (lf 139104664461493)) (lf 13086916632))) (node (node (node (lf 13221798021) (lf 112163273834560) (lf 13221798021) (lf 13221798021)) (node (lf 16040452239) (lf 1117024657037197396) (lf 16040452239) (lf 16040452239)) (node (lf 138003542139035) (lf 9002839851673342902292) (lf 138003542139035) (lf 138003542139035)) (lf 2023663)) (node (node (lf 1187857) (lf 131951059927056) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 990899676537126980) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315693605) (lf 120957285662756) (lf 7315693605) (lf 7315693605)) (lf 3440955)) (node (node (lf 10537361547) (lf 10469670940) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 7453250292487068925960) (lf 680003) (lf 680003)) (node (lf 7449731119) (lf 134151828045866) (lf 7449731119) (lf 7449731119)) (lf 3457393)) (node (node (lf 1466531) (lf 9298023804341949300790) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222141603906) (lf 11140382732) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130743) (lf 972885278631592004) (lf 16712130743) (lf 16712130743)) (lf 13087506460))) (node (node (node (lf 1122313) (lf 14631329882) (lf 1122313) (lf 1122313)) (node (lf 63225878470707) (lf 1564684) (lf 63225878470707) (lf 63225878470707)) (node (lf 1567320846287716380) (lf 9002893894868871446548) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3178761)) (node (node (lf 12013723795) (lf 327704) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 118754235899992) (lf 35737953542185) (lf 35737953542185)) (node (lf 16040911047) (lf 8117513238520078680100) (lf 16040911047) (lf 16040911047)) (lf 3342661)) (node (node (lf 121506572230805) (lf 927840484519739432) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 111059801817096) (lf 1630279) (lf 1630279)) (node (lf 16175194349) (lf 115461069619256) (lf 16175194349) (lf 16175194349)) (lf 3416479)) (node (node (lf 88858040197222780681601030) (lf 136352327729216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734814781461) (lf 972878680487821324) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554745) (lf 9003002015344788996178) (lf 136905775554745) (lf 136905775554745)) (lf 1335336)))) (node (node (node (node (lf 1335429) (lf 1080959579020197934) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 138552290541646) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804250415303) (lf 111057654333452) (lf 135804250415303) (lf 135804250415303)) (lf 9298289549712696230074)) (node (node (lf 2885804043) (lf 131954482479188) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864341) (lf 945846088077295652) (lf 64325255864341) (lf 64325255864341)) (node (lf 843877) (lf 7748380198661611896868) (lf 843877) (lf 843877)) (lf 3522845)) (node (node (lf 98966046916740) (lf 1671192) (lf 98966046916740) (lf 98966046916740)) (node (lf 11585104751532957843482) (lf 81372987424776) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906726091) (lf 8707691956389057855526) (lf 15906726091) (lf 15906726091)) (lf 3359063)) (node (node (lf 1269911) (lf 16912449576) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 9002983960264349253640) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 13154189380) (lf 68727597867061) (lf 68727597867061)) (lf 1116999919636250640))) (node (node (node (lf 4630585349) (lf 864793393975787578) (lf 4630585349) (lf 4630585349)) (node (lf 7315169293) (lf 981897982155374670) (lf 7315169293) (lf 7315169293)) (node (lf 16711885015) (lf 91269397528596) (lf 16711885015) (lf 16711885015)) (lf 139105000063196)) (node (node (lf 5301723147) (lf 112159850037264) (lf 5301723147) (lf 5301723147)) (node (lf 9002839869819446395028) (lf 14093639762) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1925283) (lf 7231952429390097743908) (lf 1925283) (lf 1925283)) (lf 3457325)) (node (node (lf 18143619751945) (lf 10469310492) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564855) (lf 8707601867903835865096) (lf 1564855) (lf 1564855)) (node (lf 139104396091621) (lf 1062940778773151782) (lf 139104396091621) (lf 139104396091621)) (lf 3514795)) (node (node (lf 1319069) (lf 119858847760436) (lf 1319069) (lf 1319069)) (node (lf 113813011087502) (lf 828752495148040204) (lf 113813011087502) (lf 113813011087502)) (node (lf 1135041812513980596) (lf 16375513192) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 136352529055768))) (node (node (node (lf 4764803079) (lf 1080969474624847936) (lf 4764803079) (lf 4764803079)) (node (lf 12953444497) (lf 666607518017028104) (lf 12953444497) (lf 12953444497)) (node (lf 1126020867820241098) (lf 115458653700116) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 8658067577)) (node (node (lf 10035172900632860393480) (lf 981863889644453904) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 990900776048754758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443613413) (lf 7305793448880598712356) (lf 16443613413) (lf 16443613413)) (lf 3375425)) (node (node (lf 14698111123) (lf 138548935098396) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 7748434226463977652232) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 8707836073776157229098) (lf 16175194319) (lf 16175194319)) (lf 3309941)) (node (node (lf 6778331173) (lf 131953610063926) (lf 6778331173) (lf 6778331173)) (node (lf 1089990970954113218) (lf 945847186716147724) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781943) (lf 1062957271447568452) (lf 16577781943) (lf 16577781943)) (lf 107212853379100))) (node (node (node (lf 9739988966106397196292) (lf 16912769148) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133602945179827) (lf 111057050353676) (lf 133602945179827) (lf 133602945179827)) (node (lf 139103053766861) (lf 9002920916466635718676) (lf 139103053766861) (lf 139103053766861)) (lf 3326217)) (node (node (lf 14161436819) (lf 819754091852234776) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119913) (lf 129749620686943) (lf 66524279119913) (lf 66524279119913)) (node (lf 15503777959) (lf 972867686445547556) (lf 15503777959) (lf 15503777959)) (lf 3260743)) (node (node (lf 120956816408724) (lf 1135006070465789992) (lf 120956816408724) (lf 120956816408724)) (node (lf 127008023109831) (lf 134149546344456) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852679219) (lf 134152767569976) (lf 7852679219) (lf 7852679219)) (lf 3383707)) (node (node (lf 88859811120685952352403462) (lf 963882483328925760) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51133264076821) (lf 13153894412) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905708437688) (lf 1098997064119681112) (lf 136905708437688) (lf 136905708437688)) (lf 13086916648)))) (node (node (node (node (lf 1335431) (lf 837768497676632116) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 16643981396) (lf 1400875) (lf 1400875)) (node (lf 1108004270019068102) (lf 1062964968028782604) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 68727329366109)) (node (node (lf 11476885643) (lf 1135026965952036954) (lf 11476885643) (lf 11476885643)) (node (lf 101716973740181) (lf 1062939679261450276) (lf 101716973740181) (lf 101716973740181)) (node (lf 106994141370981130044981282) (lf 9002758795676143108132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 1677910035) (lf 14630469656) (lf 1677910035) (lf 1677910035)) (node (lf 138001260044443) (lf 9002677715489687502856) (lf 138001260044443) (lf 138001260044443)) (node (lf 16846250187) (lf 11140923430) (lf 16846250187) (lf 16846250187)) (lf 3539287)) (node (node (lf 1564823) (lf 100067235512366) (lf 1564823) (lf 1564823)) (node (lf 130306960629957) (lf 1062924286098735112) (lf 130306960629957) (lf 130306960629957)) (node (lf 112434528969722038816768052) (lf 13288407110) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 95668450738200))) (node (node (node (lf 2483200005) (lf 927843788759089210) (lf 2483200005) (lf 2483200005)) (node (lf 61026049777679) (lf 119860458373204) (lf 61026049777679) (lf 61026049777679)) (node (lf 50033349713947) (lf 8707610881700160389140) (lf 50033349713947) (lf 50033349713947)) (lf 1056863)) (node (node (lf 9731956875) (lf 810727103401459728) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 852063) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929278100447367282850) (lf 8117396144929766834212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440943)) (node (node (lf 84628054252200188107210772) (lf 98966515908636) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1441222253865320504) (lf 91268592222216) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1135039063399416036) (lf 7231952432688632627242) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178857)) (node (node (lf 1335331) (lf 112162266316852) (lf 1335331) (lf 1335331)) (node (lf 7583948817) (lf 909817289648668684) (lf 7583948817) (lf 7583948817)) (node (lf 8121147495) (lf 9002902928456405270596) (lf 8121147495) (lf 8121147495)) (lf 783715955829489692))) (node (node (node (lf 10134560903) (lf 1671363) (lf 10134560903) (lf 10134560903)) (node (lf 12886327440) (lf 909801897895477256) (lf 12886327440) (lf 12886327440)) (node (lf 1126020317460381850) (lf 129752305074196) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 8658034753)) (node (node (lf 1204243) (lf 864776894657298456) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 990902975072010314) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443547813) (lf 8117450188125295378468) (lf 16443547813) (lf 16443547813)) (lf 3506497)) (node (node (lf 1286173) (lf 8043708243428550230044) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 7305739390291907379208) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911055) (lf 118759201898546) (lf 16040911055) (lf 16040911055)) (lf 3424633)) (node (node (lf 125355399856260) (lf 119859250413626) (lf 125355399856260) (lf 125355399856260)) (node (lf 8929206034056095482002) (lf 882798990016725004) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077785) (lf 1062958370959196230) (lf 66528306077785) (lf 66528306077785)) (lf 1080953531236483100))) (node (node (node (lf 9740061028098951421956) (lf 117661435977814) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8929061901273753084066) (lf 6980100108) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16980353181) (lf 8707809040083765051412) (lf 16980353181) (lf 16980353181)) (lf 3408145)) (node (node (lf 29139004497941) (lf 98961684070424) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023577) (lf 765686706262343688) (lf 66524816023577) (lf 66524816023577)) (node (lf 13282196226605860044900) (lf 1062939679261524004) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244363)) (node (node (lf 270351) (lf 1135007169977434152) (lf 270351) (lf 270351)) (node (lf 1035945575395639430) (lf 882780300735184904) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443662547) (lf 9002893914660080746552) (lf 16443662547) (lf 16443662547)) (lf 95668450910254)) (node (node (lf 1035923583015338118) (lf 13826097230) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327672045637) (lf 14496235532) (lf 64327672045637) (lf 64327672045637)) (lf 8389615707) (lf 138549404860456))))) (node (node (node (node (node (lf 90119) (lf 864786796906020910) (lf 90119) (lf 90119)) (node (lf 57727112241189) (lf 16644669560) (lf 57727112241189) (lf 57727112241189)) (node (lf 48934106587207) (lf 945863679390810124) (lf 48934106587207) (lf 48934106587207)) (lf 16980599003)) (node (node (lf 9664798854) (lf 113262784577614) (lf 9664798854) (lf 9664798854)) (node (lf 31339638579237) (lf 990873288258060308) (lf 31339638579237) (lf 31339638579237)) (node (lf 778319) (lf 1098959680724336660) (lf 778319) (lf 778319)) (lf 3326229)) (node (node (lf 83418980840614172431630340) (lf 1135007169977434136) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136902151184565) (lf 909801896485683208) (lf 136902151184565) (lf 136902151184565)) (node (lf 1925227) (lf 7231889380094826070054) (lf 1925227) (lf 1925227)) (lf 3260753)) (node (node (lf 778263) (lf 1671208) (lf 778263) (lf 778263)) (node (lf 12175328513094792527882) (lf 7969939270536971042824) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315699) (lf 9002956965054864048184) (lf 16846315699) (lf 16846315699)) (lf 837759150552727568))) (node (node (node (lf 1335443) (lf 927848737836482614) (lf 1335443) (lf 1335443)) (node (lf 1053944579064422562) (lf 131956025983066) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1777753) (lf 129749620686860) (lf 1777753) (lf 1777753)) (lf 14020088513050675347548)) (node (node (lf 1946296333) (lf 79170474541072) (lf 1946296333) (lf 1946296333)) (node (lf 101716973625493) (lf 882798991828877354) (lf 101716973625493) (lf 101716973625493)) (node (lf 1876131) (lf 7969759141945038684196) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 12282159251) (lf 13690896408) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 90169080578056) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389501035) (lf 8707745999584586399782) (lf 8389501035) (lf 8389501035)) (lf 3359067)) (node (node (lf 2214830097) (lf 105565196386356) (lf 2214830097) (lf 2214830097)) (node (lf 129757137707204) (lf 882786895388639244) (lf 129757137707204) (lf 129757137707204)) (node (lf 139104933028069) (lf 134154512400466) (lf 139104933028069) (lf 139104933028069)) (lf 13691543576))) (node (node (node (lf 13221568645) (lf 1135014320964337722) (lf 13221568645) (lf 13221568645)) (node (lf 16040452267) (lf 9298140911126400680014) (lf 16040452267) (lf 16040452267)) (node (lf 121510733439131) (lf 7231952420594004721684) (lf 121510733439131) (lf 121510733439131)) (lf 115457138689183988937637950)) (node (node (lf 13892706439) (lf 113259361976336) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 909834883244310596) (lf 135802102669491) (lf 135802102669491)) (node (lf 7047258149) (lf 111061680865316) (lf 7047258149) (lf 7047258149)) (lf 3506487)) (node (node (lf 6107144219) (lf 8043645193033766928412) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 6789167505832317108232) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 118758665027626) (lf 1957999) (lf 1957999)) (lf 3211631)) (node (node (lf 1351843) (lf 9298239976024551850036) (lf 1351843) (lf 1351843)) (node (lf 22549495824) (lf 1098968476816801804) (lf 22549495824) (lf 22549495824)) (node (lf 16712130803) (lf 8117513256112264724548) (lf 16712130803) (lf 16712130803)) (lf 864780749122306076))) (node (node (node (lf 11208417415) (lf 1597524) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 81370235961356) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 7969876226739257507860) (lf 68725718556701) (lf 68725718556701)) (lf 3227907)) (node (node (lf 10403094675) (lf 98959536488472) (lf 10403094675) (lf 10403094675)) (node (lf 31339772715033) (lf 1062964968028889170) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047274567) (lf 8707755005684329529380) (lf 7047274567) (lf 7047274567)) (lf 3227973)) (node (node (lf 10478164982626875817996) (lf 864790088797028392) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 112163408068740) (lf 8707691939896383438856) (lf 112163408068740) (lf 112163408068740)) (node (lf 62129856946281) (lf 107764488110136) (lf 62129856946281) (lf 62129856946281)) (lf 3219847)) (node (node (lf 30239321546759) (lf 12885590080) (lf 30239321546759) (lf 30239321546759)) (node (lf 64327672045651) (lf 11945787404) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445145505848) (lf 9002984000946279481426) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 107214597963816)))) (node (node (node (node (lf 1106053) (lf 95668451049518) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 119860592590926) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311441748167) (lf 1098986069003108364) (lf 119311441748167) (lf 119311441748167)) (lf 16846250203)) (node (node (lf 1812045835) (lf 117660831105108) (lf 1812045835) (lf 1812045835)) (node (lf 64324987412501) (lf 882795693293994020) (lf 64324987412501) (lf 64324987412501)) (node (lf 14765719712) (lf 7231871364596804927524) (lf 14765719712) (lf 14765719712)) (lf 3522841)) (node (node (lf 810733704834072708) (lf 105558753935384) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136352328261814) (lf 1062924286097981448) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181262891) (lf 101166210285606) (lf 7181262891) (lf 7181262891)) (lf 3195219)) (node (node (lf 1319063) (lf 14630469672) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 9002956938666584981512) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867123) (lf 1098979471933636664) (lf 68727597867123) (lf 68727597867123)) (lf 112161125957648))) (node (node (node (lf 872488965) (lf 1080971125167358006) (lf 872488965) (lf 872488965)) (node (lf 2885984269) (lf 138554572243056) (lf 2885984269) (lf 2885984269)) (node (lf 66526426865689) (lf 8117306064141126238228) (lf 66526426865689) (lf 66526426865689)) (lf 139104664527069)) (node (node (lf 1140973575) (lf 8043483056850111528976) (lf 1140973575) (lf 1140973575)) (node (lf 828761849185206420) (lf 13154115652) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1892515) (lf 97867541135396) (lf 1892515) (lf 1892515)) (lf 3424553)) (node (node (lf 14429905047) (lf 136347495596056) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 7969732104954111623176) (lf 516143) (lf 516143)) (node (lf 139104396091627) (lf 909818391173873702) (lf 139104396091627) (lf 139104396091627)) (lf 3277149)) (node (node (lf 4362346513) (lf 113261777895476) (lf 4362346513) (lf 4362346513)) (node (lf 131405532717255) (lf 747687700647411724) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982863588) (lf 14764802140) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 117658683621400))) (node (node (node (lf 882795696851320965) (lf 927847087293972544) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 131403384971431) (lf 1135039055815114836) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407855819) (lf 107762072190996) (lf 138003407855819) (lf 138003407855819)) (lf 2023615)) (node (node (lf 1140973577) (lf 136349106503696) (lf 1140973577) (lf 1140973577)) (node (lf 7010591510958326464662) (lf 107759119622212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852564549) (lf 11006705700) (lf 7852564549) (lf 7852564549)) (lf 3473723)) (node (node (lf 12550643867) (lf 119857237147676) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 8117333079141820743688) (lf 1614019) (lf 1614019)) (node (lf 110620845065368920025317422) (lf 8707746001783609655338) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3482023)) (node (node (lf 1351717) (lf 13691699254) (lf 1351717) (lf 1351717)) (node (lf 102158438002440724053245970) (lf 882796790993436684) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 9002983993249698086980) (lf 16577880279) (lf 16577880279)) (lf 112163273539612))) (node (node (node (lf 13745036271623) (lf 16107462768) (lf 13745036271623) (lf 13745036271623)) (node (lf 92487031301390908245950482) (lf 778252) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832853197) (lf 7748524305053594992660) (lf 14832853197) (lf 14832853197)) (lf 3211529)) (node (node (lf 14161207443) (lf 136347495235608) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542169) (lf 1062968266563772504) (lf 35737953542169) (lf 35737953542169)) (node (lf 16040911015) (lf 945846088681275428) (lf 16040911015) (lf 16040911015)) (lf 3162439)) (node (node (lf 121506840682645) (lf 98961684070440) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736550504854511682) (lf 120955406614536) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175186156) (lf 118759604551736) (lf 16175186156) (lf 16175186156)) (lf 3506557)) (node (node (lf 88859811120685952419553314) (lf 138551351017536) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 64327135158293) (lf 101162049536012) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775325369) (lf 1062964968028962898) (lf 136905775325369) (lf 136905775325369)) (lf 1597480)))) (node (node (node (node (lf 1597573) (lf 1116988376039227438) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378440740) (lf 14362001492) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 119311441649815) (lf 972892974139195404) (lf 119311441649815) (lf 119311441649815)) (lf 2072701)) (node (node (lf 5033287691) (lf 138551552344148) (lf 5033287691) (lf 5033287691)) (node (lf 64324987297813) (lf 972867685841567780) (lf 64324987297813) (lf 64324987297813)) (node (lf 876647) (lf 7969741127546529169444) (lf 876647) (lf 876647)) (lf 3359007)) (node (node (lf 810733704834072708) (lf 13825064984) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102816351084699) (lf 7231790284410349322248) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906726059) (lf 107763280150566) (lf 15906726059) (lf 15906726059)) (lf 3408215)) (node (node (lf 1269903) (lf 119852807913512) (lf 1269903) (lf 1269903)) (node (lf 121509793849541) (lf 990866691792273416) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528305913909) (lf 129755526299716) (lf 66528305913909) (lf 66528305913909)) (lf 1135014318145765392))) (node (node (node (lf 1409392645) (lf 13087752250) (lf 1409392645) (lf 1409392645)) (node (lf 164933992267788) (lf 1117005970976735310) (lf 164933992267788) (lf 164933992267788)) (node (lf 16644776150) (lf 7231871355800711905300) (lf 16644776150) (lf 16644776150)) (lf 139104597410012)) (node (node (lf 3154239495) (lf 79170474672144) (lf 3154239495) (lf 3154239495)) (node (lf 1098977826827436180) (lf 14496235583) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990851) (lf 7305739405685070168100) (lf 1990851) (lf 1990851)) (lf 3506477)) (node (node (lf 31337759285257) (lf 112160655343644) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 9002749773083725561864) (lf 1564847) (lf 1564847)) (node (lf 132507057823949) (lf 1098969576328986662) (lf 132507057823949) (lf 132507057823949)) (lf 3162467)) (node (node (lf 12953329809) (lf 131953475846196) (lf 12953329809) (lf 12953329809)) (node (lf 130855776895118) (lf 11006148620) (lf 130855776895118) (lf 130855776895118)) (node (lf 1135043461982748852) (lf 134156257230956) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 138551552344088))) (node (node (node (lf 4764852231) (lf 1080971125838446656) (lf 4764852231) (lf 4764852231)) (node (lf 16174817455) (lf 738665112055087112) (lf 16174817455) (lf 16174817455)) (node (lf 990912328639266970) (lf 118757188632596) (lf 990912328639266970) (lf 990912328639266970)) (lf 8658067569)) (node (node (lf 9731956873) (lf 1080943082922999824) (lf 9731956873) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 1062958370959122502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906676933) (lf 7453367401470543560740) (lf 15906676933) (lf 15906676933)) (lf 3408193)) (node (node (lf 12550627467) (lf 927853683893977116) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 9002812823478508863496) (lf 1613893) (lf 1613893)) (node (lf 16175194287) (lf 990885383489945642) (lf 16175194287) (lf 16175194287)) (lf 3252619)) (node (node (lf 88255274414891845003001860) (lf 136351656640566) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 981902380672499858) (lf 91266444738572) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 1098986069003403332) (lf 16577650871) (lf 16577650871)) (lf 963877533110681628))) (node (node (node (lf 9740061023700435124228) (lf 113263389466702) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816485367955) (lf 115455096930316) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510733389981) (lf 7969939277134040809492) (lf 121510733389981) (lf 121510733389981)) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 864790088797028376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 666607512983797768) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108016365720617126) (lf 8707836070477622345764) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342663)) (node (node (lf 120957017759892) (lf 864791188308672552) (lf 120957017759892) (lf 120957017759892)) (node (lf 1035945575865442498) (lf 7748515291257270468616) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7718199347) (lf 7748515317645549535288) (lf 7718199347) (lf 7718199347)) (lf 3408255)) (node (node (lf 127005875364007) (lf 981890277923520576) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327403610181) (lf 13288128524) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905708208312) (lf 1098999263142936668) (lf 136905708208312) (lf 136905708208312)) (lf 117660831105064)))) (node (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (node (lf 3959808043) (lf 16912449620) (lf 3959808043) (lf 3959808043)) (node (lf 972895731106496662) (lf 1098993765584617484) (lf 972895731106496662) (lf 972895731106496662)) (lf 114852675792889672658419804)) (node (node (lf 13624369291) (lf 1135039060579942512) (lf 13624369291) (lf 13624369291)) (node (lf 134702591025331) (lf 12819152934) (lf 134702591025331) (lf 134702591025331)) (node (lf 1892581) (lf 93469494558756) (lf 1892581) (lf 1892581)) (lf 3522847)) (node (node (lf 1677910023) (lf 16107044888) (lf 1677910023) (lf 1677910023)) (node (lf 855786745484361882) (lf 6125057697579801018376) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16846250155) (lf 129753513033766) (lf 16846250155) (lf 16846250155)) (lf 3178841)) (node (node (lf 1564815) (lf 13691633710) (lf 1564815) (lf 1564815)) (node (lf 1062970472097464516) (lf 1098953083654569992) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 112434676543674628493180980) (lf 129755660517446) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 107214463729688))) (node (node (node (lf 4630683653) (lf 927848738104918074) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 981902380201885782) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961242) (lf 9002758786880050085908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1007735)) (node (node (lf 9731956871) (lf 100065222246416) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 15838576703) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876069) (lf 828752498369429540) (lf 1876069) (lf 1876069)) (lf 3457327)) (node (node (lf 84628054252196339615170568) (lf 810733700471226396) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11806492703664705568800) (lf 7969741112153366380552) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1080994218402152652) (lf 828755796904312874) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3211625)) (node (node (lf 303139) (lf 1080976072835465268) (lf 303139) (lf 303139)) (node (lf 22549495886) (lf 945846087204503564) (lf 22549495886) (lf 22549495886)) (node (lf 8121147479) (lf 7748542345840383574084) (lf 8121147479) (lf 8121147479)) (lf 878300893853155356))) (node (node (node (lf 11208302727) (lf 13825761358) (lf 11208302727) (lf 11208302727)) (node (lf 16107700398) (lf 945830694914506760) (lf 16107700398) (lf 16107700398)) (node (lf 1810525) (lf 134150351650836) (lf 1810525) (lf 1810525)) (lf 8657969217)) (node (node (lf 3422724115) (lf 10469212184) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 111057654505546) (lf 31339772813337) (lf 31339772813337)) (node (lf 15369543845) (lf 882795693897973796) (lf 15369543845) (lf 15369543845)) (lf 3522881)) (node (node (lf 15944730714125) (lf 1080949679992766492) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940565910645915652) (lf 7453313342881852227592) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911023) (lf 120958225186866) (lf 16040911023) (lf 16040911023)) (lf 3449251)) (node (node (lf 1026919682161262724) (lf 131953878499386) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933972369477) (lf 891806189405683724) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306077753) (lf 8117513259410799607882) (lf 66528306077753) (lf 66528306077753)) (lf 1080971123422527516))) (node (node (node (lf 79174032212100) (lf 119860459233370) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929043885775664726162) (lf 129749620613132) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 139103053652125) (lf 9002956945263654748180) (lf 139103053652125) (lf 139103053652125)) (lf 3490065)) (node (node (lf 46731190542357) (lf 1080962874132037656) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279021593) (lf 828737101985054728) (lf 66524279021593) (lf 66524279021593)) (node (lf 13282160193960349040680) (lf 1098968476817358884) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260747)) (node (node (lf 778273) (lf 12482723880) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 9002893888271801679880) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662515) (lf 7969885253729721565240) (lf 16443662515) (lf 16443662515)) (lf 734172510832263184)) (node (node (lf 1035927981061849222) (lf 1671252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132995510293) (lf 14764703756) (lf 51132995510293) (lf 51132995510293)) (lf 8389615675) (lf 138551552344104))))))
set_option maxRecDepth 524288 in
private def p24176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c37e46778eae19da2a7c7670a9d1c863b387208e071d9c381469f8eca1a7a330c7650cc11c363b2870c8c8f1dec323473b8eee191a39cc7790c8d1cde3b986468a9f1d1c2a7449d8e72127234fc73709391a7639d849c83171a740c5469b8d3e062a34bc69b031519ae34b818a801b19ac00646678cce0032330c66100193af602586ee862b0cac18a443f890610fa205c48508151036242840c870b0d2c1c2438386960e0a1e8c34d07a13ade0e58ebc8e7f0d3c39f4eab86663aaa1b4c34f06d13a460e48e9086d70d3c1b54e9b83963a6a746c3331d193a5e1aa8e969c9713d47254e2f868e38ba722c3491c89388e1998e2283b301240ec4253866e094a0edc1c703b508960e582248453072c11442278396089a1b2c34f06c90e561a9839485a30cd416842d5866a0b5216bc33505ad0f561aa83d4864f0ccc193432186660c8218fc333063d07fe0e481fe83f707240fd420183920802115c1cb045509ee0e6827a84ff073413f43dd86aa0f721ebc35507ad07e60e481f886fb0d441be42cf866a0b3a169c33505a50a0e0e6828284fb073413e4281839a0a02116c1cb04590dfe1a8837e86f70d441bd437786a20dda1bcc35106f10e461a9839087270d4c1c943db86aa0f6a1a2c331068938162aa8e049d330d4475b4e7b839639ea25dc4bb1d31395626e8e5483bf071c0ef4e33866a38ca345c75f0d151a6634c818a9d8b00fc1af4109821239b41af46af8ebe1aba38dc7350e351b163af86c49d87053c0b84ec18b3a0d7c75fc6eb0ea930fe06f89ca987730ec61f4ebd848a026c1144ebb8d0a1d5239fc4d70e7d3ae6297853509793ade03584f506fd3a260e686090c060a0a1afc34706bd371600b84a503b931de256801f03f9319e63383e107f60fdc6324c6798ee0fbc1f58c6698ef31dc2018dc49a4b349474488ed05c625e2744c2f91d11349648589c905ce260261dceb71876100c6924eb787de0fac61b4eb5838e0114748849f03b93ace0d4814502c93ac61f78dc69d5f100c1f78dc88d2b1b8434a4ead829218041e4843e9d5718241904369808e0da2754c5530aa212f23aec75f0eb93a9e7538ea911d60b944744ea985fa0bac4bb4ea785fe0ba417d89009d4b2c54580816316dd3a8e12182269cd7137c7354ea18d821b8a698cc6d1b9e0f8c6e54d29990a374c1f68dec93970d1c01f81071cda0d7a4bdc1c700be272c01581b1017a05340d0490592f6241261fcc3f1a620fb46944da798be369c1f68d988f2b1fec3da80730f293a7e4c9892100e6233a74ecbfb174a0fb45fa4e9b86a6148425e4e99895a007c0ff432386660c8a4e5c04500be01fa4bdc9cb05f20b8c4bd49cb93060b9c4e5436b809a0daa482c90511de0b844884e9781d60f6a74ac017003e01fa749ce8f1d23017c0ff4e8f89e613bc329426f838a09ba1ecc35501d60f62746c60906453a2e1aa83d89d13240c170890a9d0f13640ee4e8580f23a0e3a086738e6619ca740c043010939fe16a812b010936f66de83ab1b850c9619983249cfb053c0b94e7b8a4202841154e79898a140273bc55f0ab612f21adc34706b539d646280a7129139ce01d836189960d82375c7330dd5077e26f804d03bd1a1639986849ce30bfc2ce4e6f868e058c7178e491cdb1bb4343c6d30d0d39ae02681dc973706d423d849096f72e245cd83eb16f539a6734840107d22e3a734cb8907de2e6a733c4a909561852703c4f51c0d399606183b69cc70cc40dd83449cc3196419f4e55838e0ab472a4e5f868e132c1ae4e5d8d821a0272dc6050ca5396609c83fb020d1b063b286c09caf071c1538e558092077a729c1bb0925394606180da857f0cb415f4e4f806a0d7403a866f8cde1b92726c03506b9392e1618e068d731dd435c419f8326067c06d46918eda1a42302c6050c0612f20fec1c903f9381e0e48e069c4303247104611866618442a8865282ef0ccc309865282eb05d40c681769c930a3c20180df0211391e26381d69c8b13ac02c83729c8701dc351866f8ece19ba720c15d0872185c2404e3f8c12194a71ec7150eea1a2271dc6630dc538e625384a1045138de2738e358ad213fa334c6690ea6167a719c5d7025e0b4a37cc6f90eca1b8a718c0190022020a717c4cf007e100c1b04e2d87de03840844e2b8bae04bc2104e2982121a94341c7490d0504660a085e702271a3439a8760811304640098112810f022400780869c4b0d4c7124e279c36043a712c52101420e42711c6110641386e07380e503411aae70d86aa9c4315841db4e138ac20eea1b3c34f06cd38060e682a51c01001600280031c25387e12182609c3b1d9437c46ef869e0daa331c6630ddd386e3b2873c9c33008408b4e178de21bea389c6690e253856002800109ce0dc239fc39d06d51996332873e8de319943784e138a160e1a0ecc1c7054e0762708c34f06d1383e0e381d883bb071c0ee4e0d8eca1aaa0f0c1c703c115162748500825b04a4096802a8a83151425085409c1704ac093802a9c13054422c4e0780d607fa702c389076d06260c481830bfe0c543128e038d921dd43b4434186520d022dbc0a701a916ce2db84a30b653806074857f04fd05be0b6816f034137fe0c8819702e537f60318067034137ee6fd8dfd005e00cc5d14dfd9bf62c4401c8af69bf700c401b803d15f1) (q (ReplayFast.packedGroup 6 0x58c71686810e1a0f4421c843b045e2e145a88ff78a420e4a5d0c047009a2e8411a8b3686c7013402584db09ae0d8c4ff8ff11fee0fbc6024ff79fe20fbc6698ff107de3fd611a8db69fe700441144ff1974a317411a8c289fdf090c1144fed8126142c1c34feb89ce01541b84e1589ce38527f4c6090c613f9e2748f4a9fcb0b0c13f4f658d0e041a0f4c5ad0c61079e2eb8f64801b07040f381e900193c6e0d48f1a83df09b40f74fe39f561ce27f0c62f1fbf13542da4fdd827201e27edc5f10b5d3f662f885b29faf1b7c3b14fd58cba17943b186df067d3f4e07581109fa312c42d74fa7894612c42a14e1580aa385270bc0771d0613fa38ec69b0e3a3db270ac3ab06e100161d580051c2e385254fca9f1f0a067c7d34fcf89ce13fa7e6ce17070d3f2e2be8e8a9f473e8c0eb4fc7842a00d437686e50cea199403c82eb1cf13ede19a83371f6e3f1a7e4c4a90a853f1e19a833703f23f1600781dc9f87127c254853e9ec7048c7b18fc1822604f27dfc4d50c5e16ba7c3c7470b3925967c38964987f100c61f4fbd896216c27ddc00f00360452779cef303ad3ee638d87389f6f127c0fd4fb580660a340df4f0b9e1613fa7d9c50d0d3d3ec628783869d77037c1478fa91d761d7a7d4c4c3051e3ea27d7c37309320f3a7d6c3cf0e261bd2786c4c71e1a06fa7d5c4870176062a7d4c5751f39080627a806b04013e9e19b833104b93e9603080849f471a9c375835c86df139c1b74fa1881e3e7e030837c9f3b17741fd859c9f37011c3774f9989ba07727cbc227044a128400881dc9f2b0ccc19b8f029ce339c40834f9389ae0e741b24f9189ce3e3e02a83729f1b103c1ec4f8b89b60da27c4c5750b393e1e7c382e105ce23da7c3c8e705c6259a7c2c335066e3e0e02f81f89edb10b47b64f81865617fc39b45838b0e160a7bfc5ff0c493df60ca845c9ef719bc1ad445982b2184c22c4ec7817a02fc01545b78b6e3b1c19f4f79837612427bbc5d505ad3dd60da848e9ee706e42494f718b8a04941604f6f843e3c127b6c1230b7e102a7b5c58d056d3da617581210b820b027b3c4fb1b193d9609784249ec716fc2f2414b829605c27b0c0f301de068273ec1731cfa05341154f5f9c363d7602181109eb706b432c82ef067d3d66199814f03413d5e0a783249eab233c51683bd14253ca611485591e513d4e2b080c907713b9610f8ee49ea3012c08a4f4f862a0d0436586d69e9b145c11446c7824a17140c586c7057d3d2e02981f29e9317f43124f4782821a343634f45808602027a1c12f0845062610f81889e830d541a984569e7f1a540b34ee7828a17fc77381669e7b1a2c34b4f3b8d2a188a79cc19708b53cde33d86ec9e6b19943724f339c360452788c3331e213cc60218d3100553cbe6d68c5708063642796c04706cd3cae34586d9067d3ca629083b69e3f14e478f4f2796e6347c1028cd09e4b010c08a4f2389ba076a790ce0f03b6004471c4f1f8c6a192c2b74f1d88f2124278dc34102ce3c6634986dc9de73bcc1af4f178242050278ac15102e53c4e2e786529e23183419185838b06194a787c54d047d3c362808f0b8cca1a8a784c60708e218d2783c64d04a53c160a285ff06293c0e28b82269e03136c7084eff8cb23bf61a08efb8c4a3be63a486d69def087c18a4ef588f23a4a779c6a90dd93bc619f8e6102813bbe70582d49ddb184c22e4eeb81fe04f2774c5c5024a1032773c6250d2b1a543b84ee58292180418a4be397c608d46aa4ee380be07f2770c4d706c93b7e76383409dbb048c0a04edb8cb20d0276cc4d903b53b5e27a837c9dab065c06d4ed3828e11942fe8440831317fc31281890ed21ae411f4ed182b2184c22d4ecf81fe0592766c1a91d97197c1a04ec98aae15ba763c67f0db93b0623e8e7e8d6b0d0411c86b50db53ab602281e09d4f030c70247518dbe1d42751c6610dc53a4e0dc84909cff06d4248467d84721acc33e4e6f9a620212730c68d0db9396623783d49c9f15341204e4d8e261ba2724c5fd087d391e0da84928d3b1bac34e4d3180b601740d0490588be1242006c00d0d391dee0c587388ef315541dc4777899e3b023bac5550add1dce0228e0e8edb0cd473f476b83923a4a3b3c3471c9d1d966338d308ebf00c472c45b7834e16da3abc4831d591d4e0e48ea28e9f3a9c4824735865239821b0c34706c11cce1a38e4c8e5700fc73741bf837e391a370c03f1c9108fe197823e86df0d241b7437386920dca160c32d058107ce0e081f283df07040f741f1838207c20f6c1c103d907d60e081f484830cbc120438786960e1a0ebc1bf03ad09c60e28270867f0ca419f433d86520cf219dc32906750d761a3835c86b30d1c1ac43cf869a0f3a1b8c34906e10f361a683cc8883120c220469b8dc21a6a36fc6e10dbd1ac637086b08d1f1b84347418b8e6a062a349c7350d251b4e39a872a8cff1cd433f468d8e6a1a32354c6d30d5119ee369867a8ceb1b4c33a400d8e660032398c7330e611c2639987088cf31ccc33c474d8e9e1d3235fc74f0d7d1ad63a786b48d871d7c36147198ebe1c623a4c76d0ed51ca63b687288d971db436546b38eda1aca39bc7750e6d19ae3ba866a8e4f1dd439347158eea1c52364c7750d911d1e3a487528e5f1d2439747258e921c92396c7570e591c163ab87048dfb) (ReplayFast.packedGroup 6 0x12ac2588562a1d703f40c0c1a503020cfa874c18f0921439e871858d0c61439607f81ad08ce1cd40c0c6d90dba1a2c3498180a127048484950e3824217047e050e185de26e286fc18f084104ae16982d1025607f286ec3211f0b3e14191415782ae08a27f1c1210b823f8a86dc4b30ac5436607f8fc0a1af144429e50d5829e09cc19150d3839207341684181830204f2868c64b0c61433e394873aa19b19440b6810d1d8e0682865c5110a7d40b62ae902ca19319542c985e4a18f11ec74950c58ca2430e70d81108b2f04042cb8fc0a1830aa431850bf86aa0d4420e50bd839a0d542c484bc827f040427d865b085e165c09f50bb82a20f6a85cc5ff216f164c31140cb8196068285ac1e5187504a62118129083942ce04d8228a16328c450f8597137542be0ca84248d2b17f40a386230d2a0592856c6592157048c77850a98b3226e2853c6cb0d313d263a48f48a14b03fc0b44fc19f821792851c2731c65428609782d6a13f06ec78e49c3824a102a4a0c9c3213e25024e1c0fd01fe270a84fc10112bd41f632683070be91bde02a8f910dee01da0b5c16b20f94276516842f143538f671e8140825304a41ed509b832a0b5a15fc121057d42662df840ca0d301548348fcea12f0c5c0d050958b820bac2f35093828a3cf679e813ca12303c40d041198b82048408c508f82b2054c1ed41138282044c2f2508d825e0b52845c4350bed3cfe00d80808ec300cc01c8b0e8d1b063c249468183521cd22f4c7290dad07a67b083da82f7051c79f8f4882d7073c3408b1d05162d5a0b4c16902f205aa0a1c64b03d104fe2f487610d1a050c0bd813e830306040b25089922a278c17e8a06a10f1974778406780ce07fa778c1ad1de1421647680fd1269420e2958a08a10301ac0fe507f80a64182355c4e920221aac27f507d8d022cda83dc33f1fae179a83cc069082e0df283bc66d00ed41d611490738022006404250718b8204843bd506f8be21382836c05f00ba0b5a835c6c51ee141a6741807687bb3d841ee50678b82179a832c29d02e1418601a9060a0c71a74717506180ee19be33787328e971d743a5505f8dd6411a127c24f0ac541760d88170a0b700fc20185750eed4166030837aa0af15d406f8270a0ab2c4c1ae505385360c8a828c0df20491d6639b87590bc9413e00c82289f0b027411445b7835e16da7b1c42d1ec51b1e24286c69c6b130471a476b9f0a1daa819c0f120653da62638f689d8b13147624e3f866638fa71bc4c11c6d3eae1978faaa093134c8244fe7841a3f9a826c1a91db539ce1a38e72a09706dc248477981861de2824c04106b9411e2628732a08b133c1af504388860e4a820c0611d013d0e2eb8f42857f170415f503f88e639fa81ec06906f140ee28c8394a07311dc1ed503789da0dea81ac065034140ce0cc90318b060a02817c0c3034124ee0d6813c8f6307241a884f50c091ebe3d787b10979243e396871091bb237449d89ab01fa243a49dc10301fe23da46ec8dd127604044a2502d8ab212f222dc46f071212440c6819108b6192c1db448f8376123a815c57f0b5d40a60d88e50a04f06cc1a2436b89be0daa812c57504dd38a601e8e2903ad3ffe26e8ffea047137480f502180420e5280fc04503b916761f7859c9ed3084c0eb49cb807e0d7c37186c101be09bc7b489ca9f6b084c7da501d853a3bf2779c0411de51bde33a86f69f67070c2608fb2a03701240ee50198042004408850179e6a0d7280ac0491c1d404e1d58ffca007400c372501189d2014c10681f0a01f145c1154fe180923a1a152c57f054a3f82806c4d91cad402e021900980be0212803c5170a79401633d80aaa007199427e50018afe03a415282809fff0aa40ed4ffd80b213ac1b84ff98cce1bf47f64fc98cd21ba27cec49f1f913d96255827e9e1f3d9437640b9814214841ca40b5816a02e43304efd81d2045276bc57f0b693b5605d8f0e8e4339b408246778e421b92338c6770ce1397632f833c9c5b01147434ba1852e075a5cec06106f12e4e309815906492d4632c85fd1df92c8e0358ed6820f037c2ba828f020e39741384b139e6a13fa588cf611d151a960c68ed48d0b08bc5a846818d020a341478b108d032c4c14b8b2287a3011c1e88b74887312c411543d18d0a10e4023804d005a15cc1f786a507320e745c9829716de2db41f7857301c2058c21d8e2d07a21c343404b9381c22cac598816308760f44388872d08d51a963428047009a00b4008800f17422cd45ce84d1052e0fbc2b980e11ff21a84352870d0e8e0f3c2ce8f9d080a176c21b8b92974308d4023804d164d10e621c8684973319342b74685808e012c58a4439808e013421c8b990d0a2c9a5a7c5dd08612d3630384548d0b0fbc2b980e106c6011c016829709a22e847fe8e2d0d021a14386875507a2167c11786170a86145c28a8b4f08762d327fecba1008e012c7524ba1808e00b40088ba116e13fee28b853e97432e84117829709a2075c1038b3d169239061218f4c9743134414b83ef0ae603847204b99808e2dd21c8c515072110e6023804d005a00440078ba1164e10e411a8b9c8873134414b83ef0ae6038411a843917323fe4720c6a10d4e1a9438686850e8e0f447168e410b3d3fe614b81bf045e081c5a88b43048608a425481fc88730a5c1f7857301c2))) (q (ReplayFast.packedGroup 6 0x1abc36c4d5997c645dc8b94cfd8ad233f41198235195133f66ac823117c9220644188811ced2cd667e8b35184d45de8ba8bb704622f6a8bac23519ed45ce6688d9722de3e8a8b8c569224d45be68f8cd1040e36ca8b6c015003a02128b5c207226d45a60309036a2cf1d9463383f907be31fa8b2cccf22c730048a0c22f1a914316862862f1d2543160a18e2d0a22050c77a864b0c6611c423e81b90e7e45048a68617050a14fc06b84a3217a07a4862515fa222398409d473f808e1cfa8a0c1430182192c319851103723bd423e8471049614fc25181e9217a185c14290c5930e30dc8a050bd80864312857c64b0c9a3aac19290bd215d456e26b8368a2b30504730833aa29f13b41d79058a29b017c8a95141a1f2439c267835922821ba48a68cc89f47134c0208fa2a2970fbc603514180820d7c3748747229636941038d18a26f37c41f68c86a20708bc6a14c7b87d6100c881820718f530ae6158207223b3abc6eb510fa206453c619510387d6100c6164c37a1f230ec61b83eb0806315261bcc37228943e66da8d21040e334a873cd17198630de1038d94985730ac61b820718d5308602c81f4978315d48ac414382863dca0b9cbc11841050e0b985570c9a050c85a9123037243e477a8e9308e2036c88f80bf22a60b5421390cd8e9e43ba0a1c17304b615b43258143219a0c3a0a1c1730aae15b412d911f1b0e072463b81429b0f0c0c8874ca783723942626c98113260bf447644ef83d21092127c4ef049d05ce6c381731aaa440a0b9d15b02e616a43258d870c6105ce0b98d87223a09545f18c4d16422f2677a898696432bf45e48ca7191105ce89b830706022c846c3817321cd44de6c39141223b313488f8d87221f192c326830f0c620a7c16b5103a16a440a0c0c0ff0301440e6e281c7223943c610a82091a69436e123825e9a8333045f8822f1a812f2611a8bc8a1832e4459f8207165d355632590c097c7192c5f14cf78466327a653c23319312f8e28d90f1226e055a590cd87189a3c9a57ecb2115f92f261028bc897832f8c653823317812c861198235164130866aa8c21045e33da866c5a90c613ec65ac8d0f041a35c20b9c1b1223e1a9406d8e5120ba05cc06090db221e43326c3cd87036e09542888e512206457a6a3c0991f6132b65fe8ccb045e351a652ccad19420fac652516187fa0f945c7515f9dea14fa8aecbc3040a2f5a8add0b51b0d45661fe8776a16b06dc1a24d879926097a689cafb040e2c3264ccbc3041a2eba617cced185e0fbc67d4c938182322e0dc80da989b13bc85a824b036e097a624cce9041a324a623cc47189a0fac6244b4185720b0c15b4b3399162d045998b1f04162c925a0cc990422080c5a04c999b0e2d92645cc8b042a08241078c989917344c645820d197d344e10982051a25455e26584c519f9455626384cd09a637528a9c4ef03f94546277824b03f9361e1038b3a9afb13a41038f0c9aef00d43bb4b5596aa100c1f68d8696ab35f41f78d76963b15cc2ba8b54962f454458b8b1907d62c728a8d15108060fb45c7515196fe0fbc5bb514f87da33ca721c2051c8545363a3914b8ae6167a8a4d14916e22c9c1038b3ca2934524667820d1919452610282131a39451e37c8386a28b336461583ef19c532ee5b08cbb040a34428a1c55506a240dc00e8142a23b447412f41438c9618c40a185a51d5145062d490d0a27f278c17c8914a1df27fc5018a071292278c48a865d21dd439e4c98991131624d447690e712f142d6125825f03f60c041a24d09930e273c4ff90b5133d3226684820d04263222684cca9040a342257ecafd04622be26acc56917852f261188bc8966b08bc6ac4685961e1a1459a4e4380a6390a5f1c23117c5390e0198e4303ad44f61ef83f7171d44ee2b99139807e100c3bb5137853e18c288bc589222d34be1d58d2ea26b2d1c1188b24a26727fc48a842f140d4476325863102864472898c5ad09c1439e32d90e6a25f051478d50cd821643326d5cdab17fa08d4665512d9b1a08d465f49dd828e05144ee512b85d6438a894c6cf0d7e3b52893cc01046a333a884cc031a9608bc66851079ec20f5a512d107221228742158a248c6b192c31a41e98ca207a2634cc7907d631a209dc1ad02751d2e07481108ad71d2c2b551258cbe15aa891c64d224316a42fa41579d56055c746511f831e066c06d511d8b4a39da88dc479074d446602c81f29d9f119c76750f5a1ea3c127a3c0e702210afe7a382bea22f03d41ed5115831a1242889c4371ee541960a79065064542460769090a223197c19f510f895e12d42b1510d89da0dfa885c0c307694426217842d142d441e48c891b08522482882c4ed06ed440e24f910293a7048c09089d2a20712842b151018996418286dc4ad21b543fe28d8228a1fb02740d050fb84e63a340ca82d29faf0bac7eb50f988fa3a4a87bc2fd21dd43ce17e90f28cd719ac34450f59c063dfa879c42f21c911661aa84591139439e21790e6a1e3146c11350ef81fe118c0c050e781fe439a2cbc1230b7e10bc17b8596a1cf069432582eb21cd3f5e32a81a5085e03fc2c990e29dd70694775455b8c9a04bc2ad81e706a239dc0e481cd05ad156e2ad855f0c9a0d5485e8e7703920b5a2c5c3d30b151cd60d487351fae4322335c1470cd518d623e8634a1db) (q (ReplayFast.packedGroup 6 0xec1f58a9594ee46b45398a5309563e8453c4a7d8962145456c8ad315b63e345424a519586130c33b80e9090e120c2a185410a0e12c428a8565077e1c0438186631c3a1b941b783831c5e0d645698adb150a0fac7c68ad888630a8477e41558aaa3992077c06114a23e8420784ab173a0f547458155002603bc04081b9205d03a62188ac301d229f23a1c2130ad2121c1df870b0e061c2435487430e8225ec28284ff0b2a125c2964a91890e467c1df8a6b8e061bea351c5cb0be5137e00d811088db12145a740e981d215a426b8ac081d303a426b811681d303a40ae84d709be12842438483077e11ec3858707074a1aa43978a6b0d4629fc579846d08d6166455146a3890608d43518a7a94d7120c54e8a990d47187423640e989ae137c2518487090603a454e8a690ad20efc38087070cc63874397836f23362a445498117072e2a64487861d08da468454a816307e646a45404117890e4652074c4d7094612fc24f8af514fe15a407480130096011c1b18a6714a629dc14b82131d1625ec35086a30cc619941b7850514e617742078a7881d329fc2b48487090603a41b383bf0e021c2c3318e1d0d520dbc8cf897b14e629d45299059229e0e242b78a2681d30a5c5338285051a045c0748a6a95eb135c11a8ac0955315941324aa3807206fc117820715522a8c0508fee94fb10c426f8a9b14fa135c11a8af4a35f15a45675197808a3e9255ec0cd01a2296c0228d86886310c45574ab586de2b12537c4870ad2243c1df8ac90e021c1c331872f06de4684562840107e62a0c7c68aca88632b0c25184bf157a29bc55a8431007e465c1fe867706b21b8c8bf870d0799465e25184bf15e62a1c72686770e021c0c57586630dca0dbc1ac8ad507d63e345714431956a128c25f91a508620d748bfc6e30dca198c381836f1c9a2bcc5738ad707fa2bbc20783d5073f121c24291b1073e290e1c48a429c9b121c8cb4431890a0fdc2ee843106bd2ad626c84bf1c9a1b8c331836f15693936824835907fa2a6255acab1097e19dc26c8ab514f246bc7268041234a29da726d17f152a0f347268358a363121451d4ab5897e19dc01d91a515722ad48d7c40f0946127c745801b06f929be55e8ac3094612fc2438a6f235e00ec33b91a506ba1b8c37286631c3a1c0c1b7919b077e15a48d984d9152a2a4454991b1152d46ce5738ad715c22bbc8d8c443081e0f528d7ca6f157a46bc5614677890a0fdc2ee8359086319dc21851af894612fc2438a6909b229fc2b483bf0e021c0c33186e506de38bc1ac83f715670fac8d64a6f9586073c2708a6f097e01048d2835d0dc638748cd8ab30736120c55a84431405466e2438483233546b653b8a6714e63e3453c51ab890628628d0c483234146961f591a4a3533e3454b5193a3260d728d2c35f1c9a0f3624184850ae60f32820d0411505243e24184850ae60f9c8d2890f0799469e2d28110a34b120c30e83e708d1468e7408a82a3431874234519f890e120c285838286df121c242836ea33b103c50b519b81260e128ccc0450109465e2b483bea32b28143ba89fca3271b9c1e0517d890e45f2833c02f00ed3f1e27480530dc63f1c7068f4a9d5b3ab424f8ee28d6311c47bc421783ca419c10b86b10ec546462d085a72059463e19a85cd0ca53fde0508ff6a31301ac8c4518d8b9617d28c5c555092206441dc518989ea0dea211c5d30845461e2c1827ca16342c485489b10b2a28728c2c93500e6237a8c1c97f00e62422854c593215116062c285810ca546062e786530b0a109266cc3e719b145fe1fe8ced87d633b28bed0490dce0efa701ce03062945ee48a88c500e6261a373c7050dcd45e62bd85790ca5059e0d380a702cd455e2fe84610c3d393e05d8e4e8d23059434886d70675450e2e485c7097944de1839026a263048c2df865d067e1b6434587190eba24ec7b683ef0bc94266091842d21313986730911080fb008c1c9407b8b96108a000c07d000201ea891c10d02e9442628a8394a1f713c432950db874a0e84866c4d71c2137c61f283fd1be143160e48252935f0ef44d74f079e0e0b5a7bac47b1ee942f624f8e1080cb01941bc50af835e0d0276fc1af1dbe03527e8c4d51fa214f2846c353069e12cc252853d073d420689b8dd69ed3127c254853c9e9f3de41324ecb8456094a6c3c061010535660d380a702f5355602583669a83144c29e423f862238ca0bec21f0cbe152c6a0823f02fa060c7a74d418d761ae436586d5062a05e47654be386a22f8a127c51b049d33f6269915692f700cc7b448818bae423231ac4f52101156e022897a8287050c7b944ef8ac2155412f414382863a4c2388ef519fa18d406c80d70ab642d48918f2d0c9a41cc8b685a5217a10dc440804503ba371404284a3025a01842774881a24610dc32682af2262350487d82790e9e22042a885530aae450c87f90ae9a8310dc213865102b6068409790cc99fb050c2ad8e2d01ae03647608e93217a328631782b897c713b425e4bdda2ee3502440c25f21b6220467e8d408b4b004c00d80848ab716942ad855717c635542d6d177221116962b6855b9ee62f742d6814306d216a48628d55050a10dc2ad8255229a35622adc5a90b4a16b4187812f0ab645346c34bdda18a43425dccbb9046a08cc6504bb997ba08c45dc51738432) (ReplayFast.packedGroup 6 0x16041ea43c59a623a021dfc483090a28821b7ca191456164c51440ef802a009c08840818a3a1464329400381de2b0c001808106de29c21cfc56915210dbe077836f1586000c0408569090e0e7c563919f0df61c0c1e28235157a2a3a1cfc0ef06de2b0c00180810ad2121c1df82350e122a3c3a0919714b608cc553852101420e7c2748fef15410e7e71a820d15420e0e121863481df03bc0018ac301d20da41b28e11072e01341c18569152208d454943838986294c3a18a6881df0e0c07780031586130c07483691c22298c026839e81df000c2b48ac3098603a424380ef0e860efc383872f23421004708804b009a2a02077c0e9158603bc200836914a903be56184c3000615a430e890f06de0db4077842701d2468439787310e8a1d54296849b0b3e0a140ef836914ae0a5c11a8a9487072b0c0018081159a2b0c0018081121e2b241b780ef0ad203a42438a6f077e12ac2c4870b0e0e3e8455586a90e5e296c7da91a1151e100480d8a8286df000c2b48487077e1c04331836f156103be5618003010215a426180e9090e03bc1df87070e4a11b41f98aaf06d239ac1c18a63073f1d0c54c43839586000c2b4808115222abc735852307062a4c11a8a7487070e5c08b40ef9586000c0408acb098603a41b48a610e8639ac54b40818986393433b87010e06198c372836f1c5e0d6472f87331539000e56184c3147a1c3c0018ad10cee2bbc04083fd08060fac5798a8b15ce03bc2078ad706de198c371835d007629fa077c0eb07ae110c1d1408189862b4433b8aef06b21b8c331870d06de0f3456b8ae7081e0204237839e8103120c2428a4880071c8c3878a3d1586130c243848301020e841c180ef08d611a41b786f30cc61bf4371835d000600ec1c28a7488d72b0c26183eb08d6100c213848706da103c23a8565077e1c0c372835d0e6600ec54a44759586130c1f5846b080603a428386f914ce46b407584b107ae11d429e45079586100c0748a7d150a14f4075847507ad11ae53b86f915b103be5388ac723361bec3788703147e296c1b78ac500c203bc56483ef23450e0e38780810e462b0c1c18a71158e466c37f86fb0e261bc438183cd147e2b2452d80ef15690e0e51e870f01020e843918ac3098603a4243848306b21b8c37286631c3a1c34381836f079a0efc2b2846908d629d41c18507235611c429e446b890a1be48ce8ad888d329cc37c8ad281031c8c3878a3d1586130c0748487090614541cd808108d60d6437186e90dca198c397870306de0efc2b286f508d22b5237acac309860d64371870d079a1b94381839b0dea29745328ae28deb121c56184c306b21b9438183bf0aca1ba4397851501d2120c234ca7908d111ae5618a3d0e1e1c8c040839b0a2a03a4243848514e22b3437a8ac508d6296c51f87010e1a0f34564840f148646aa37ac48709060dbc37a86f30e5e1c1456d446b87362b342418a6515920f34388872d08d6058c8204a65890612142078b9d07122922040c39b155e130c24383fd080629ec543803b06ba1b8c37286630e060dbc52e83c115aa010c03080cd01011c8e3878a3d158629941cd872315ba2b2c1fe8aea95bb130c33b83f31599299626183a114ca19dc5388ac723361bfc37d87250e0611b451f83fb07c2296c5418ac9008611ec7e94723957228f41cd85150e1e2b0c26180e9090e120c33b846d159a1c8c382872d15b70efc234856514f3185c29e4a65959629e437c8ada8e1f28f40748f8d14ca0e741cc870f14f22b6c8cd86fb0e0628fc1b48a608e1f03a4561870f205e1c0470e8add233629ec2008efc95bb2b742008a5f150940be074870f06d22b0c52e84011dfa28fc52aca5f14a93bf65338a5f8096384252eca7b147e298a387c0e915860da452f83cd0e1e1c4438186fd0e5a3bf451f919b14b93bf62438efc94bf121c2428a5f14ee4674539836f0dea1bcc39787050dfa3bf61df85651df9297e1b4848514be466c56c8a5d147e1c043318f91233a2b4a52fc3690dfe1bec3978703147e297c5318369090611ac0ae816314aa012c7e94a3f890e28fa532ca7f205e3e3457780e91586121c242836914ca03441e087010cc61c347c883cd15ae4674573502f94fe03a41b48a65147a2b0c24380d107821c0470e919b15c20e5c7088af3009610045454f8d947a03a456184871f1a453c1f98af3072e29fc570919b0df61c0c81783c0a29f28f47c680e91586121c23687230e0a0f0453f902f81a20da45324f8d873a0e640748ac3090e3e341f98a7b15ba466c37d8703078203441b48a629f1b03a4561848708da1c7c3918e1d0e0a1cb41e083bf0aca3bf48cd80d106d2297277ec487090629ec53a84690706185c283853c969f28e42c986a3146d2bd628a84bc94a31c143794a3f81a20f0251eca3d01d20d9251ecac30986120c2428aaf14a22bd401d86770df246941ae8aef15c22b9c3718a3d0cc62bcc1b7844315ae103c51f4af5955e294453f4a3d898619dc241845f07fa0d648d8917f07a628f237cc03b23361be41ae4ab38dce0d7253ec3f708060fac53e4aa38ada194a528c0e91586121c5288aa307820efc06685650a7e141c25885151d8239d42618677090e120c53a83830df6387437886e306de38bc55983589547130c33b87010e06198c372836f06ba1ccc7178359153b)))) (q (q (ReplayFast.packedGroup 6 0x3532320c2250137026c87e455b860222021e2c5cd0bed05365aa8c4682971914863825506620f1476081b504b6052c82e814d029e08940ca8f2d0c8201146e28f990ab6077425183db1a11191632290268cd7445c0f346459d820c048638255078a096c3b9905d029a053c11286418a8216b21e2c3c5066a06d47408d310c7705b474946338f521e9c015421989f60862310c1ad1e55183e2eb84368b1314541c94579824206b48af43c5836a12440b680430af2162418783c50e9e2ab22c4c1b5008612440b68579218e391c2138ec100da10d46928a0113c624548568a088af712d425385428af30cc4737455f80760d7479b80aa8ab30e8488483a68a5b132c26284cf1bf10f7e1ef83f7183d140601d8ab3078d11b60e590c48817173416943bf9772353c670822f181907ce27482bd0416140439e8e0d0d8207cc004826e871f070c0488660830f451c824418588c21d5a0bfc63b0c720f24205843f0e521c5a09ec66b027901f619b855f0ca5000e243800300fa120c5074003890e01f42ac846f1ef227940c2846d086a1564237800302fe3b041df85af09b613541d3417f80fa121c0c3838f02fe252a0c3c07d090e245a0bfc18508da10d4001807d0b1a1914243817f030e18f42968a1288db01f42364559a07e15642bc8f7900fa000c2c68645090e05fc0c3863d12ae249451989f10a5a28da2bcc18500fa10d42364559890e01f4239894b08e215e2296c2fd0a590e3e03e84871415061603e80030b1a19042438483030a05fc31e8559091615ec5238a450b1211ec4ae838f1255162603e8487090628d22bdc07d090e120c319457980fa000c2c68641090e06140bf863d08de15e22acc55908e2122a2acc63d02fe06142438641000601f4249858d091611bc2ac8579947224941c78a328ab306d403e848712ad14b607f842f1f8112be1c48620891b06e424644238b120ee21f8c305204d01f603e84831432116c4ff43d785ca1cd21e9c3011cc50efe2bd857d1c110e7e0ac861306450e263b886df068101f603e839f07110ebe0c98490873f116c2964389877e01f6241807d03220e7c1c48493086a28a21c4c07d0322124c213839f0186000c2c68645090605fc0c3863d123a232c1c4811300e6263a1cfc07d0322000c2c68641030a05fc31e845b207e1244238839e81d3063c0b8407d800601f4074845b207e1634320818502fe18f41cfca09129224541c7c4671e763b3a03ec38f000603a422d807d086a40fc213858d0c8a05fc0c3863d0d6242244a490d912290e3e03e80e908b610d4503438b89b60d92074c07d084e120c21a8a29123a03a41c4c2d905fa398c4f440e9890628a4001858d0c8a05fc0c3863d01d10dbe03680da825315741ba83b8822f05b408840e99f8203fc4a78b9b140501f600180e900fa193408b857d0de9045e32690bf0ab2000c09483af022e136c708801517c5045e2aa800309060e2c81684dd09aa0dbc1eb91af144d01f6074800309060edc1dc811706ea0e2403e85230ade122c7238a0308f2394c241891d13d2253c5138a2b01fe15a48798a8914523a5c37f438b890621aa1c4c35309b638441b28015071501f61a9800309160dbc26a8515073601f21b7cad115de0fe41ef8a8b1d2e2b9a0cec35309aa2bd208bd1790afa0672074c0e9076e0e2408b83b906ea0edc1c7838906a6000c1e9885b097a1c440cec579033a108208bc00309b613542b7836f022e2b2c56785690916110c48f86ff2139045e00184db09aa0dbc08b856909162bb422183df15c90dbe5688aef07be0fc4573844315e503a61b780e9073e0f4e221848a81d3000c1b7857d0c9a42fc2ac855d01d212f21cfc00309b613741e983d7158e0e7c56743d787ae467c56f8a930ad245f21ebce1d0dc61bec3818e4d20922a6a1e9c00309aa136c25f8ae115a21be453f436f8c9a1c1c38040e988b6216a001cac301d2000c1eb836f091611bc1e9870b0c1d0f4e25783d70926064c0c8818f06de122c237870f01d221ec43c84230e22193481683d308411c462838653076e173c1c784bc895f0dbc1eb848b08de121c51983d706de122c238846f0e1e2b0c2438b4e884712ac257837508451c3e1b783d7091611bc2428a3b07ae0dbc245846f1c8e394c387818502fe12144fa895b1252413478c8ece8e173af4385470f87ae0dbc245847108de1214520470b95da0fec544460f8c1e2bb2211d02d07660ee41c7819b084612f2383c64b075e3df42104701883e10740cd864d07711bfe24985cb21bd1bd634684208de33bec19f46779e320cfa03ec07d097918ce23c8a3486df120c50183d709160dbc1eb8483090a1a8c510436f88f22b0c241836e8c1f0fdc567438b871612f2305c3b3076a19342c4c19b084914661d983b50c963ce2235c1591dd90f5e242846b142e000c0748ac30a3212241eb451989221464237846b0a5b12145004519877e11ae56180e9000610d423585190a5a120c1eb846f06dd14b623c83d68a3311ac074851900062b0c24183d708e2280a28cc46b086a2b0c5038593141111ae241846b143211bc4ff45078c16183c25e446b8006109c21a8f7908d5126e2aa83b688d72874322817f0c7a246423589e688eb181c319446d890a121c506446b85fa41ea234c0c307710f5e57883fd08022b3c52f8a88879b) (q (ReplayFast.packedGroup 6 0x1efe52a87bf10f520a6439835106aa20a23dfca551d821f3c52d887314ba04fc32d845f14aa05243008483065600a400f8025002e0d441a983550f7e203453286d30eae21f40f3860b0c66209443b81a51fc5299632d835106aa1efc39c85bf0b8229a443e4a5d88be2954014801f004a005c76686dd0d263acc07f863294b721fc52ac34f06a611e41d049c38792270a414c5bf0b8220a244cc3ab069e0d4463883eb18c121661a8835306aa31cc1d58c6e90af148c77f469d898a3b14273869c8f0306940d58780905b0d441aa85bf1059214617982ff13711216242848311311c46194832f0e21213617e86808f470d4c1aa87a28ff30bfc3fc482786a20d5441381e711111e6e1a88355024604843cd482d8b821e6a346c35106aa16fc2e08a5a8cdf10ac1a883551ec6438c44c81e7105910ae215868c816302cc058866e88571e9421588668d1b1a34434482f8052007c01280170f3211ec319468d884e0d441aa868d083d1ffe32c833c8ff717f432c86228197096c06547f7814e3c6a3fac029002e04423f9c92b18111f86156801f002e02123efc5cd05a11f0e0a7831e8f6711ac2404711827e2022204c27305a20b3c3248710855b1f7c3e1840909761f843d987ef1a66082410282ad19e91ece3f78213042a083468887b3192d1f863f78b3f1722081c1058b2f0f662d82204c7ef0fc210245c882111b8a2cba204c35117020d540f38869170e10243e18b6106020c0c42587a5210e21ca3f0c35106aa079c43487c31b8a1f843f983010606212c3d28873035a44c443347f38fc21fbc1a883531b0635fc65d8c7707761f9e1d588608fc31fbc107821519e91ece2528e5705521ecc43342ad855a219a3efc34f16f21fbc1a78dcd0426371466d47c38fbe1f0c66547df903e07443f747c3894a005c0f047bf8a961524337c80d077621da03cc66f00f11eee27591188f6b0ce413247b3869e0d546338dcf0f43320c1f68de68f3f1924318479b9066079c44d479586a20d4c8854755884e459a2cbc35106a628f209fc597027e095442c875510ae0eec42884a509660d441a9853d0a56367c1d58da28eab096409f4597827e095409f8ef5109911fe2388a54827f212c52e87b308fe04fa2cac725051511fe12b847f14ca0eec2ca8a6505760eec00f84ad1d2a07fc2cb87f31b8a1294259853d1e4e14ac538459788f6220a23fc25714ca0eec23f85958eaa1f4a23fc47f10b904fe3d9884b14ba299409f83d30776209c1de8257105d04fe09f85970b2a398a2d8c2cb03fd165625b84a5002e07843d083050f6e1e7c3cd87b50b6216540e88cd28eab0ef43ef4597827e1e64014801f004a005c23f8632827f29942cb813f1d2a1d543ca83050f8611fc4124795a04e1efc3dd807305e62d623aac47d0fc104fe2cb8a6508fa1efc3dd82f700e6095c3ef813f0fa9165e53284b7094a005c0f0881f0f2a176c2d8875505ee176c252801703c23a542cb87e7061a01cc0e88b248b2f19540d5835106aa079c3fd80730fee165c3fa47fb8b2a2dd23aac2f703560eec1a8835306aa223441981e711363a543ff807303a21d541d58b2a8f2b207c5328e950ff601cc3ca8a6f0f751fee53387bb0ff629be1f887e694cf129400b81e103a22c9a3d9c84b14ba299c12b8a6e8f471ecc23587a2906f0d4c1aa883708d621b2537c4a5096614f46e28a6f069e0d4c1d1888294df29941dd8a6f0fe529c61de888c94df299405385ad176e090c5e682051d2a344a533c84b14ce2972380c701193129a60f3882494cf29941dd825708f2220c23c83bd10ed299612b8a6508f21e42532c4a509660d3c1a9853d07461e42531c52b1efd29860c6834494bb3de442547f3877a1fca52dc7c303ce1f5a52bc3071cc529561a983551699294e1a78353074129262398a40948f172c21a90be877715841a8835301920eea522c35106a615541dd4a43a22a3d02520c1511e8128fe1a883530a8e15241dd8886947b15541d94a3986a20d540908123105128de0648e12911f09cc20548299052079c4474a358b0a0f52519c653089e1cb2515c62d0ca528a61cd83b68dcf1b9c1e14a2184e60c42509c4f10bae3e7a04fc09f0729283e222861492ef15548b442df85de0b7c4bb49678a22144c32948ff85ee259a472c94111ca040c47f4a0d89423ef2501c57d07b527d632685f693e3455467e8ce10982337a4f4c5a10b4e12f24aecf2f07ef257462783f718bd25761fc83fb1b31256e373887892af172c2eb830c92570f7c60b83eb184524a61148225124b147c191487980760d72156c2ad124a21e41548d8907f2312a492c3f70806320243ccc8707f237d2156c2a7055a21e248ed02b055d243e01f835c90f336241fb8d8e8f5300ec3d3c4c509d241523aac42d024638f484c47458aaa44321b1c36706c60d92144c4351ee507ce2ba828903e51d0e2eb90a08e6b110c88b47318a3a11241c9472f81421484114472d8b020f6a394c44307b51c96146829718850a2e62f828b1ac905ee232817a8e470b8c78b41eb8d8207042ba80df0d3e19840f590248e2f160c1414713849207f234dc32d02421a6a388c19506451c3e32c814708ca3c6a385c5d105aa0b5c13a83108e0f0e6c71047018426457237dc45f1d251be624f84ab0b691bd60fd81f90952413a322cdb70466) (ReplayFast.packedGroup 6 0x21720bfc5910b1e418a058c867096e12942d78873090a10ec1d6818508be1164235843f07da11bc22a83ab0bca02c432d865502fd02c6058887306a20d4c28c888b0f46442c3c087f90cdd146625b84a5096612b41a883530792226c44487d70f5e442c3c0869488ab0fb4014801706a20444638443f90e611541a88459096e12942d783551bb612141d583ad030a11ac2f2843e88d702c41a983550c0110fe1aa8029002e044463f88730caa0d446ed83ab15d2117c058834f06a611bc28c85fd08d610fc393876922ae151e29183a28a331f6c07f87a288d71954001835106a6051c2fe87d30f321a343eb83b31eda151c7dc445586a2116425b84a50b5e0d546ed848507560eb4058887306a6211c3f1846b113a051c22a4459875a21cc2c987e306aa0d4c058884708d622740a3843b08060fac014801708aa044442c44558fc6000c1a883530bca223444d83bb22160ed440d8797015a0cbc0d387b70f361c720c2c3ad087612dc25285af00520d3c00b835508aa11641f2818488b300a400b83551bda0ffc0888c7e88ab00a400b835507fa0fac201811118f10eb673f815d08aa11ec2428003096e12942d7887308560d441a98355110a21fc32a85930bfa11641e4887d03ce182c4128877105e0cb42e082eb075a1d6222cc00310e60d441a983551bb62ba41d588770b2e182c441887d105e299438d8f6c88ab02c41a983550b7d10ee058835306aa116421d85bf0876116443984550b2611ec44244558876116425b84a50b5e0d3c1a8835306aa36f46e584550792146443b860b10f9146622c847b0875115623d887e8877116424284b7094a16bc1a7835106a60d5452084551ba636f46e5843b10fe222c2cb908c88ab21cc2c9845488b3121425b84a50b5e21cc1a7835106a60d542a585190c3e188c2c987e308b2118c6e38db907920eac3df889a8c470d3c1aa8dd31b9610ec3ed846708b1187e25b84a50b5e02c4439834f108e210c2c984611ba5146625b84a50b5e02c4439834f06a20d4c1aa846b0a32211c41f85931b79152e058835306aa152c300c7b31075152e25b84a50b5e21cc014834f002e0d542a58dcb0b261f8c08887b701fe31922a5c34f096e12942d7854b06a60d446de80b110e600a400b846f0bca187c1e487db022218043d1461f869e12dc01484a5096612b400b87d702221ebc300c0ff18d917961a8835306aa10143058827111a1f4c7eb87aa8a97121425b84a50b5e02c44398029002e0d441a983550b260fbc423846b113a0f2444d860b111a044444c4485896e12942d7887300520d3c00b835306aa152c6df8dc30b260f9c1f78885090a318c23d81108b7f11dc235883a8a9712dc25285af06aa0d4c2df8de107ca12142a5847b10b916fe2a584b7094a16bc439859307fa221423d84848a9700a400b835306aa152c1f58403022231ca2a5c4b7094a16bc014801706a60d546f083ed022231d2242c34f06a60d546e08ddf07d6378a23fc5c105ca17920c2c1111a51032e16c8e63109502c643984850caa17fc195835106aa152c524860110f621fc2c9848308c202c40f3887d0b7e061439386d30ed2299439c861f1106151c291856e8163180443d84850a9612dc23f80cb094a16bc439882501621e44749842b149221fc41285c108c2195441782eb21921d6c3a490b88163292443f814908c2120c2c9865508560d3c1aa80b10c4634a441785c103560bac34d87632191188e2158029003e009400b80f90c6606ac89546019736152e23f834f090a21cc06587d50b2612dc25285af06aa1fd46d3417982f2380a242c0cb08fe1f8c22acb9b110905fe4468597113d032e439832b08fe188c39b88970f2605140ae8313085600a4012835106aa1154242863d0cb6197444f813f1096165c529881b0376223423780bb02b62274065889b03ce20cc3db82eb0f36069407f8f3c81970cc4215801f004a05fc08d80ca88ab0d4c1aa85fb0c0222742378454890b21cc195847f0c461cdc44b8793105a0d441a983550c8e22341dd859708b6206c44f860b090a22742a58a5b1135191e439847f0c461cdc44b8793105a0514347889f14a611bc44e8647103604fc12c87f70f2d191e243814506560d441aa854d0176191c39c86d30eae226c0f388330f6e069434d468f890e21cc195847f0c461cdc44b8793105a10ac1a883550a92191c39c868f0da61dec3cb8e9308de22743ab889b03ce20cc3db82eb0f363baa3bdc48710e611fc39b882d065615240a281a701661dec3cd87b68f27117c2318a4311391cde39b845f08ca119c52188908e6f20343d6880d105221cc32a85ff028a0cac51c8811077604fc443884d0fee121c36a87930e6e030451f8259112928e651c81a5028a3dbc36886931f56059c44387950f252036439815d096e129423f85af00520d3c00b83550b2604446d347bf8c162232311c47f0c4617fc442462388fe188c442846710f5188e23f8873110a21ec32a85930c461da43b886c90dbe413409f8f6f101911fe23f87be94b7433c3ab47cf835a44423dfca5b1d8229543df8f790f9e212a0c0c65d03011f3e439865d085600a400f8025002e21ec3e790f70c65060617e81808f7f295452d81490c0221cc22f87bf1106165c43b8a5d101a087c894831494bb3b0452a87cf027e096432e87f70f21))) (q (ReplayFast.packedGroup 6 0x32320f8c00d038e072c3fe847703ca20c42158845043e07c223bc1c70392072c236cc8d1a0a08bc5e6446b8cb242bc826877e88b307340e3816906e603e47b544558dfa351a21ec1c70392072c68281f183e2327a00ac4a7096a005412d853d044110ae0e681c903960c8418f864921350eee3e280a70f0d07be2378f78815f15ec2d64015802a1fb40e381c92291008e23b8f14803b44943a88e5c801b003405784a7004612d442d801d03de3bd40dc80c10a7a3a4c237839501b60da41d1428d8e8610da136c4791e9d07be00681ef10b5098e7298264844711bc1ca41ef815e007442f878b077a21ba00ec1c90396095c12c85571736094c0c88f1d092211bc3c587cb10d6212443a80a70e1d005600e801500fd06f63808d1315f102be064856108d90036006880704d61ef40d4822104da098c3c2842b0aca029c13481bd0a72206482686dd0cfe02ba0dec26b0f7a09b42158785014e088400682631802131c0e48bcd09d207345f381cb17b609a42b2877d096a06f42bd815709fe201439e82231c1a07bc34f426d90160034403826b0f7a06a4110852307763bd440c8b511d2611bc409426b84423b045cd857a84d307241348bcd040e3002134c1c9039608bc68281f1840e3522057c1c703922edc5e68c0109d2131c27f86ab0e7a035470680af03e108860e581c70b59009e0e681c71b6233341468d5e801b1f943ce846b1006009c402877d05ce120c006830704d22002006c79d003a071c00a800d087a096c22c8784801b00740e481cb002a003468282051692115403f400d83a607543be8027100a11ac40182230442121410384a504da09ac00644a5839a3582242c79d003a072400a84550f0a01fc0398b3c890707340e381c9039632cc6ad8d3b0906343a235c485060220043f281d1090a0c1422a846a890b07340e4843b059d120e111822104da09ac0ea81d3001909a63f281d1004e20140e681c7060a200c1348cae88d71f943c2801d038e00543ce845980fe01cc59344558fca205c0e5825b102a10f427d9162887b1f9440b81c7102a13ec667442b838e1e140538bb6851701cc57f41598cae298a013c1cd03961f0c3de8027063e063419083450f3a07240ca864905ae200c2158819060e205c7eb880e804f07340e587c30972129c4008eab063e06340cb802702b216d40e681c70516334a0acc331002a389a013c7bd1002073401381c7002a1e7408780fd0e4a30a2058c159016110ae0e681cb1d550eee77a881908ce203a1b9c6290c72189a1afc64914c20c8a1aac40f16450d4e1068213192d0d46121825e869f17ac329433b9c760d72120c03f04810c9e32685f2855b172427b42418e420d7a0f0cc670eca1d543d0413f841a30ea065cb1d16ae15dc5c740b1839a072c30983268053096c18740258d4a05c200fc1ad1cc224ea00bc7a51b8a116401480b1003e0d3c25683550fde207c433813f002e121410682130f2a218401285f1060607fc6478c9507d63272012cdc501960d441a98cb7075632e200bc029103e1fbc00b801f010a129401285651b8a032c05881e1166612ec63b824b048617348c7846b224235020f0c029103e1e9400b801f010a116401280cb016210ac1a783550be20c1c1818b171096208c07c8578827f11640588867002e007c04280cb069e0d5409f8b6517162df42f883eb173d04fe014881f0f4a005c00f808501960d441a9848503721e54430813f1b0a0eac6c0413f804a1594058830704be020e06080da80e33bd41324029804a032c058842b06a20d4c0148a4710d21c443d2878d10ce048c1de81ab10c2217422d83b5173621b4056813d0f9900a61a8835322160a140588029002e291c74988690f4a2184433811500e2040419d886c80e311bc42e402590e201c43f78025019602c41a888230f1a1de412c8861101202ec2a681e504821af43628f71148e21a2038c0251046005c00f80cd01061fbc0388025095a07fc22a842b002e007c0668083055a12b40ff80b1096e00a425285f106e604fc4258809060e079413f81e1103e2d1458f828d16710dce2158017003e033404180cb016200a41a78355035e291c3d2886910ce274c0a085c5162e1a2408887151492270c43640718776007c01284ad03fe0d4443887ef0f4a208c12c8071101207941b98d2b042637146484373804a208c4388259101207941a8877910c20d4c21e8d2f098a0dca21ec34f06a60eac691437383ca032c05885db09ce13f439e8e4f0cc61af48358372877712143d2433b87922162012c0b107760c0c182835106aa079c3d28871103e129400b81e110960d44241877904b2146401284b3045231dc0d680cb06a60d543f7886910122184644812303a2087c19d88370dba1b547d586b91c9e0834677843d19d114660d680cb085621a409191588907212c0d680cb0856120c36c868b090a05040918868890b1e3403987ee8907212c0d680cb06750eee4388483016214640c28c7707763a5424245199d2a066c52284858fde1e9424280730f191216065835106a62d743f38b5e8907005c00f80851b8a096463b8b330fdd11ae89a8b6688b310ac3f044559b8a2cca21fc62f0a85032e06587a48877063c1a243ad95fa1a12065c0cb05f21fba0c2c5cd05a904f6241813c80f300d403c413d81fe04f2058c0b114aa) (q (ReplayFast.packedGroup 6 0x11aa3d0c6550b69162e283858a8f3b110c05c43ed87da100c60f479b8b022c423cccba7175a0fac5d4479797da17745f745d58a960dea2e8c5d50ba211aa3cac4151d311e4e11584b105051e462f686528f1f145c235478da30e03da3c2c5ef0ca5178e0a190d68bc31e142f18db50bc236a22f1c5df0bc636b23accc01174a1d645fa478b806a131483446038a86180c23547898a3217d23c3c0a712851e166ba8d710bba35ba0f9c5df098607ca3c1cd1707d634623bfc77f1a091e064b38a2b0a851dfe6208d491a8613a43ac477d880615d434e477b974a2fd46028be720a2100c75090448eef17342fa476989b2401a3b3c49f03fd16c627985b0859b078c54f8583059a259c235476589961b9c399475b8c9217d23acc03f0e411d5e1ec8bbe8eab0eac7f5875194a20f0a333c7050ccd1ce609881a0887f135421f47379aea0a5c622472789ce1c82392ccc707563312390c4c520a91c7e2628b1310f11c7602984e91c2d1c6e5fc83ab17ed1c5614a8cd286770cec80947118e221c54451810311411c5607f810111511c4645388bd01fa22b2380c701178a13045e14701898e133461346ff89a200f45d046998b0609fa2cbc5970d32304c1178d528d3308c411a8bde8a3b14741ca445388a609a2312c31d045517fe8b9833e845b0c7411645979776339c1198ca2824f049c07b4595896a036a1c2c0d116e90d7e2ca8597185109c6139835e82f7090c397409781be15d414784cf1c5e18f437186ed0dd21b0470e86870e8e41441388d470dc23e242cf8121028a3c140d286550da205ec0c580970709015e267803b0aea0d2406f84031c5e1a0c14786df0dc61ba40d2877702be1b043a3905104e2167c09085ff0caa189487a8749071e015c34c43cf8ae60f3a2a2c4c30a891bf606c81a08df70a3c82846df88061b8473690448da7010c71346cf8d9e1b4c63f83fd18c91b4e1f283e718d91b3e6348c848d8f15541db8e21216506ce0d98ec28d7f420c50246bd8caa42da33bc1a90cee3aca1eec58107b91ace7108f288d2b16fc1bd4497886a1a8a1c3c497070d1a3e06887668d1b00cc7864683899e1a0a342c02104551a0e1478c3e8d0338bc37186c101be15d482884cf1c5e18f437482eb1f0d19fe26982911de519be33782f305da242a337c8ed05de2602087c043021d191e15d827e86c315d41b0463d9c5e00fc78746398442411a319c01100420452314c32b0176429c77b46278962128c29f443380aa10ca311c8570add187e1b38365001e127c1bd443b88e23a4a00ec2fb09f600721afc30106be10ec169460b8a6214dc235453b8a6614ec28c4605860e42d2300c5ab0b4611aa2fec3310b0117ae12d874e8867101c09c80e108661c7c331870d1f5d0f3e07083ed079d0d8626783fd0c3a3f241b045e597260a0a216c42d2155163e232858e8b8b087c8948f6e8b7f01a481a45b588ca3562013d0d504e611dc013459799a60a3c6574591818e00aa2c7c1471c9217a4340457b8c6a38848c445058c9a17d2281c505092a140a2bcc0311fb9152e27690fa802f005c4f44507802e141a28cc017228512f600b8eee8977005c8c844b7802e40b225ac0171d8d12ce00b8e76895b005c79844a7802e3ae2252c0171d51121600b8e5a8907005c3024477802e382a096c017025900ae00b802a88d7005c25e43738d023be41b94459852a1d1c3418e70888311bc825443d93ea15ba215c34710f200ec75143bb89961d9a1c0cd0b045e2f62135c1ad22b109a60cc8652846f030c514422184123f1a0f8c303111d072621a86fe82f342248774167865a41c20acc4650d2905260d28ece81630bbc87540af865a1b1a013c64905ad00561358015038e07248b691490f71005600a80271dea02bc0e681cb1d5620e4006821f087902be05780150f063bd43f84027815e07340e580151d5600340138786815f03340578027001902be0e380a7176e07340e580151d5602ba013c21f004d02be13487e8804f0054006823b038e072c2d68bdb014e1e3c29c8260802b003411d801504ba1bec0e381cb015e2e6c05881f1002a00340e381cb004e1f1c3e2821f22ee17fc32c8f7f02f23bfa013c149016207c400a800d004e20d410f81451ede1b4436786c90d261afc3b4816702b21e2442a823708ed009e0e381cb22ee009a0bec46f1999009e00681f1209a1b5435c86d70d661b247b7817d0e921b74349822103e20dcc2c680b1038e3334013822f08b22072110c149044211bc2bd4237838e072c0618e05015d05f60a480b1001a129c25a81cb1daa20f40be8d4b046e14f42bd8ea7077505f60e381cb22ed052600a81f1016210ac00687c70fb21f142fe821f1dca05240be86d10d9e1b243ee86d30d7e1b542208ed508d60e040aa87d0885702c40f88015001a071c0e5842b10a6210432c821f21ea44bc11a8c9e885702c40f88015001a17f40a3842b106a087c7b786d10d9e1b2434986d30d7e1da40b3844102b21e241c0885502aa11de76a884e8857051c0f881c7039619640d484851e3502c60f881cd038e072c058831f0856053c23b848310561f040d484650e1e12168ba8b50890711dc0f88659039a072c18f818d064217ec0a781c722ee241477f862503521dc43dc86df05c21ffa23bc0150856208400a800d038e07243f581e504d2) (ReplayFast.packedGroup 6 0x208c61e408b800a01642b782590aca03340458ddd18262e0c6738597005e131c87f871d0032454c696408b800a01642b782590aca03340459153003243fc1d688371669022e1a48f2703a6022c1d680550ec22f1464d8cab005e419c38e86f70cda130c2028e0d071e34047f380dd1f960aec67880e301c232c47008c308117074c397880f0ec2022a0e9cb350e5e209a02cc0050ade15443bc825b04b2159406680591cd6074c2cb90ff0032454c26684c107962eec5e8883916090f2e260823516520f2c64844cd982208d467241d38aca096412d87790ade154400280591cd6074c8a9801921fe45da0e9c3490aca096412d87790ade154400280591cd603340e9872f075a211459084cd09ce20ac71b882d175e37ec39e8bb10cc638347d98f911fce15c420282bb07b22efc2b98577178e38045d941d383a61c0440a86670ea22ef44098b068ccf2ebc4098afa83a708d441a883310621d544174059878e20640e986a50ca20164280d153097f06e46fe4059878e033425f8c01098214040ec8bcd00b22c04106871d220200c45d34501a23e193416a8d2517d112fe88f80cd0466352426084e7097e07640528e0f005a0c442ed84fd0e821bac43c8b4b0e3a341a052c2a905361cac01780a4897f193406682d51a4a1d9468183cb805e1c721e3d0b31915074e0e985970e5e43fc1d18019130e454c8a441d3819a45dc39790ff074600644c389fd22a60eac0e9882e800b00143ab8e6b0b59022e64d875119d500160028565019a022c6ee8c131b760cee26285008117001412c856f0aa61594045833b103a208219dd14d0e5e206a045c0050aca27c43ab8b35077e139c04585db09fa1d04375887920922f12045c757000a2cd41df89f104b215bc8a68565019a14045e28bd9040e3f3c39e8e0d0f760aec19d4005800a20a400282590ade1544325825b0116408c3b988170a0a0a6c3be881882570104274883e811700143ab8596800b15bc2a882590aca033400285db20ea04ac7358369108a12fc045412b8bb6453406683cb203e12fc3bf808b89ce13f43a08709078d001612c856f0aa20014735907522ed001612c856f229a154c326825b0aca033400281c720461dcc80f8045097e1d5c09581d905360c3c16b847701161dfc3ac83490466350c6828c411a720f1c01d81c100b2037c333412b8256300427386e717d104ae066812b078e256c40147578ade154412c9074800b45dc12c856f229a1594066872f00090f2e1a489f11772211427384fd0e7a1d0433186eb10f2412472f8359175e2ec401f8e451f662e8c20283cb0ae21d5a002c825102200145fc481190222f0a422cccf108708c411a8be48eb31d645fa477f98020a861198d4882571dcc3a7812b05421dfc1198c0109ce1b9a3bfc77f1a92082c68248419f1617d241fc2070e4120f626388128f1708343c5483b9cd62c9a409c033102520e6019871c906f1d8466848279bca1d4469a44cd8462133411a8be50426209a38ec20d0e3920d64188833005e20aa419c80119d120c64008b2a905f31245954761898e1d84409482d846a08cc0178ca9105713048344827846200cc8348be4904b2094413482997ee39ac413c23519891db6804876c904b08d44008cc6904703ec80248218ee6408c001881f03b20a6c6018d97157e31746db80571ac5207e3f48bf0903b3b8c6d98c031b3e365c68f84e704161c7a40dc0cd1b3e368c3a88d1e902f205c397881997ee08cc6a24817874642245fb901f09421dcc1198d691a8a0a6c3becf851f2d1d661a48bdb038614346028ba50efa2f9a373cee30ee60b643a7812b05422f341058758800b00143a886e6902b2f5c3a88c149027084c8344395872a112c1d346e7979e1b9c5e948119816305402086e787561b9c72f44d389a6081483f43c387560f0c5358d46901f2d0c5c187511709203623b830e8ea3404c1d5875090170bfc17c89ec9013143c04c83ab1f9a404a0f2c1e5139d201e89f8986900b147c11340a58e5608cc6208d051a8634e46a681c100a6132c06f86df014a10aa395cb4904662c0202bc72b00ad200e6bd8beb046634f23b2cb4716ce08cc57f433b84b607562f5830f17b9074e0e981d5046a0cec1028bd1179e1d945e9433b96062c1c57d833b16091d961d5876490030eac7f68a6b07851ff657f8b25046a2d9a3fcc2351af51fde4c0826b11d91fd62eb812f05aa0a6c3a147f19b6e365c62e86831ac51fbe1bb83790fdb127c7e247eb9a3e2dcc1068db28fd335cc1198d3a8fcf0cd43f342f191ce23ac17888ee8fcf04bc84b8e328fcb04bc2eb827305ad1f8e8bc8583056d1f86297853509061f123eec91513c6274c13547db8ba20b4a3ecc04b219905ae0b58b1712dd02e61d3846f01711e962e882d68c7b100c31e45e78cb6179a308c3330ca618443d247d78a3217ca253c4a70ca503de20880f68fab259c29e47d392ce18523e8c4d5141a14f2253c54b06fa173c25343b78b023a2a1c6c38d076d1f364a088e512591f2e6fe81f88f8f3d941bd43d78b820f5a3e2c5d10ca51f0e18186010be91f0603181fe8ecf383c0ed800f0ecd1efe2ab823b001a0cdc28c86528f7b0b8c4be47b99d1e07fa3dbc6531d1e17440ff47b38596194a3d7c3ff0d9d1eb636784031a511eae28987a58c1a11aa3d1cf130ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x1fba11bc00500b238b40cf825904b613640ed81c71f3a150c3338513046e34940f28d0e846f001402c8e2d033e15b43c28f728313130c38e41558bb60a1414d85f10066022c0aa820d0e3a1c842618d9882ab345c690878306b1016600280590e123a4c00281550d4a162402c85310ada096412d8565019a117c1cd823703120f1c2d791650786131437388130e01062629c80150a4618d48a4898112c626244ca86590a9a06244bf8f110c16152c2fd862303522e6c49a415582aa3a4a103cd0f040e35c20aac059000a0e6c22685890a6e14e42b6825904b6159406681550b5e45941e184bf098a01048248ee31f061b9427186650e4213f410885db080a1334161900b056e0c420aac155000912fe2d7916508da04ac1e1444d9d26096431a806101ae0364002858900b214e42b6823720b22e742ea84bf025e1d0c0d0831b089a399a25fc059000a14c42b6823704b22e7483a825b1ee610d425f4709873a3a4a380cbf7045e3512373cb010da708bc5a443c3993e33141e18cc68b5f2fd48818cc2897f1d3c187840480b316bc19a80050ada005402c852f0a6a17443804059930e001402c86a51f3a16bc19a8259229212fc0fe45af8b5e016412c819f0d4a261c59981b90f9516be12d830f000a16bc29780150a6a146400280590b5e15b429a819f0ce516be0028f9d00b209640fd8577a292261a281c5ed0aed0a0e18d80f1050510165f48cb3045e34ea167c5350a5e14643c4862b1545070e26a85ae82ab145c83a4059800a15b400a8405066a1b9c281825b02aa001412c90731e9a070c2b28f9d1dc601620aac5a520e6101419a82cf01ae0364002856d002a17348c789670da61f8471f862b0c0e056c2fa839303420554097903d05920ab2369c405066a00142e689670bb609648398f4d0386140c06c82cf01ae1b4c036825b0aca3e742a18ee309aa17d42f982d9084e1c2421a80dc8e1311b487386f721f230a4667840309d20d62373c52f0a6a1744339c7811d250166188908900b1101612c8f830dce001202cc46d080a075427480591965140e3398503066a00142978535002a17442b6870194563a4a281c2590a06001433985350a5e0b3c06c856d04b641cc2d28701061e3a4c7ae8ca08e0300542d487d70a321e243c28e3f0c0e3a240ad84ad056d19ce16780d701b200142c48f5f0ce51bde10391628ce700142c48f9d0ada005437b86670ce6001400a8f9d0b121bdc333856d0c76001416785890dee169483980d701b20adc16282c704e60684551815b089a3a4a339c2b90c77135426645899f2a2a34536822f15490b3e760858904b200147ce8ee30ce6036483985a51e9a11b4384825b0622001412c8f9d1dc615b40ca814f20660b3c380458984b200147ce8ee301b2005483985a51e9a11b42c48701066a18ec256470184b207922c4c00520e616947d38f9d0ce6036412d905d1d860544380858902aa416488983db03cd1c061878283055d19ce76080051f4e03642b685a50ce61bdc19a85cd231e259c380814f0e133c940b84701866a40c430a906d02a23a040b84673800a3e7400a86730def09640028f9d1dc61b9e8398f4d03ca11b2339c3350ccf17344b387c28ca3261417389cc8bd72d8c6c582131979174e262901709f9165e48c89e713a20484135457792ce1802281c1e5153d13766988738899b45e42d741e5930e07944cf44059a7e2fbc1178cbe86b313148018358879700fc5d1437f90a20dfc17682f512210dfe1bf89b8875b011c7d243818ba613da1bfc2ff05f623da0eacd3d17d608bc65a41d3824609aa0e1c4d71f35037647687f702462632052c3330341022e6ca8db51ac2416c62d403396ea2da458a905b16a50016002856f12ee022c2b787750bb6029412c80050c6a159406680dd006639ac6018db30fd6347c3d48d9680673c9c59a83ad0a061d04339803300a60e0464d4033a0ce01dc0198bc481bb43fc00c903681172e6412c80050c6a096c04580dd00520c4414d81c305ad037606e808b014a2e6412c80050c6a096c40f874f05aa070e88f8069233103760458259000a1cbc266850102aa0dea045c5ad04b6022c1888285061e02943ab911f04b60964002863517320cd406681c301b233446d98d1f16e6131c721408b9732096400286350116220416a80690e8a15ba045c0a504b2001431a825b0aca03340ea85eb198234545f88d8d098e00e43ab871d011502965cc8259000a18d40e9840501ba39ac1e585db0eea15bc2a8855309ba17d42f981d90b2e0dfc007801b03ba383c2518285014a3a2c2bb459783b2176c735840f06f6003c7078285014a15de5fa8bfb180a44ec5d244dd838e137430081da8797101488f81d317320964002863504b60f2c16a82d705360c421e5c0dd04b60f2a280c00f003238e40ee44cd893e12a47f981dc81bb09643978155080a067c00281b901b910160e9919700090f2e18785eb0fd22fa20e9d17703a609642b78551078d074e2b789770009070e32080e385aa288416b40dd8d4a036c34a84a91d6d022e12d85eb061e1ff202cc041107d00162b7855104b2159400280590116367c1e386a50ca203342808e6b1b6603745ec8c0d0f162c3a06ece6b16e603742628d9681bb00bc02a8e6b20d21c748788d271a163454347835d038602440ec86ed0856) (q (ReplayFast.packedGroup 6 0x3748378e930b2e0c242e685a51e4a001412f907322da3d4c0e985ad06a2091c156918f0f86147c312905c83a705543d740dd810e3a4c7b98427086a165c18485cd0b4a3c94002825f01b2035c83982d90b1e3d4c06e8ef508761dac5158391220e092c036848503a503760438e931ee6109c21a85a51e4a0c24002825f20e60b6403685410eca05545cd839b07b603748078247231e0c641e4c35f079103762d28f2501ba0c223d7c7af074513be27791688ed7403c1238609231d165e181808701b2035c2d285971ee610d474984dd1012021c06c80d7060616947b9843509ba001412f82830f0a19be12385ac8b2f0c0c14285db010e001412f80d901ae169483982d900da1dac7b485410eca3a44749815507363dcc21a858f08f60f6c213819f09ba0adc0ad83170cde165a3b5c303010e036406b85a520e645b40a1876b056e12b4805819f04a6053c807476b9d121c5c3b5865304a6172c18b84dc8ecb12c43b2442d9412281c48a89e3085a280200eca0b143a262c50d89e70a9200722aec7e906f90f261e4855c8b1f0184749843506fe0df41cd87310a95121661d8485130d037616c806d0aba0f241af82c31876121406e43c9936a26ec4d389b3127a0f242c74809856e05b40cf40b98aae0054298860b0ba207dc27b409f81720e8a040c3a30102027a242c485187620244074813808216b2408d10f22891f0e3e18480901f30ac61d480b8a7209920e9ca3b124e074c4f9466f9876121401e880b1afa19ba405cfa3101331ec8b54485994a443c66a880919ad114e22984848ffb040c08088e08fef097476482648fdf001412f47ed87c2301a270c4e1056e09d474d47e99cce152a3f0c62b0f451f6e7fb8e20894f129c129402980520e8a3e9d00f04a503a60ca80e88f8b403c7834109807e04223c5c0050f1615023e1c5070ca51bc630586cf8aa613da226c44d0d9e100437845f38b9a17ca16dc8e905b623aa17bc96905ee23b216fc2f305bd1ca626a89670c5614f2229c1f7055909f627385751f6503c682184b10e5103b62298430814b03c407680a504f90bb64dc896909f626da16ec2f305da0b7448047bd923226c407e894c8f5f147481d918e8e034534234466fa23a31aa333c6670cde1c044d3455d93ce285c0e9891886ff2e747cf855d1cc90bc61bf82f10f5e0bf487047af91fe260a3d6d18f0f711e0e19a85cd12cd01063c1872e807b010401e47a3866a1f123cec2f905c2241a3c5c143145515362a685888d03100c34047839ea63892253c51f094e08aa1e5c03b079500f601c803d174d1dfe32485f28efb1cbc1d1442d8caa10b23bcc3a30f3a0e9a3bac46f1ccd1d96251853c8ec3315c6ae8dad156e2ff402b8d9a8eb306741d044b7896e0ee23abc987140e13ec502464b8c92192c27b4755889e11141d04237846e3132191c27306461924071475189aa259c29f47459cce022a3a0c5d109791a36109868c8d030a3c340442d85fa10b2214c1ad0851178e00285e28dbf00fc36f447f8cba11fa2f2c57f0bc909e630682788c17005430542838b0e0a0a221c443072e12841c9802109460f6a045c1e301151a4617c86908e7b001412e413d834a04f210bc2e9042d10a62149130830310bc0c046ab841a1aaa39cc03f1e1e0d6a1cac39507451c0617c88f88de30fa43d78dca8ce712a400c81fc8ccf19bc4b444bda1a612f213cc2790641194600a84b48b5f15fc19145898ca2244a2a6c7bd11e109de13b831e897f06a432c86f082d33c640b444a786320ada096c12d0841113669487ad1d621b3a218cf610e590f1e252865287871e8c3294359809210c21a9c1fb0fda07e219ecdfd03f906660a8819885f743041a98d33040a33d20ccc19904d2053c3e9420984120bec667820f16e10bee1088215164d08266b88cb304262d62103c20716e2082468e4207842a082c59e4203840632cc646820b199d080e10382110406347212dc65d0679088e1d18223074d0966228844721b5067e02191a681172a7c74740598e8618d40f340298ade1dd481d4005800a022c29c852f00b238b40cf8e87002209647a6825b001e15b426c81c706b219242e884a70ef20e4401485190f721d3c6b48d6b1a1e202469d4029800a016426c808b0a5e071c1ac85d105f600a21acc00500b238b426c808b0a72067c2b6867285f7016400284d91c5a022c29c852f033e15b40e385190ce5022e00280591c5a067c88f825909b2076c743800f038e022c0fe81f9095212ac7ce8e8f06b21f6c13982fa86b3022c00280591c5a067c743800f04b207f47478f9d095612a435280111e9a13640ed829b063e0bee30a815588de3a4a045c00500b238b40cf825b09b2076c743802d0ada1594066808b02aa3dcc21b87f50e9e343c6b88b59031213346ba42379016242c17d892082ab022c7b98437000a016426c81db0fea00a2045c00500b238b4735911f04b63a1c0168565019a022c0c28d251a1e35c45ac8d67098a1c72045c005046e14c42ed80591c5a39ac0cf84d903b60a147438049005a15b40e38565019a0a6c154803301161f5c1ac85710b0205542748d171a4230ec6bb4359800a016426c81c7046e14c40ed82a90fae3a1c00882591e9a38b4352829b063e067c28c8aa31cd60124016856d0aca0334305861509c60ab47538155081e) (ReplayFast.packedGroup 6 0x5413c831f09660e5239cc6490c9a0f0a39bcb3719fe083464e43e587fa0f946794717935624fc4e289c10e1706a45a846f5a1da1f8a00ec3070039193e324864d0c9e0f0a052c0a504fd1a167a98e07019119c618081e08c7703247038a368b9733346148163176d162657c821517851176107821519f1097e12f9080887b147c18c86850e2d0fb628e83c487af141c22e43c5878a1e62000c67100010f161f6914b181d0ebe02984e907890b9601f803516290b3e4e789e305ca281a139c981132625e44ca893507ae262a0c2c273030a18ec21e80150a5e14d43c482cf087e0eba21ece6304e6061431d8589087a13542fa85cd1a4910f62a187831a490b462e5908a830b09cc31d8537002a14c43c4853905a20cd43ef81850afe063c30584a51fbe1244156854b08121dd2168ce631a4a1622139c5891cc6422431d8589002a14dc731874f05e20b4421e82728b1300142b28fb10b1222ca339c94513ee11944fd466f915a235423288d88c773b24731802685ab11e478f42738e9e0cd417880150a7214c416887a30ba2160c139861505aa11bc8744625882228ca308c77d17b9085e32a82168c13037416745f78f0e230a257c659095d175e39783a089e70c642794597926e029c45a42d1802a42243a7853105a116262cb858901a22d6c3d48b3a8b132bfc5f580350b122f2a2cbcb6501a22fba2c4c4e917de1c845f544ff97ea350c1198d96894f13dc308443d84ea12921e2ce8509fd0b763ef801a85b7003c1be401b85ba0b6c4b2401980360062041c083087a17e42fb84d5078a394c7b98e47002a146469284a70a620992253ce75094d10f621e8f7304c510f621e80828a9b16243ce854c8b1f256405388d28a3b22cc053893489e7147c30a44f1931623b4217899289df3f5c4c9433d81160cf226fd12d17dd020e26f81b91cc6020c0134451a3121142270d09104fd137e73187f71cc60994013855709be037400a852f0a6a122c31687a307861d3c5128d6e89bf137c73182650ada138411b85e11d3e2d62270c0dd0c75137e73187f6894f45ec57f448598822e941198c5c88a72bfc5f78213176903b607681a088a322041bb903d09e20b52173d01120be1ab2064c5610191089e11388ec84e30b9c17f89d681930324129422792f20bac4c942258486112c0138271044e19cc112444b84861bd2223c90305d22482216c6530a96176200cc01902b637f2210c00f09bd0b462e882d0883f002439c43c9804e09940608252877f00d403a43ad898a132c6c64395832e094a1bfc52b0cae16d21a8c2570c690bde3cb8bf285bf1d947ef42db85be0b6a170c24721fd0b7616e82f711ee0b8447a42f785f20b9c4d242f585ee214449082f511f1019e7158e07083a107c279806681bb0cc406e42f785ee264a16bc73719650a06848828084b32fa465982351ae5078612c81e0853f352460082331b65096600e8773008a096418790090fea10da12fceaf18b509761198c008253358c62e8db71b2e2afc0948c0284b30074213877305b201b41818259086a1f7212cc01d1c5a465c0138f53203e12847359073044505ce1ca8d308253015c6cf401d803a037619b80278fde097200ec08701b21694839916d003a0eb40238367219a00ac8048d31004e0c3c06e8f4302e5037621b874303ce096488b4027810e0364839916d0b4a0074023802b1a6201741b484a32012433401385cd06060b5c14083170b59009e04380d920e645b42d2801d008e00ac698836909b61284804800504be035c1848027064e1dfc129822b062e41940cf82b6804f0c240439073003a011c1b3836909b64024002825f219a035c5cd819f0cde129c3c2401d810e036406b85a520e603741878311003a0a7c0948143004e07867b980868253021c00280d901ae16947e8812902e6175c0978f4308421d0c0d0857b0afa11441ed4173944a36aa094c087000a3f4421b874306a216b200ec0dd06220c3c04380d901ae1694839801d02863dcc013c43708763b042eb812f0ca60684304815a803b0374188830f010e001412f80d901ae03342d2801d00c2284c042802d004e04a40978421034205cc1d48e2108a2391c246848107b60e6c38589f106a2464c1df412980c2021402184ef010e001412f80d706fe2c8c1298e7b04e60ada013c01d00c2021402184ef01ba0c3c1888087000a097c06b8437082e009c0b98e2102522d04270825282e713bc5098087000a097c06b907320b2462425480e31d95009e0308085008613bc5098087000a097c06b90731682038c3e9401d81ba0c3c043800504be01b47a9801d004e3d0c5128173013e10b2013c087000a097c7a980dd003a0c3c21b85d701ae036409781a1004e1d5c040d1271b65009e1d383a30896020200ec087000a097c7a9830f01b2035c2d285230a821d940f08437004e00720f0c12f03ce06841ed844708a20e82013c311061e021c002825f01ae1694839916d0eca3a2c0f08043053a402c0cf880d004e1f1206ec08701ba17c47b941d3874e0e8c224851c81bb021c002825f20e645b42cb83090b9a3dcc21a8e9301ba41bc0e98ef521a2463c229873106fd074e0438e931ee6109c21a859706121694792800504be035c83982d900da074c2778f9f16460dfc8c782530892399c398831917360f220e9c0871ee6))) (q (ReplayFast.packedGroup 6 0x1a47a644a783f219c4756448781ae1bf223ec35d0e661a6216dc36506ce127c16d4475879a1e32209c4130341112641c8436882f0d0c0d043df87be1fca204c4750502055a1ebc3310092389a18dc31b01490c76811808285570014043429d8be2398a08ad18f066a3994749846908922c8c204855c82230f5c240410b809206dc1988f331bfe0222072cf790092039400a8111021612d40db84730296036a088c0491e8e039412a829d0602012407c81b706620b6480c81111252386c18f80ad0186394c21388ed12c6262449a897912fe069419784872125039602481b7066200140738089203a045470d80e504aa431c23e854103b220fc2d6413d8c820c74116851b21b904362d290730efa12b205dc1b7002a1652024c0bb00920224863898681770124021825505b20c0418382ab021a13c465388ed12c625e44c5893513120cbc09084ef017611c409e898e8093010c12a8049082e18d48a44417808606dc7288e5300860954024800f094e0c1420b44a7886e09540098331000a129c18081e7011240fc32844a780860954024800f082f07e48a443dd996a1fe45f542dd85ba0bc21e5ca2b074100f601e83ca873f13e42cd4323810e020a139c8cf014e254a0a7c28f20ad01f612182251e4101a619b823b002a136428b900d1db239ac7438e2d05520a6c0088013201e0e7c426855700fa0c0c3eb851906661efc2258e3f094e12ac18e8eb70a8601a40d084890f8a0f6c22680e98f522062034c41700d101f626c8517201a39ac7168ed905520a6c7438011201e213419b80050aae0e7c00a82571d6e090c074807d0a7238fc746864f031a0f7473a83c50f1e262a03ed00d1db23a1c008900f109a145c12b8eb7048603a426c8e6b1c5a0aa414d8337000a155c1cf8313005a00542a1814f031a0c7424983c30f46109c1ee8273020e253403e88c8829f155c14d84d920a619243d584a7061e3ddc3f2818f207a1c1c24840e981d2053c191830e909b3a1c0088ed90536136480790071d1a063478e8ffa9097281446283bd13f91fb6207838086530cb419489c887a32e241e88b0a8da70b2c0fd43df87be1fb4607461d96021b4c59342a1854236ca127c2cb049d147e28f82288263187450f402583620092034c069026121262b4871c908f03a432080e91eb10a06162828090871d0c097828185020682209c413162113ce2c184f30ca504964e9891b024a240a328ce9721da1cb20b7c65102dd20fe85989250c811fb649587ec84d30f845bb422d813a09a428f822c86ef0de41bb800f2179203649a895309f625423f4c7e9131519ae3358e328f7335b46ba83eb1acd136e26d8a5e8bd7005440641f3967a2dd45ac81f316a510be21785ea8f67003c3dc4793813a424418b87928873092c3d94281813a0c5c21c82809073193c212412da12204b241bc28f1b69093e1278652905f14b44178dd709923752417c4c109863762270ce23105d0efe01a8f7b077d04b627090ed025920d6591825301924412419c4cf1f911ca6324872890630e8c0e9872f064920be13c846a905b16b422591489057333c4218b3490531cbc2d64827814e1e3e3c78c008d3300ec57b412d825a1a62412c0dd0fa9208e51584908f4303741e146f78dee11b23c7cb01041a2f323c3c22f18811dee053877a8efb039c7bc413f916e24e44cc899b0f42265a083cb17027e097a03ec0a700f9025e04b8bf880fb2e941c28b0117ce01cc0834017802e146403e450788c222ba27bc65309ee141a22ec7870ef910ce48e82b8885f11745cb8211166110a66148c41045e2e920dfc1bf098e3c2a1f1c3e30865045e32e842e81cf039c08b42fd85fa10a232dc5130cb5094628d82508d3b072c3c740978806025a348c00300ad07ae14781ea8c53121c314417f868e05fa166c1a90d2107360e682cc86930d2434e442f885e43da40fc81f180920866a1822f17e9207e6a6822f19a520765d58c2507de306240dce6304c920665b78d931a360b9c6d74817802238623e2c47b02e91f0e1f287c30f8a1e1a0abc51702ae3c0a21ec43d0ca51f6e3ed80c8847f08fc185481584be20441098b16901f445c1ea83db0e8609247b044758a2e3c0c85984e102ad11c6238847484a3094485947158e9e053216bc2d710121c54614480d8f560c92404c2910526317a3bac77516f515ae27d856a8feb2ffc0688b6e870b0e1460240c79c4218d406347efa3123884100428d851a0c2a1c6c0131e7d03b6209841101d90cce19987ab0f09044e2e08121022504b6199827a818b40647e9812c805700ac062838c8fd3286c27d8a1c89db13b47cf47df972a0fac5c347dd82de1082100cb231c560802063c3b50766031c8a947d3832e06440b8431b858a0b1c18d8269034116465cf82051a6d10ae048842a818b03142c8465b8c5a1614507456b8cb615ac2f345878b0e3d5a18dc1a106360a023cbc40f0799181e3038a348f07234451783bd14291d163a281fc87cb1e0c1f287968f8b084c3ba47c396f61e0c109877c8f5f10d41bc47a9943e25342328a188f3b03445db47998b020f623c3cdf10f0d13be4bc8995126a13bc476479799b2338a3c3cdc907ce375a3c1ccfb19da33723becdf71ba20fac6f44775a2c22ddc1f38b7e8ed724644c5807311910c865c9911706420c7c2c2908e872b) (q (ReplayFast.packedGroup 6 0x1d5a0a9c06304aa06dc0cb81e502a6465c06d41e581ce018c12a85ad05c208b4045916e82a707647ff8e6b0d4a1dcc8cc8277105e0a1414d85010391039e05d80e701ca018c12a815302e6261a0a9ce6b004a1a944b189871062446c2c540bb8022008483980ba825b004401090730b29039e5e480e701ca09540db833102a6039c10e8331036e09540728e53025a079418083070b6907967bc845f04aa00144b981e512ea25b44b0896b0cae3b5422086bb1e9225c2096c285025a3f641af412d800a04b405e82510a3e1e1432982c7061904b6140812c83cb14ac4ba41538fa6211a073c5ad00c7006c0f28063093a054c0738331000a15744b48995103e16644c54153800a12747b4806303ca054c00d801504aa05cc76c829b09b2009427084ac80c7079477a81e500c638b407380d702a609540db800506621d947b4855d0a363b8c18d835f22b611041c68c371361018e0f28709036e036c002849d1ed2018c8a481b701b6001424e8f6900c61d940a982550662073c76c8fff09b20c1c18087d50bb2394c2138411020e287c3f489d11342085c50e421f834a3dfc87a8771043e1a6c4ce449d9dea07920a9c1fb03b2039c24e847b0111039e7498255000a0cc407386f506020c1c00d81b7073a054c2d28f831e3a2e6c2208fbf07b6001425a85b589de262a25acc370fd245920a9c39d0036005412a81b70662036c3528025009e12d43e58153229212b64b18ef50b15039e0728e9300920c0400a81b7066216d42d2907301ce12b22dac255036e0cc435287cb2291167617f8f668b1726544bf89890b8a24d225cc8f3122e248c46f85c51211127608590b4888714941e0870509390dc602a837081e3110c3778011002603c2253c17b1055120625c8480863b3ffc18e406380c61c4a13bc05f094d00f61ab803c82a7054c13b401b800a006a19acab90ec103be19a880e818b03bc06245138c4a0eda05cc5370171120e89e87de890312ac240446d89aa1f82204c09b04510f9e1de8657131216d422d898e869311e47bc801b10150cde40e833718be0fa460f433787ce10045d442d787ce2c62158cc2f056230cc1f48cf285630f9c2008c2c84fb39ec236900e8037006c7b9406980d23a1a0e5c25520e9043e0f08c928037006c649851280370d24716851320e6403c12a81e109060cdc06c85a5021e006c77a84091d25043e0e5810f05620c5c256401ba00e135c3b285410ed2144c1218255048e030419b84830692148c0dc8e9308be036c23781e120e60e340cf82d70572403c38b801b1876176c13e401b83c210dc0cf87e705ae0ae400d82ed1ae1144e28b90b3045241cc64544839d8206c428b854108f639f2236c01121b5055e7ca91790afe091c0ab440999420b5c4d64017802e1e220fdc1e5010e07ec4c3854103ca398c2368ec1081111b60fd85411f860cc442d846d09b23b64743848306021eca236c1fb03ca0984121856283f7079419881bb1cc6095c2b6808703f6022c4b3851305c613642b141fb83ca021c4c381fb081339d43c741fb9cc6394c0f28087130e15b4198885b1ef205a40dd903f1dc227fc0fd900d229107ee3e98431020d07960db8005066215043138fc3216a09540f2846d1e9a02f420441e5800a095485a860506021d5c0f281fb1a3911b6236833109b214fc4b3858b1c5a076c8bd8b7116021d5c89b8e748b1742d412a8ed901160c1c180875703ca3472236c46d010e158e8bd861c88db3f0c85a825522ca1d5c2b1830503f611b22b1c1e5060a1d5a28dc5110ac5105e41483a282e706dc198901f1c5a46648398e6b094205ca171c0dd1d6e090c720844b004e02741648416803f0b8c00f45138ade1e042484371812600bc068837120ed01ee21a807a89ff034483f41bf89d206fa27ec0d1031112062e7858a870f38cc0e6888086e33874331805507560e1c1b842d383360b4c3e0406596460324032883488e7095c3a2443f84ca009c2ab8252871b10c41ed80d907190ed61d9825107690fde55484fc8543133c2cf427d986e0f14408825f126602a46be4129800604a20e4c00309fe121409483f7068e1b8c13e82a1046635146828d4d1a7207042ba81c884fb2fdc6028c0117ce09f45ed43f789fe243c24243df87520f0218dc58306350f1e68f823517990d2626a8ffb1dea401a102c5150a350726262890f08060d2437485270cd106767108345004d064e16b89b8830715a4400414b829611cc7bc408b8c92022c36941818ae616720b4c62f087e3e9c7ce85111f7e1354289834e822300540b481110a6a18bc29787d6822305a40888fa70926064c7238005090227fc1918f93030613542f6818083071a8c1ec83f6822300147238493031a068c729845f0a46072408885f30bf23e4c16c8e7507be232450f8a17129a279c4e88edb0cb23c6c35a86d903061b142db8f71040a262a088cf9d1f4e005426a819d0221060600a857d088a0f1a0b4ca250926064c00a81690a6a14bc316856d078505a67298e47000a39d424981a308be06045188921143a27b44a98edb01fe05a20c0c45f129224544ff818113c5107639c841c8a27144c301464185360b0c3b3459b852a18f22aec4d51a82435c3c887d08a37135c1cc853e8a33034426944f980aa419a278c0d11091107e7358184877f107c1df40698022) (ReplayFast.packedGroup 6 0x2dd45b484030fd100ce0e382a705520a6c02084d900b238b40348e6b1d0e003c016806300ae0a140b08b71167a07042748ea502ba2dd45b48b0116a6100c73a8575073600ca02bc0030a460a1401380ad012e13841ca84f503ee0ca402b8b74815b009c06e86490b6203242ea8b7514b22da45808b530d222daa04bc26516e215b475280dd0a462a8c3c0865b07362c5c0658097167a0704274803396ea2da45a4803316da09dc287817e812f000c2bd8b7514b2015e5b48b0116a6015c5b5406796ea2da436f8b5280b3016426c82a700ce025c3e980691d0e003c0da8ec102e2150c7d38511033216c40fd843e812f0a9c3e2805880cf016403682a70049016602c84d900d2019c743800f012e432c03680dd03ca0f242d8878b1d25025e26c8e6b00ce016429f8515038e0a6c034829f00820aa40e7826104ca388418383010439019e02c800522f501667358069012e09e411c80050a7214c426c852300820a6c15481cf038e15b406e858100b2019c8c0864f078612040f3804d02a6046c0cd84230bf6277419582530972033c09a88c70c5222e2033c1c7054e0aa414d852309b239ac11c8531000a01a404b82790a7203742b6858100b2019c2558e87001e01040e78437060e0c0c2f7878503fe0ca402684f70bf62774067835c80cf1f5c20e81ae80b308e42b680971cd603742c0806904f200142558e8700260044007806d09b2010414d82a9054e073c1be837b0902056c02c895d00ce04fa02cc0dd000a14e400180310a460a1483c8107004e01641838343009a054c0d089dd065602b41d880cf0742234446788a508be195410f4107800a3884342839b05760cec3bd804c812f39ac11c8005012e182c034806d05520a9c08384f506ea032439e833d0559041e0e384d9094a28f41dc839b0322124204bc09704720014735806d05520a9c08382ad92ba04fe464894d104e262a083c097053639ac743800f0472001415683790e86182c0e384d9094a14e429182a9054e1fb43d7830f1ef211bc08384ef027d041e03681070f1e034446442ad812e08e40e384d9094a39ac14d82a9054e148c30582ad070210dc0d7ca25066a364204bc2390c163a1c00782a91f6e16c427a8aa302c21cf405c80970efe0c3a04bce6b0472136430584f5053601a47db8e87001e16c455185fb038e1294009801100820aa415381cf063e079c04b41618602095c1a940978a46001429c806d06ba0e1404b85590fea11345c9894d13b6058419580ce812f000c29c852308be0e6c19e873d01720ca40d780a717ea2f9c38d8096835f250c4aa81af0c450d7616c88ab11a20cec22f84bf11860cf6183843686771134464431f87b61d5455141e79cd608e40028e87001e16c4034852300820a6c15481cf084a079c0ca8353063e013412b81530652051406788c901fe229213bc833208908e611c806d00c7018c1274239838e0a6c735806909b20a7c02082a9039e0984132830706021a1410ec52305b2054c195804d028a033c45288cd1166233c45f88c7027217042a4856a819f000c03680a7034e0e145fa8be704721a0c35b80cf0266062a026d185115501061538c5b043a0c1c0f082a7162a0a9c5d282a9054e317c261821d008201a426c830703c20c0c2ed82771d0e003c0268027047618ec19d82650aca1aac627833d08fa3cd41fb433d89c6139c0ff837b18710cee06e80050bc60f240ff85b11f860f2c7b44277805e010413b8041043a0c1c18185db05520a9c62f829b1d0e01a4013868500220a141c8839b1886313c5e08c5884ef0e641b54041854e010210ec2a7043a01060208c5c80c70d0c7288062849f324c013421d854e039c58a821d02ba0a9c743804d00d22e946208c4f18b6024426280d10abd087615380e709b23a1c02680690552317c10e824f060209dc58a8ba518b6147413980d1066313ec466429f9d563da427042779d0e00b42b2825706a62c54128cba518b613f461a424f84ca159458a8ba5189e316c068833a843b00142f181e50792009c1248c8a83cb0d0c72880ba82a7460c46040e7854e01040228e8718b9036e264859f1d7e39ca05fce6b189d02f633788b108c6236a020c2a718b60a9c1548c5f1cd6313c2648ba500760d7415382850552317c05e829b188607142ba80bf162a01f461a84e91cd6313c1a384c90a461b8c374869f0e8e142c29382a118a60fac397919718aa3d4c3bc8040817f01f461a84e91cd6313c01a820d017e14ac3d340bf806a02fc39040bd854e02f205fc3470992149482386e30dd21a7c3a3839e817b148c24240bb81ce018c00a8255036e0cc405d80bd017e452406d85ac825324f447c80ff1361036e002812d0896147c12740bfa0e616b420b822909420da205ec255066206dc03180bb02520c041a9829b050a3ffc735882f03b20e8c0b9872f01b6072405f80bd03a61752094ce6b03b6383c2508011044502ee05d8129000a45c45024129800a02ec35f806304aa3ffc3188fe9100a28142b4829e817702ec0db825502a60874198822d03b23ffc73581e501ce018c09487eb05860d4a116cd3123310876073806304aa06dc19885ad04520b8428f8929095212c419e8653058e394c8a485ef0bb21064243421785921f2a0f2c06304aa06dc00283310b7e1a542ea849f0a3e16b40ed8db3060e)))) (q (q (ReplayFast.packedGroup 6 0x6641508e97082211140b3412d8076397a060c53b224102c649182f913dd01a68588c5e80cb262c16a8339001a009c03282f912310196060806500d202c40d689188163001488886db0e9a24640588a0b0a9227fc77a8289143e1fa429591248163444436c868b0372285c198836f1db901960028a1b1ea60db40dc85611cca197c0d48065025a39ec29089190f9e1b643458719222602c44a690c7207e0e4a058c1ad03723dcc248842708be02c450b89b11dd23b744e8806d223e07c20d4c5611cca001419c82890fd20cb40d681a911c63b0449890290ffe01b436c86af125e086c10c81cf03a2078c47e833501910cb600282890fd20ea41968a1c866b006c73d87e5061e137a196c0cd065a0cc62138f72865b197c19f86db0e9a1b643ae85e70c8616ec2de91250a522194431844285ab279c12a89a080e30b5484f80708657202c31b42d79cd2317c16b8b1a865342d4333422d807a080a086c1fb100d00f604381e1021a095405d907301863ca41d483011f0600b401e410d83c2021c12a80bb20e6030c794806307521dcc01ec10d0dee16b48ad9165019a330c1e0803d098a2aca06ec0dd0459085e06e8216863f0374861431b81ba208a09ec0dd0279026e06e809a862b037423a416981ba05a2140c0dd05010b0606e831a856f0374421416f81ba05ba159c0dd0f250ab606e84f28553037421c42a781ba10f2076c0dd01d90a8606e8798853f03743ee429b81ba1e5a13cc0dd0a2509de06e83cc84eb0374216427381ba0eda00cc0dd003109be06e872884a30374588423d81ba1eb211cc0dd0ea1088606e8430843f0374266421d81ba140a102c0dd09b907ae06e87e283cf03743c841dd81ba1e120e5c0dd1bf9072606e8aa2838b03741a741af81ba28ca0d0c0dd0e59066e06e8a2a833303742c0418981ba45e20bfc0dd0b0505c606e8d3082cf0374329416181ba0682086c0dd008607841a180150219057e06e879a82b703743db41579192029c4a6401f824a28144f189cf003e24520a9c0dd082505165258a4f13f21c3c4af4141a02a00b41a2413f835a1c8a095c1a91219046e0ae811b124e1ff447d411b81fa03fc4de410981ba1572083c2b7005a0aca073cf53004d031e7a9872f076902fe07380bf013b027462e80c7174a08cc620807d01cf02747f840c798b62e9404e8c5d0ad230d42748107018e2c5438f820b188a039c3b94107986a027462e8c2901e2316a063c0c71852027462e8ba50466310403e8c3518b6027462e84cb0e661b9433286e31c1a031c614820d09d208847f38e79188a0aec2ed802d061903c62b4812a818f027462e8235174902760638ba5013a2c547168c2900361e1a063c09d010e2c5204ecba518b6005404e8c2909b203c462784c501a221e437186ed0d8219d474380cb1db2003c6228285042a18e483084f9186a00246288e0709ea0aec063851508d615c413a826f1885031e27a80c706f503c604e8e6b185102760e78429013a317c0688c5b01e2135c109810718a60dc462881091ff60d248034109805e15941c18250820f006c1cc88b4813b034462d80f109ae084c26381cf005e10a404e8c5120d20dc42b2820518a5027606e8c5b013a30d438e85650e52401c0ab854b0d39027628b80151c8213d43a9809d08d61eac2d740f198b6084c26381cf189e034428c9061186a10a402a838318a1037e6028ff519a5036e06e8408819f2034053851d066209ca065c02d1db102d6310893a815b0d2c0498ff8812b101c04a4097872e03c204acfad1f1d019e2078fca80c718d43804061805a077a028c0530af217740284057805a1dca028ce83041a1512020c003099215d401882771c5e44e430d86190dc61bb4372868700a100de201803f068e15d406f80db1ce618f4084861b0c321b8c37481a502be1b043a386fb029e3e240908f050b821b3436886cb0d8a062c39d82c1011a14240f54033a1a215ba016c29b05b20a140208033012e00dc01682a90a5a018402b8b531ac200fc2b480671a1a01f469c823317cd015e48786e90e8e1bb434386e30dca000c2018575054218647c486550d821bec2e0868302421b7c0d2814f028a0d1c0288b711f5202b40a083150d12018c7d940518dbe1a0c0d286c1029e051437d857501be0714201803f068e1d7c05683150a1a1a7c028805709ca059a028c051012a1982056c5c1065a048406f81c5007e0d1c36686d10d961b143ae818b0e76272c84a80b509ca159c284823d0a9d018601682a9006e14b4020890f0dd21d1c37186c1012e100c01f8357068e00cc14d82a7050a2b046b18abf16e61fc406f86df0aea053c7c481a502660a8432a8061028a3dfc77390f50ede0e3c028818a806f39ac0208bf51b2a00b46cb803316d200dc04b856901a2062468b823300fa350a04bc2a91cd636641548041005a02b46da8031012d02b6154803316e9025e6db856900ce348403e8d4d04663012034c0051435019e10687a680c713947c0406182c600dc5fa8c0518060d845f340599b5e058c6004037806e00c401f8b0280af1a6c3b19094806701140ee84a1005a0aa4735882f0ce23ad414d82a7050a021403081e1010e072c0e4402d80b2010414d82a91c5a39ac0338e6b038e0a9c154829b0082136402c8e2d00d23a1c0078063005a015c183803316e2) (q (ReplayFast.packedGroup 6 0x3e8a015c4910322063c7bc85370a6214e408780150ada00ac21f827d00f617440bb804e80f701ec015856d1ef2009c2488191021e10fc13e823b03c2122c0658b9b0a6e14c429c8015061e0c242ed87bf05da17c419982850c2609dc27180e90eea0f94346845c80f712440c8810f1ef200ac21f827d0ada063c24585370a6214e400a83991c221b1c768800f009e0c3c3d7814b0665013e2e882ad0f4900ae2b6848b0a6e14e401580478be2087a015c48b0ada022c0af8f7903c2032c5cd810f008e00ac04483a1050a02f40278585089e3a5a027c7c307ca3e8c410402b808e122c2b6808b02be12440c68f7903c2032c298810f00f600ac027918b04f2113405ec76b0c39013e7038355024d00ae0658f7903c2011c02780bd231201ac01540bd821e011c2b6848b0116192403d81af089a1dac7bc8491031e109c0658b9b0a6e14c400a82d9025220e4092891904d6279a03dc3a1008f15b40af8f790922063c0f080cb173614dc29c8565021e0e6452f8e110af6004c094830f00f609cc13d80bd0ed61ea402340bd85ae0cdc06880bd056104a65a082dd025202fa045c16703ba022c12b821885630ac416b8337045e03446ab883d1aa109e613c844f2041043e00e810f004d0c5630b833c85e3170c275840c85db10d424542e3931222cc1de899085bb0d7c2b6817f1fc90b2e3228c0485330bbc2cc81011eb61b6436182990dba1a4c2338373046a4292164c14702910b0e083830c84230c9432585ea841f1624108820f16190ace26a846d0a79044e17581128557164439b42918eca39642a042759192286c1de8a0a8033006423942178b16258a0f4d04d0bd23b4a0b7c48302dd068614780be833302fc0cbc8371ac100ae2aa802a82f3065410b415f8a2e0b8a095c1a5025503660cb80d8829b44cc0bc4047808e0f42076c0ed02bd03660c682b280bf15b40cc83db04ea09ca00fc2ab0586099474982c304ca0364804804700be454480585a5004e08ec0f08e2d0522007c2a08f6908de3a4403281a105721ddc0a640d98586099406b80d90036009c11d81e105220f2428284910e7e007c02d85410eca10dc237888100ca07a438a42c38586398a12fc5310a6e11bc30a87a2829b053412f881110120bb202dc05b1d010a4614884d51f1645b4043800521ae074413742c383c20afe00e808684df1d942a08f690eb10746317876504de0742148c62f1d26021a13ac44508220722134c01d1cc505268268f190291099e760810b8112042c4a441eb82ea25220f3cb01164e08d45b941e59ade0fe4622409d852202720dbc01f1d2505be5bc826916fd052e2e486ce82630fcc098411b803a0782085c11b017d039650f89e7129a1c3c50c40bb8f9a08343888a19129a0dfc50f40498b9a12f2020c28f008100e632c83890ff5007600e802d0ee6079200ec01d04aa02ec39780c30d6641cc0f2401d83ca00f40f280bb0b5a012400a800501ca00e413784d5003a0c340f38108803b030c00e85e31ca60ee40b381eb04e900e60f288ed009225e409080e522ca1694036800505b200e400e81071ca6052c4c9880d04ce109c0d282be807325a409e803906bd01260f283010176030c12a90730b4a01242d68063029608b409e4049860200540db804907ae042c23b816e827b25a484280be8137112c12180272016082416482cb05860d0c04d813d125108b6716822c8453387c1014171857205c20c9c4330b6505c62f085f90325021604382f1008e384425090cd1f1639ac2d680d9010a40248398171045608a418b8255020e078416e825885e3067c0238b9b06cd0b56022900881ef022407b83148337333c64f8cc5198e0b5459341439cc614e4132801f88f2050c00f90b51a49050e0a1819b1ee600141a2860e8287007c85a862f0a0a050c17842f7841a1ef200fc4790c5e007c2fc8ec1069239d417b8a0686933dcc00fcbe9084e18bc00f918d1d8239d485a847102f1007e00f8436868f1f6c1218684803f3e4c731862f08e2463423c80150bf214143bb8609084e09dc4ff8b55003d0d162e682390eed0cf62d990a918bd0cee01784c109e10cc64a082db811202fa13dd11508ad049e1618126837f03cc85d403984f6161c13f400b85b606fc0058f2d06c6187c7c98b8d183a329c118400b9dc2355416d81bf07160cc41b18df31bde002c7968b8c80170dac678821306d633c42688c1d007231f42008163052e1bfc71486a7001619e419ac0d101550cc616d81bf06c637aa16dc40f05b508c606888c4837f0dac1c5836506ce0d8c6aa8f2d1bf6127c007837d081e08c419a81be84632efc5968cef01a215a45028005118906fe1988569046a307c5d48297037e2f54118838317c10cd61988213046a2c22198c23518350cb6317848a817b19bc05e84670a0d0c761ce8f4e80ff0114280807e8637006c7188e4085ab38541d584550de50a262cc8c5e841b083414488de8553394c0dd85ef06350a8600a85f50c121e7a14fc991132a22cc1f38934851303fc08188f8841b03fc080893c812b139c04a4051841a014202ec4eb1841016e02d805d053d071e0e38169063900ae00a802a84eb105413a4037802a1292006c23b001a12ca001c003006d086e00186968317000c0c541e78976079a10cc2a9061d07c63ad823c83a318bc0e281c28353) (ReplayFast.packedGroup 6 0x3d4c24881a3003206141d0817b03c60014054894b0f92250c45588df126a0134059865905f217fc7788b5b168e3b7c262811d023e10aa054c491034601ac0138f530032001429180cf13022794461890b015202cc2fb8073039e19f406a40cf8922068c0358019000a159406780a90a3a03f2054c0a9085e119c0ab40cf80d600640c2856d0a6214dc00a85650a463f84743800f02b617ec77f80bf02c603f203dc0190172007c0c280fb004e09242b680e70a7203bc22f80050a46122423780e501da01ec06980cf01523f8474e40fb8032398a077cb9b01cd034e45588c311a21c2c46540cf81a6029c09240b98032398c073856d0a6e297c735802f02fe182c0358539073a456c2988027017203bc2c68f0103863b5c00880130f7e052c8918e410bca17ec00284910346033a077ce6b00320ae407740e780d6006473180e700d603ec0028e7502121c6c4fe41099dc2006403580fb000a39d42b283911c6203f65fb8c0117d22c045fa8215006a1c9a07dc0fb002a39fc0b48ec11f4e06d481f8ee1003227fc07e816d1d2e072c3dc903f0032398c035856d03e210dc335874e81fb03ec00f8019000a3b0477089ff002a39fc0b48f9d1f4e40fc0da80fd037e0f5488b815308220b4a07ecb1704620f1207dcee10032042205ec66b086d01ae00c806b231204440c284d714be02f407e841f0572064c1688376817b03a400f8ed900d600648c48451030a43343ec800f00261f1c017406b81d2007c2aa80e9003203ec27a806b164607f47038351070641e405e838709b208dc20240fb80320614770839901f503f60748015003214d429c852f001603f42aa8111030a01ac3d8815a8223007c07440fd81d214e4005801901fa042600f818481fb03a429a87950f62072207dc49b03220672079c0f301ef0c742a040f380e23b82017c019005e0ad4077cee100322e6c0428209027903a600280190645033e00c80cf0a9a3114072895501fe248a067c0190a4612bc4c0842f0ce611842338946805f00bc00c82af0ada06247ef85391dc100be00c82af1dc201c416f4001842a03440178163026e000419a40cb9a4a012411b40c385ee02fa05ec1f70aae102c76481f109aa073205dc6331c8102de1a182a7048a0c0414040ad84b61b643ae847e80070a3c00140a9841e114a052c1010511011e0528a57129a246416d80fd1361008e0528023066224b2011c92d00461ed44fc8e531322008c46b80730152293402382e9015a293c32a80a512be069c21387e90231011e01189d90f6a011a056c0230f6a27e484f89fe8153008c3da8a5713f102965cd89fe811727e43da8023804627fa034c0c303720c7c0218ca680bf02243e68c44804709a4011404f85fe2642011c05f0362008c027405f809e24b44fc81ad00ca08ec4af8ef5149e3b6c36a86c91ede278402f872f08de3b4202fc04f00ca257c77a8a4f13f224b40d68edb0daa1b247b78b9313c1013e8638ef51496257c0a389f900ca24b40d6832f1126293c0a28edb03d2119405486dd0daa2d4434986b90466059476a80fb015a047c05b818a808f0f4c4fc402b810600660158019021e09b4087802b1d8239d4023810f003200ac13185f1086a3b847608627010e032c13281bb060e0c1435882a901120f541e28261049a092c3b580a5037a05aa023c10f003209940158ec1021e00647e18627010e032c00a81bb1ef2394c35881691f260984023804f0112108418081ff1cea06f44c3404f810e013c1e288150b2d013e07791170585011e043876b0fd2163c586402b803200540158f69008e087408440478032043c1328f79003200ac2a0804f0bde209426b8497021e021c0658291073611ec1328307011209847108046809f00640878262805700ac00c8fd080570064087826500321504087852317360a7c08780190a823de45cd846f00560c041cd8f69010e032c1308e21009e10840ff81bd1eaa1e0c06781570b260aaa027c0190a822e6c7bc846f021e0e74015839b010e032c13081071c42445c023c0e904e900ae04480bb00d1006600c81fb0056011c00f815f019600640878562808f00ac00c80cb091604440af8cac8057032c0158019021e07842458e4702220bec2cb8bfc80570064065801f0aed006608785391736032c015846f0032011c0f0914900f5011e729801f0032032c5cd810f008e262c0ab81bc808f14e429b802b1ca606ec2b68047003e095c237839d01962e6c298810f009e3d3475b9019044203a2027c5390a6e00ac729856d008e007c00c846f073a032c5cd810f009e0a6c0748089060e0c048a484ee809f394c00f8257003200ac1cd80cb173614dc29c8a3d009e06541089149042d013e29c85370056394c2b680470032032c5cd8531021e0054027808903520c1c224404f8ada394c00f846f073a2e6c29c801501d217f4190911700be1bc412f810701e603da00cc0cb0a62043c0278e530376095c00f817901b602f45cd802b009e095c09381bb0a6205e406d8e53003e0e7423780cb0a6e14e4087856d0116006430683211fb603a2093c42101120f4c0fc4125928625545a8894e80f701ec49a40e9902a0fb2072c15701c901ee4c78981132a1474387404f8a722e6c015839d073607842bd80cb021e057c05e861d22ca066c02682131042260447689950532))) (q (q (ReplayFast.packedGroup 6 0x148c0178ccc804b0004665802519a60fec0428b2702722462012c38b1e02004c501817d01f200046658085164e117c0204017802e009405f4017998a001c00b8ccd0002332c29184db19a600be31b8130804b2edc6628007002e33340008ccb01f20fd40b181751299005e0428b27012e331c5db879d0305002666980070002332c0428b27017e05c40288ebb191a392c6574001976e02145938009002e33441ce84d714be000200bc007010a2c9c19d8c8d0ad21e740048017072e331c400857b1989005e0048523074a001c0428b27067632340bd8cf68013002c0428ee1164e1e740038cc519a215a44008813198d00062e58175017e333400c8cb3026e238c02680bf07fe0fd41f484011986332c6648cd3005e135c00080f500ce005c00d80f6800302fc5db806d193e16b400083ff07d210046618cc919a600bc1cc80f500ce066a000c0bf003232cc02680910012330c000802501e5002605f8cb3026e01b40038209098a090400480788083172c0ba80bf199a0fd409c88e2807f079c003904704661b8c3318235193e0e0c6628feb07523894392403583ce08cc11a8c9f07060d5c0039047046a331437186631fd60ea4119809f193d001e01a80851b2a001c667803f008200646b8809d1f46459418d822c8083001c040403f800e0204003809a806b009401a803f1b6603cc6ca8007003208246b88ccf180208bc6a48fa30086027201fc007224d00d6003804d0101001e735803f1b6638b45b884d9009a365401a8d711fc23b6404180bf18020a1409b80d1000e0efc6da83ff1b5e071c0a190d703a100fe0128523007e300402082331a923b2403f4041804a099401a8e62807f365401a8d7104ba352403e8b710996347410384ff180100d60ec80351ffe36d201ac00700c23652003c0bf00a600fc0038da506ae100c2c68035052a065c6b88019008100d65b884cf00aa35c401a813700121a3c6004055807e2dc42018025180200b406888bc807f38bc37686a9099e00fc667829701a6075a029c0531ae2006402b808080a7014c16c80bf010a3654201858d004a333c0b8801f1b66033c4224053810a365405f80071b4a38b43408d6108060d5c020c04101f20e9c02c81ea808327fc39a83a2800f001c5b8804100ae35c2020c041000e2dc40428d951c5e1ba43a386e31c1a00fc02283ef01c215cc01282950b3611640c082eb05aa34743dd8d871b39010601284cf099236546d9803b809a03ca003ce6b1b2a00c41f780e1069a38bc3718e0d006a35c400c802d1b6600ec09c813502663004003807300de01041c78d611a92190479081db1a3a383c11d84a30026191c0f640079ae200646d9802d1c5e1b8c38683cf0dda19ec3438e0d004a2aec02986e1046602ac6b08d49000e023c049808d0c8202bc6d0821b1a3a1cbc38c823b05e207d2029c15d0e2100ee0708d95006a35c471786e30dda19d4343803107de0d342c6863d020a065c3208d1d0382014c33080750146300201ac1370b35009601280350176020201ace6b004b009401a8b71023635c47318806806b009401a8019021a35c201acdb3224e00946ca89151802132c03680cd157608cc6a4807d1a3a41fc1038d71005a3ffc0ec8e0f03b63c846da80bf0022128412a8247000604e41158077062100966ca80cd00aa347402e803b16e200d402984d3199e00946d98e5f22020eec37182070d8235c40168c01046635240508e7b0e5e0b847ff81d9062609546da80bf0622053c09c80779ac236a418c81dc8077300401d801b1c5a35241178cce807702046d98d95180200ec08d8d7100aa3474022919720e6367472f86e30cc63ff41d481730195017602e8ccf00ee2dc471683a280ef017466780551b2a0e8c012cd1d00a600d403680cd003235c4103907f00ee1254267866d0cea36d470686ed1caa3d2c1ad80bf004a0af410682a31ac1017660083a3045e006c6a4405580aa01745b882d520e630041d18ccf1c82450202ec0551b4201746ca800500da151c6d980190036352428780991a8e061c70e8ccf0dc6136439981db0106133c1d085e303a236d202ec3a9075646246ce4055800a005460080551b66006400d85151ae235241178ccf09b23b6429e90b5018208da02ac52300aa2dc416a84a680ab01b406a8d9516e200d472f86e31c1a198c0668d9d00aa440406c8d1d2292081c8098d711b4200b400e830918020aec119805d1a9208ec39740d98a4630041d1823302f6352206ad1891b2a2dc401a8e5f0dca1c0c06683de81770134079801b22c9026e00c91650136010c667409b8136080a021c04d003603cc6ca8c0101760c6c7d18043009a006c07985171ae200541428287052635846da82a51c02135413787411d82205a05dc04d003603cc6ca8b710a323e8c68e82850175034e10480190101033e0e78d71016208a433f40b9875a243a059c0d9020d02c673180a9800a01343fb4033809a00ca053c139075d01ee0268ec880d707bc5024017865a01ac29980150c5618bc02680191d26098400b84370f421244006818f0afa20e2035c62f09163b044a4862b0b1a013400c842721963f0c11c81c50b72281c0fd84370256278c1c382cf1fa9013607480b901ce109c00c801f01de01ec7318539000a0064026895511a2265449180a701620a2a026c06b004e) (ReplayFast.packedGroup 6 0x6400583070069002e01b803b0c621dfc01b803b0c6e11e48688027002e10d401b803b0c62181c002800b1d820224023801b162d002e01b804100e2135c1b3800b0c6218dc86880110e6200cc1d9802a806f00dc01f848f053a00da020c07106c900de01b8016807f16a47608479021500de2d085a7006e009a014c04d005100ee0268019007100060008cc2801b2654039800c8013002417140398012206a01ac0090fed00c6004876a80570024425401b801245ea00ac0150c01005e004826480270024130400f801222ea006c8d10013043c0074005800a021a003c297017d000e0068b271cd6005c5b98b69000e13040098b53001a2c9c52c800905b23ffc0ec8b75160202fc119800280132da40098b53001a2c9c5ac8009202a3c8c05f868116e900265ac801716e6001c009800d164e002472a81f300fa1caa004c01716e62da400382e5160208cc5a48225167a081c0044013801a2c9c1ac800d164e001c00b8b730ad2006c0158b6905ca2c041198b4900fa2cf40ed8e0f1e4213a400484a10946004400982470ba6082c115827f0bb62d6416282c7016e038a015c01b001a077c593401b801a2c9c00b8b73050a0a8c5ba802d16b2001c2ef801b000e15a405f8b6905ca44e424c85d2802f00645ac80170032013440d401b90760036373800d0036073c0f3401b803600ea006c6e7039e00545b4802b16e60064026851704122d647d18293050e02745ba8b531c021354152857f05663fec00685d680572da400380f1167a148c0e78b01006a00fa013c04d0add009626384c119a1007e04480c2803b0074013801f1cc627aa00fc025145e007c48f40279cfe11ec5024025804a00ac2d48027140a3bd423c832a8057009c4f58ec1123e00744db82ef00bd009e48f8ec1004a007452b89b700be0bcc4c84025945a009c4f5865d004a254400e8023123e08dc84e80ff05fa017c05a8c45144604844ea90a31c66277c3a590010cee012c6b383fd1ae9009e00e8e62804b28b448f804f145a007448f909d1d8228bc6b784371cc627ac0da80230b26247c00e825b035a3f5405686d50dae18fc4ea86b90e921af4097888108c2078c5028a2702a2116c0b08a111c9e09244d1401d8032009c016801d13d60afc180882d1321007648f8025145a00745178ec112a200647848a27022e008a012c01d145e3b044a880191e12289c0a3802308c6247c07f802714ae27ac1668990803b281448f802705b200ac213802508f600744f581ad0cb20cfc36c868b006228b41818e93132227544668073027d00c616c891f0056109c00e89eb035a009c01280230b2600c200ec91f004e008c52b801d060228b4466899113aa19542c981ab00e6044a012c02312a24394012402b923e009c7ba801f004b27ac52b8024804f00ac4a880230032009c7608a2f123e26dc7ec80a50b32076406f4027805625444db891f004e27ac7608a2f035a008c2cc8030804f00e401189b7123e00ac4a8801d119a01047dd8f451d8228bc2cc80270efe0c9c11e899102ce452403985c712ae39ac1ec816e804f0074466909d004e2e52020c023014a010201cc91f007227ac00e80870056254401189b7020202fc7dd8ec10b661be41f881ff132239548a440419d8228ba01cc1ad0b1a00ac4a88031804640fc7608a27145e118401c402b804626dc081815d05b5009e0398990804b28b40118951034a19542c980ff02b201ac513401f835a19641a086dd0d26254400f802308ce429200fc951003e289c0a381490045007e0d6865906720d0436c868b12a228142378155119a034400f8a2d09160bb4213808b144603fc091813a803f25448798022802f0b64007ce63049e001608d8004801315a43d34005800a431c0dc849100b6002417b83291889002606b80090372124c248805b003e45b42d290731dea05541688025004e005c2e6918f10821db40e9800f0229005e00b8204804f41cc735901f232e12842348222804b0b44326850509da21042d185ab074612dc81d4017855e0a0c0e282b8800b0014012801704b1009606b80090372124402d90731e5a0b443b982d5203e011481180dd0946012428280b304a2094c6844017a16a201a002c005036e1502004c017010a0094004848d003e0e9a004c02b004e08ec0049073010a11ec0cf80650062006c716801f03ca0752018c223013e128480f8bdc8057002404282551ca605cc00f8610801308dc0048e530882114405e4025930e00940028a05122a281c2ce86bf216a00aa00bc085000a03341d480250062005c1e08a05122a281c4c387570e0616745f78d790dca04b2018c0250752021406683a7078211ec03487030dca00c411b800905ea095472980630ab610da018cc450172200c1ee9197018d00ae760843b0299009600f8f72802f42d411b4009844e09c42234001810a0004004802b19a1002600480070982136c05f80171992148c0008ccb010a2c9c2b483e3198a0094100802f848616b2012c085164e00c40038001199632348a480a68013001c00b8cc90002332c004802f004a3552004ccd30ae6000466583e1010a2c9c05f800901c2025466240258ad2005c0008085164e0e5c5db879d198e0cec4008c8d0fde331200bc0011996005c01280bf0096355452f80eb09b6128c745841b005e40e4062402f99a6)) (q (ReplayFast.packedGroup 4 0xc2c00782c70519007e01d800f078e323200ec247047e0c640b3401b807600045fa82351b2d00660058035002a006c4c98017800a00ec3f5800f802a398c0078019005e004a007c01501f600540dd814100fa398c7ff8641005a0b2c00681a1001e358c1198d38801f06845f3400d803a00cc7bc801b00160034011801708f6003a00ec3390029003e044801c801b003c00689b90036007c019400d8bb6002c4d6800d1736022417b83151361007e013800b11f226b449e800d003e26c416489b4804f2e6c4d6401f88b626ba00ec02b062a009a00dce631ef20c1c00d847b003d006e00d8036801701c4133803b00e23b0401c800b003a398c0a6401d803a00a201cc6b1002900d6006852b00050036491800d006d00c67318014803b00d40098301068d000e001801c8047000c011400980060022015c0030f9900a6001802a804f000c4e34017800626fa009c0030025005600b8003815200540018e53086e398c0028b9b00e20134013830d007200b40f384ef0061009e0018f7908de398c1a180270aa201ec0268301025e036c2d680611c1e00440144039809a0c34016882c802b00540018b9b003d005601385510aa6005483e80a88007006c4c380b1007a000a01bc005000500ce4d48b9b0112237405f400b806e002c15080388017) (ReplayFast.packedGroup 3 0x4c0018015001e002406480011ca5000e0058035002d00060008015048e091400c8e63068600b47ff81d91c1e00340ed82c1002212840cc8003045613ec0d9813c8003091400c85db0062001c1a18001003610da000c03b010200140f3823b0001006e00782b70619001e01d8081000a079c018823b000e0006142801f20223834350897b05ce0002003c00b047600642ed803b001a0074012801f20221ab437587330036000400385b30042037c11582970942297c05f4007801a00ec00d80010b663d4400380de803b00642ed8023003a10da011c0190bb6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24176 : (runProg 6 (evenMask 217) (s24176,get4 s24176 0) p24176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h36 h38 h40 h70 h76 h84 h86 h88 h94 h100 h104 h106 h112 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s24176 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4314,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,(R (R (R Z5755 u36 36) u38 38) u100 100),Z969,Z969⟩,⟨Z2155,(R (R (R (R Z6989 u30 30) u70 70) u94 94) u116 116),Z2155,Z2155⟩,(R u63 Z3140 63)⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4610 u38 38),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1286,Z6103,Z1286,Z1286⟩,⟨(R Z2399 u106 106),(R Z7164 u116 116),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3412⟩,⟨⟨Z475,(R Z4980 u76 76),Z475,Z475⟩,⟨Z1421,(R (R (R Z6720 u30 30) u70 70) u94 94),Z1421,Z1421⟩,⟨(R Z2671 u36 36),Z7292,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3689⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,Z6851,Z1871,Z1871⟩,⟨(R u113 Z2952 113),(R Z7657 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4426,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1031 22),(R (R Z5774 u36 36) u100 100),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z2238 u111 111),(R Z7029 u70 70),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3199 u30 30)⟩,⟨⟨(R u65 Z239 65),(R Z4733 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1322,Z6255,Z1322,Z1322⟩,⟨(R u113 Z2526 113),Z7192,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3488⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1495 u94 94),Z6749,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2745 113),(R (R Z7352 u30 30) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3726⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z5466 u36 36) u100 100) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1972 u70 70) u104 104),Z6883,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2992,(R (R (R Z7709 u30 30) u94 94) u116 116),Z2992,Z2992⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4494,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1154 u24 24),(R Z5806 u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2319,(R (R Z7071 u30 30) u94 94),Z2319,Z2319⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z334 79),(R (R Z4839 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,(R (R Z6527 u30 30) u94 94),Z1366,Z1366⟩,⟨(R u49 Z2542 49),Z7236,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3553⟩,⟨⟨Z590,Z5112,Z590,Z590⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6776 u116 116),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2803 u86 86),Z7432,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3799⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5567 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R Z6912 u70 70),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨(R u63 Z3025 63),Z7744,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4560 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6011,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2354,Z7128,Z2354,Z2354⟩,Z3317⟩,⟨⟨(R u1 Z415 1),(R (R Z4912 u38 38) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1399,Z6623,Z1399,Z1399⟩,⟨(R Z2593 u116 116),Z7255,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3620⟩,⟨⟨Z678,(R Z5208 u84 84),Z678,Z678⟩,⟨(R Z1737 u38 38),Z6824,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u127 Z2852 127),(R (R (R Z7585 u30 30) u94 94) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3863⟩,⟨⟨(R Z915 u86 86),(R Z5690 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2139,(R Z6940 u70 70),Z2139,Z2139⟩,⟨Z3087,Z7807,Z3087,Z3087⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4332 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z978,(R (R (R Z5760 u36 36) u38 38) u100 100),Z978,Z978⟩,⟨Z2204,(R Z6996 u70 70),Z2204,Z2204⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4628,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1292,(R Z6159 u116 116),Z1292,Z1292⟩,⟨(R u112 Z2493 112),Z7173,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3432⟩,⟨⟨Z484,(R (R (R Z4992 u36 36) u76 76) u100 100),Z484,Z484⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z6725 u70 70),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2701 49),(R Z7304 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3694⟩,⟨⟨(R u15 Z738 15),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1899,Z6870,Z1899,Z1899⟩,⟨(R u113 Z2958 113),(R Z7679 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4444 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),(R (R Z5781 u36 36) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2245,(R (R Z7042 u30 30) u94 94),Z2245,Z2245⟩,(R Z3203 u30 30)⟩,⟨⟨(R u22 Z264 22),Z4754,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1329,Z6343,Z1329,Z1329⟩,⟨(R u113 Z2530 113),(R Z7199 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3496⟩,⟨⟨(R u79 Z551 79),(R (R Z5023 u38 38) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6755,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u22 Z2766 22),Z7361,(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3735⟩,⟨⟨(R u15 Z761 15),(R Z5533 u38 38),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,(R Z6895 u70 70),Z1977,Z1977⟩,⟨Z3004,(R (R (R Z7724 u30 30) u94 94) u116 116),Z3004,Z3004⟩,(R (R Z4088 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4514 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1161 88),(R Z5838 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2329,Z7112,Z2329,Z2329⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,Z6547,Z1375,Z1375⟩,⟨(R u49 Z2546 49),(R (R Z7242 u30 30) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3589⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5148 u36 36) u38 38) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6782 u30 30) u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2814 63),(R (R (R Z7441 u30 30) u94 94) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5598 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2084,(R Z6917 u70 70),Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R Z7756 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4149 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4568 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1236,(R Z6035 u70 70),Z1236,Z1236⟩,⟨(R (R Z2369 u38 38) u48 48),Z7133,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3324⟩,⟨⟨(R u65 Z440 65),(R (R Z4924 u76 76) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,Z6669,Z1403,Z1403⟩,⟨(R u49 Z2598 49),(R Z7269 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3637⟩,⟨⟨(R Z696 u30 30),(R (R (R Z5225 u36 36) u84 84) u100 100),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6829 u30 30) u94 94),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u40 Z2871 40),(R (R Z7634 u30 30) u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3873⟩,⟨⟨Z926,(R (R Z5712 u36 36) u100 100),Z926,Z926⟩,⟨Z2143,(R (R (R Z6971 u30 30) u70 70) u94 94),Z2143,Z2143⟩,⟨Z3097,(R Z7837 u116 116),Z3097,Z3097⟩,(R Z4206 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4344 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z985,(R (R Z5765 u36 36) u100 100),Z985,Z985⟩,⟨Z2218,(R (R Z7006 u70 70) u116 116),Z2218,Z2218⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z200 1),(R Z4656 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1302,Z6199,Z1302,Z1302⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),Z7179,(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,Z3452⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5010 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6731,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2727 113),Z7338,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3701⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1920,(R Z6875 u116 116),Z1920,Z1920⟩,⟨Z2976,(R (R Z7692 u30 30) u94 94),Z2976,Z2976⟩,(R Z4016 u38 38)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4466,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1083 22),(R (R Z5788 u36 36) u100 100),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R Z2263 u36 36) u48 48),Z7051,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,(R (R Z3225 u94 94) u128 128)⟩,⟨⟨(R u15 Z308 15),Z4767,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1336 u94 94),(R (R Z6499 u30 30) u94 94),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2534 113),Z7225,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3515⟩,⟨⟨(R Z562 u76 76),(R (R Z5041 u76 76) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6760,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2782,Z7387,Z2782,Z2782⟩,Z3747⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5544 u36 36) u100 100) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2016,(R Z6902 u70 70),Z2016,Z2016⟩,⟨Z3013,(R (R Z7729 u30 30) u94 94),Z3013,Z3013⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4524,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1171,Z5915,Z1171,Z1171⟩,⟨Z2339,(R (R Z7119 u30 30) u94 94),Z2339,Z2339⟩,(R u127 Z3261 127)⟩,⟨⟨(R u40 Z366 40),(R (R Z4867 u36 36) u100 100),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1389,Z6563,Z1389,Z1389⟩,⟨(R u49 Z2550 49),(R (R Z7246 u30 30) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3595⟩,⟨⟨(R u79 Z648 79),(R (R Z5154 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6791,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2834 127),Z7457,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3832⟩,⟨⟨(R u22 Z875 22),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z2108,(R Z6923 u70 70),Z2108,Z2108⟩,⟨(R u127 Z3057 127),(R Z7763 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4158⟩⟩,⟨⟨⟨Z149,(R (R Z4580 u36 36) u100 100),Z149,Z149⟩,⟨Z1260,(R Z6063 u70 70),Z1260,Z1260⟩,⟨(R u112 Z2377 112),Z7144,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3353⟩,⟨⟨(R u65 Z449 65),(R (R Z4936 u76 76) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1407,(R Z6691 u116 116),Z1407,Z1407⟩,⟨(R u113 Z2634 113),Z7281,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3644⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5230 u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1788 u36 36),(R (R (R Z6836 u30 30) u94 94) u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2912,(R (R (R Z7640 u30 30) u94 94) u116 116),Z2912,Z2912⟩,Z3879⟩,⟨⟨Z940,(R Z5717 u38 38),Z940,Z940⟩,⟨Z2147,(R Z6980 u70 70),Z2147,Z2147⟩,⟨Z3113,(R Z7841 u116 116),Z3113,Z3113⟩,(R (R Z4218 u38 38) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4366,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z995 u24 24),(R (R (R Z5769 u36 36) u100 100) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2225,(R Z7023 u70 70),Z2225,Z2225⟩,Z3182⟩,⟨⟨(R u1 Z213 1),Z4676,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1314 u30 30),Z6219,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u49 Z2515 49),(R Z7185 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3462⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1491,Z6742,Z1491,Z1491⟩,⟨(R u113 Z2738 113),(R (R Z7347 u30 30) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3719⟩,⟨⟨(R u79 Z749 79),(R (R Z5296 u84 84) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1956,Z6879,Z1956,Z1956⟩,⟨Z2984,(R (R Z7696 u30 30) u94 94),Z2984,Z2984⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4478 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z5795 u38 38),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2295,Z7059,Z2295,Z2295⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z318 15),(R (R Z4803 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1340 u94 94),(R (R Z6515 u30 30) u94 94),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2538 113),Z7230,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3536⟩,⟨⟨Z580,(R (R Z5066 u84 84) u106 106),Z580,Z580⟩,⟨Z1606,Z6766,Z1606,Z1606⟩,⟨Z2793,(R (R Z7412 u30 30) u94 94),Z2793,Z2793⟩,Z3769⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z5549 u36 36) u100 100),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6907 u70 70),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3018,Z7737,Z3018,Z3018⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4552,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1218 88),(R (R Z5985 u30 30) u94 94),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2344 u111 111),(R (R Z7124 u30 30) u94 94),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u88 Z396 88),(R Z4888 u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1394,Z6607,Z1394,Z1394⟩,⟨(R u113 Z2574 113),Z7251,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3616⟩,⟨⟨(R u79 Z660 79),(R (R Z5158 u38 38) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6818 u30 30) u94 94),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),(R Z7486 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3858⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5635 u106 106),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z2133 u106 106),(R Z6930 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3068,Z7768,Z3068,Z3068⟩,Z4170⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4594 u38 38) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1268,(R Z6083 u70 70),Z1268,Z1268⟩,⟨(R u112 Z2388 112),Z7159,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3378⟩,⟨⟨Z459,(R (R (R Z4969 u36 36) u76 76) u100 100),Z459,Z459⟩,⟨Z1411,(R Z6714 u70 70),Z1411,Z1411⟩,⟨Z2652,(R Z7287 u116 116),Z2652,Z2652⟩,Z3661⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1813 u100 100),Z6843,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2940 113),(R Z7649 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3885⟩,⟨⟨(R Z964 u84 84),(R Z5735 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2151,(R (R (R Z6984 u30 30) u70 70) u94 94),Z2151,Z2151⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7852 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R Z4236 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4318,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z972,(R (R (R Z5756 u36 36) u38 38) u100 100),Z972,Z972⟩,⟨Z2156,(R (R (R Z6990 u30 30) u70 70) u94 94),Z2156,Z2156⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4612 u38 38),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1287,Z6131,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7166,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3417⟩,⟨⟨Z478,(R (R (R Z4981 u36 36) u76 76) u100 100),Z478,Z478⟩,⟨Z1424,(R Z6721 u70 70),Z1424,Z1424⟩,⟨(R Z2672 u36 36),Z7295,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3690⟩,⟨⟨(R u15 Z732 15),(R Z5266 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1892 u38 38),Z6854,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2953 113),Z7662,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4432 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1032 22),(R (R Z5776 u36 36) u100 100),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z2240 u111 111),(R Z7030 u70 70),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3200 u30 30)⟩,⟨⟨Z249,(R Z4737 u76 76),Z249,Z249⟩,⟨Z1323,Z6287,Z1323,Z1323⟩,⟨(R u113 Z2527 113),Z7193,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3489⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1496 u94 94),Z6751,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2753,Z7354,Z2753,Z2753⟩,Z3727⟩,⟨⟨Z758,(R (R Z5470 u36 36) u100 100),Z758,Z758⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z6884 u70 70),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2995,(R (R Z7710 u30 30) u94 94),Z2995,Z2995⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1156 88),(R Z5817 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2326,(R (R Z7096 u30 30) u94 94),Z2326,Z2326⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z4849 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R (R Z6531 u30 30) u94 94),Z1369,Z1369⟩,⟨(R u49 Z2543 49),(R (R Z7238 u30 30) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3566⟩,⟨⟨Z591,(R (R Z5138 u36 36) u100 100),Z591,Z591⟩,⟨(R u88 Z1649 88),Z6777,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2804 u86 86),(R (R Z7434 u30 30) u94 94),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3811⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5569 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z6914 u70 70) u116 116),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u63 Z3035 63),Z7747,(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4561 u36 36) u100 100) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6015,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2355,Z7129,Z2355,Z2355⟩,Z3318⟩,⟨⟨(R u1 Z426 1),(R (R Z4914 u76 76) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,Z6659,Z1400,Z1400⟩,⟨Z2594,Z7256,Z2594,Z2594⟩,Z3632⟩,⟨⟨Z689,(R (R (R Z5212 u36 36) u84 84) u100 100),Z689,Z689⟩,⟨Z1757,Z6825,Z1757,Z1757⟩,⟨Z2855,(R (R Z7586 u30 30) u94 94),Z2855,Z2855⟩,Z3864⟩,⟨⟨Z917,(R (R (R Z5708 u36 36) u38 38) u100 100),Z917,Z917⟩,⟨Z2140,(R Z6941 u70 70),Z2140,Z2140⟩,⟨Z3091,Z7814,Z3091,Z3091⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4334 u38 38),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z979,(R (R (R Z5761 u36 36) u100 100) u106 106),Z979,Z979⟩,⟨Z2212,(R (R Z6998 u70 70) u116 116),Z2212,Z2212⟩,(R u127 Z3162 127)⟩,⟨⟨Z194,Z4632,Z194,Z194⟩,⟨Z1296,Z6163,Z1296,Z1296⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),Z7176,(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,Z3434⟩,⟨⟨Z491,(R (R (R Z5002 u36 36) u76 76) u100 100),Z491,Z491⟩,⟨(R Z1443 u76 76),(R Z6727 u70 70),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2706 49),Z7305,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3696⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1900,(R Z6871 u116 116),Z1900,Z1900⟩,⟨Z2961,(R Z7682 u116 116),Z2961,Z2961⟩,(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4450,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u86 86),(R (R Z5782 u36 36) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2246,Z7043,Z2246,Z2246⟩,Z3208⟩,⟨⟨(R Z269 u38 38),(R (R Z4758 u36 36) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1330,Z6411,Z1330,Z1330⟩,⟨(R u113 Z2531 113),Z7200,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3498⟩,⟨⟨(R u79 Z555 79),(R Z5031 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6756,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u22 Z2768 22),(R Z7367 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3739⟩,⟨⟨(R u15 Z763 15),(R Z5535 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1978 40),(R Z6897 u70 70),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3006,(R (R Z7725 u30 30) u94 94),Z3006,Z3006⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4516 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1162 88),(R Z5844 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2330,(R Z7115 u116 116),Z2330,Z2330⟩,(R u127 Z3254 127)⟩,⟨⟨Z349,(R (R Z4863 u36 36) u100 100),Z349,Z349⟩,⟨Z1376,Z6551,Z1376,Z1376⟩,⟨(R u49 Z2547 49),(R (R Z7243 u30 30) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3591⟩,⟨⟨(R u79 Z645 79),(R (R Z5149 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6783,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2815 63),(R (R Z7442 u30 30) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3828⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5606,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2086,(R Z6920 u70 70),Z2086,Z2086⟩,⟨(R u127 Z3050 127),Z7758,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4570 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1247,(R Z6051 u70 70),Z1247,Z1247⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z7134 u116 116),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3325⟩,⟨⟨(R u65 Z441 65),(R (R Z4926 u76 76) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,Z6675,Z1404,Z1404⟩,⟨(R u49 Z2610 49),Z7270,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3639⟩,⟨⟨(R Z697 u30 30),(R (R Z5226 u38 38) u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1763 u106 106),(R (R Z6830 u30 30) u94 94),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2881 u24 24),(R (R Z7635 u30 30) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3874⟩,⟨⟨Z937,(R (R Z5714 u36 36) u100 100),Z937,Z937⟩,⟨Z2144,(R Z6972 u70 70),Z2144,Z2144⟩,⟨Z3100,Z7838,Z3100,Z3100⟩,(R Z4210 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4350,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,(R (R Z5766 u36 36) u100 100),Z986,Z986⟩,⟨Z2219,(R Z7007 u70 70),Z2219,Z2219⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z201 1),(R Z4661 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1303,Z6203,Z1303,Z1303⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),Z7180,(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩,Z3456⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5011 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1447,Z6735,Z1447,Z1447⟩,⟨(R u113 Z2731 113),(R Z7340 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3703⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1922,Z6876,Z1922,Z1922⟩,⟨Z2977,(R (R Z7693 u30 30) u94 94),Z2977,Z2977⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4468,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1086 22),(R (R Z5789 u38 38) u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z2264 u36 36) u48 48),Z7052,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,(R (R Z3226 u94 94) u128 128)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1337 u94 94),(R (R Z6503 u30 30) u94 94),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2535 113),(R (R Z7227 u30 30) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3528⟩,⟨⟨Z567,(R Z5059 u84 84),Z567,Z567⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6761 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2787,(R Z7389 u116 116),Z2787,Z2787⟩,Z3756⟩,⟨⟨(R u79 Z787 79),(R (R Z5545 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6904 u70 70),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z3014 u106 106),(R (R (R Z7730 u30 30) u94 94) u116 116),(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4534,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,(R Z5955 u70 70),Z1181,Z1181⟩,⟨Z2340,(R (R Z7120 u30 30) u94 94),Z2340,Z2340⟩,(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩,⟨⟨(R u40 Z368 40),(R (R Z4869 u38 38) u106 106),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1390,Z6571,Z1390,Z1390⟩,⟨(R u49 Z2551 49),(R (R Z7247 u30 30) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3613⟩,⟨⟨(R u79 Z656 79),(R (R Z5155 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6807 u30 30) u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2837 127),Z7459,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3847⟩,⟨⟨(R u22 Z876 22),(R (R Z5611 u36 36) u100 100),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z2121,(R Z6924 u70 70),Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z7765,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4160⟩⟩,⟨⟨⟨Z158,(R (R Z4584 u36 36) u100 100),Z158,Z158⟩,⟨Z1262,(R Z6067 u70 70),Z1262,Z1262⟩,⟨(R u112 Z2378 112),Z7146,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3357⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1408,Z6695,Z1408,Z1408⟩,⟨(R u113 Z2635 113),Z7282,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3645⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5232 u84 84),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1789 u36 36),(R (R Z6837 u30 30) u94 94),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2920 49),(R (R Z7641 u30 30) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3880⟩,⟨⟨Z941,(R (R Z5718 u38 38) u106 106),Z941,Z941⟩,⟨Z2148,(R Z6981 u70 70),Z2148,Z2148⟩,⟨(R (R Z3118 u116 116) u128 128),Z7842,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4224 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4368,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z996 u24 24),(R (R (R Z5771 u36 36) u100 100) u106 106),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2229,(R (R Z7024 u70 70) u116 116),Z2229,Z2229⟩,Z3188⟩,⟨⟨(R u65 Z232 65),Z4692,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1316,(R Z6223 u116 116),Z1316,Z1316⟩,⟨(R u49 Z2518 49),Z7186,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3463⟩,⟨⟨Z512,(R (R (R Z5015 u36 36) u76 76) u100 100),Z512,Z512⟩,⟨Z1492,Z6744,Z1492,Z1492⟩,⟨(R u113 Z2739 113),(R (R Z7349 u30 30) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3722⟩,⟨⟨(R u79 Z751 79),(R (R Z5297 u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1958,Z6880,Z1958,Z1958⟩,⟨Z2987,(R (R Z7700 u30 30) u94 94),Z2987,Z2987⟩,(R (R Z4056 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4480 u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,(R (R Z5796 u38 38) u106 106),Z1129,Z1129⟩,⟨Z2300,Z7062,Z2300,Z2300⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z4816 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R (R (R Z6521 u30 30) u94 94) u116 116),Z1341,Z1341⟩,⟨(R u113 Z2539 113),Z7233,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3538⟩,⟨⟨Z587,Z5104,Z587,Z587⟩,⟨(R (R Z1627 u24 24) u30 30),Z6767,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2796,(R (R Z7423 u30 30) u94 94),Z2796,Z2796⟩,Z3773⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z5550 u36 36) u100 100),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z2029 u111 111),(R Z6908 u70 70),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3019 63),Z7739,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4554 u36 36) u38 38) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1228 88),Z5991,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2345 u111 111),(R (R (R Z7125 u30 30) u94 94) u116 116),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4897,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1395,Z6611,Z1395,Z1395⟩,⟨(R u113 Z2575 113),Z7252,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3617⟩,⟨⟨Z669,(R Z5159 u38 38),Z669,Z669⟩,⟨(R (R Z1734 u36 36) u38 38),Z6819,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),(R (R Z7567 u30 30) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3859⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R (R (R Z5665 u36 36) u100 100) u106 106),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z2134 u106 106),(R (R (R Z6935 u30 30) u70 70) u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3071,Z7786,Z3071,Z3071⟩,Z4172⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4596 u38 38) u106 106),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1282,(R Z6087 u70 70),Z1282,Z1282⟩,⟨(R u112 Z2389 112),(R Z7160 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3380⟩,⟨⟨Z460,(R (R Z4970 u38 38) u76 76),Z460,Z460⟩,⟨Z1412,(R Z6715 u70 70),Z1412,Z1412⟩,⟨Z2665,Z7289,Z2665,Z2665⟩,Z3663⟩,⟨⟨(R u15 Z727 15),(R Z5245 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1814 u100 100),Z6844,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2943 113),Z7650,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3886⟩,⟨⟨(R Z965 u84 84),(R Z5737 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2152,(R (R (R Z6986 u30 30) u70 70) u94 94),Z2152,Z2152⟩,Z3124,(R Z4248 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4322,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,(R (R (R Z5758 u36 36) u38 38) u100 100),Z973,Z973⟩,⟨Z2189,(R (R (R Z6991 u30 30) u70 70) u94 94),Z2189,Z2189⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4620 u38 38),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1288,Z6139,Z1288,Z1288⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7169,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3418⟩,⟨⟨Z481,(R Z4989 u76 76),Z481,Z481⟩,⟨Z1427,(R Z6722 u70 70),Z1427,Z1427⟩,⟨(R Z2673 u36 36),(R (R Z7296 u30 30) u94 94),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3691⟩,⟨⟨(R u15 Z734 15),(R Z5267 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1893 u38 38),Z6861,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2955 113),(R Z7664 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4436 u38 38),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),(R (R Z5777 u36 36) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2241 u111 111),(R Z7033 u70 70),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3201 u30 30)⟩,⟨⟨(R u22 Z255 22),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1324,(R (R Z6306 u30 30) u94 94),Z1324,Z1324⟩,⟨(R u113 Z2528 113),Z7196,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3493⟩,⟨⟨(R u15 Z531 15),(R (R Z5021 u38 38) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1497 u94 94),Z6752,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u22 Z2757 22),Z7356,(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3729⟩,⟨⟨(R u15 Z759 15),Z5510,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R (R Z6890 u30 30) u70 70) u94 94),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2998,(R (R (R Z7720 u30 30) u94 94) u116 116),Z2998,Z2998⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4510,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1158 88),(R Z5818 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2327,(R (R Z7107 u30 30) u94 94),Z2327,Z2327⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4859 u36 36) u38 38) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,Z6535,Z1370,Z1370⟩,⟨(R u49 Z2544 49),(R (R Z7239 u30 30) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575⟩,⟨⟨(R u15 Z621 15),(R Z5141 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6778,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2805 u86 86),(R (R Z7435 u30 30) u94 94),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3814⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5571 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u48 48),(R Z6915 u70 70),(R (R u40 (R Z2054 u38 38) 40) u48 48),(R (R u40 (R Z2054 u38 38) 40) u48 48)⟩,⟨(R u63 Z3037 63),Z7754,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4563 u36 36) u100 100) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z6023,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2358,Z7131,Z2358,Z2358⟩,Z3320⟩,⟨⟨(R u65 Z434 65),(R Z4918 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R Z6663 u116 116),Z1401,Z1401⟩,⟨(R u49 Z2595 49),(R Z7262 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3633⟩,⟨⟨(R Z694 u30 30),(R Z5222 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z6826 u116 116),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2859,(R (R Z7587 u30 30) u94 94),Z2859,Z2859⟩,Z3866⟩,⟨⟨Z922,(R (R Z5709 u36 36) u100 100),Z922,Z922⟩,⟨Z2141,(R (R Z6943 u70 70) u116 116),Z2141,Z2141⟩,⟨Z3094,(R Z7815 u116 116),Z3094,Z3094⟩,(R Z4194 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4336 u38 38),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R (R Z5762 u36 36) u100 100),Z980,Z980⟩,⟨Z2214,(R Z6999 u70 70),Z2214,Z2214⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z195 1),Z4648,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1297,(R (R Z6190 u30 30) u94 94),Z1297,Z1297⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R (R Z7177 u30 30) u94 94),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,Z3437⟩,⟨⟨Z502,(R (R Z5003 u38 38) u76 76),Z502,Z502⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z6728 u70 70) u116 116),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2707 49),(R (R Z7321 u30 30) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1901,Z6872,Z1901,Z1901⟩,⟨Z2965,(R Z7685 u116 116),Z2965,Z2965⟩,(R (R Z4012 u36 36) u100 100)⟩⟩,⟨⟨⟨Z35,Z4452,Z35,Z35⟩,⟨Z1075,(R (R Z5786 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2252,Z7047,Z2252,Z2252⟩,Z3211⟩,⟨⟨Z300,(R Z4761 u106 106),Z300,Z300⟩,⟨Z1334,(R (R Z6450 u30 30) u94 94),Z1334,Z1334⟩,⟨(R u113 Z2532 113),Z7201,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3505⟩,⟨⟨(R u79 Z556 79),(R (R Z5039 u76 76) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6758,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2774 u38 38),Z7368,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3745⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5542 u36 36) u38 38) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1980 40),(R Z6900 u70 70),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z3009,(R (R Z7726 u30 30) u94 94),Z3009,Z3009⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4520 u38 38),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1165 88),(R Z5850 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2331,Z7117,Z2331,Z2331⟩,(R u127 Z3257 127)⟩,⟨⟨Z353,(R (R Z4865 u36 36) u100 100),Z353,Z353⟩,⟨Z1382,Z6555,Z1382,Z1382⟩,⟨(R u49 Z2548 49),(R (R Z7244 u30 30) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3593⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6785,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2826 63),(R (R Z7443 u30 30) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5607,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2104,(R (R (R Z6921 u30 30) u70 70) u94 94),Z2104,Z2104⟩,⟨(R u127 Z3051 127),(R Z7760 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z4572 u36 36) u100 100),Z141,Z141⟩,⟨Z1248,(R (R (R Z6058 u30 30) u70 70) u94 94),Z1248,Z1248⟩,⟨(R (R Z2372 u38 38) u48 48),Z7136,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3351⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z4927 u36 36) u76 76) u84 84) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1405,(R Z6679 u116 116),Z1405,Z1405⟩,⟨(R u113 Z2632 113),Z7279,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3641⟩,⟨⟨Z704,(R Z5227 u84 84),Z704,Z704⟩,⟨Z1765,(R (R Z6831 u30 30) u94 94),Z1765,Z1765⟩,⟨(R u88 Z2889 88),(R (R Z7637 u30 30) u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3875⟩,⟨⟨Z938,(R (R Z5715 u36 36) u100 100),Z938,Z938⟩,⟨Z2145,(R Z6977 u70 70),Z2145,Z2145⟩,⟨Z3101,Z7839,Z3101,Z3101⟩,(R (R (R Z4214 u36 36) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4358,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z990,(R (R Z5767 u36 36) u100 100),Z990,Z990⟩,⟨Z2223,(R (R Z7013 u70 70) u116 116),Z2223,Z2223⟩,Z3175⟩,⟨⟨(R u1 Z206 1),(R Z4664 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1304,Z6211,Z1304,Z1304⟩,⟨(R u49 Z2509 49),Z7182,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3458⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R (R Z5012 u36 36) u38 38) u76 76) u100 100),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1471 u30 30),(R (R Z6737 u30 30) u94 94),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2732 113),Z7341,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3716⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,Z6877,Z1923,Z1923⟩,⟨Z2978,(R (R (R Z7694 u30 30) u94 94) u116 116),Z2978,Z2978⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4470,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1095 22),(R Z5791 u38 38),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u112 Z2274 112),(R (R Z7057 u30 30) u94 94),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R (R Z3227 u94 94) u128 128)⟩,⟨⟨(R u15 Z315 15),(R (R Z4775 u38 38) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1338,(R (R Z6511 u30 30) u94 94),Z1338,Z1338⟩,⟨(R u113 Z2536 113),Z7228,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3531⟩,⟨⟨Z576,(R (R (R Z5063 u36 36) u84 84) u100 100),Z576,Z576⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6762,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2790,(R Z7395 u116 116),Z2790,Z2790⟩,Z3763⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z5546 u36 36) u100 100),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6905 u70 70),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z3016 u106 106),(R (R (R Z7731 u30 30) u94 94) u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4542,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1216 88),Z5959,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2342 u111 111),(R (R Z7122 u30 30) u94 94),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z374 u24 24),(R Z4884 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1392,Z6587,Z1392,Z1392⟩,⟨(R u113 Z2572 113),Z7248,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3614⟩,⟨⟨(R u79 Z657 79),(R (R Z5156 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6812,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2840 127),Z7481,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3848⟩,⟨⟨(R u22 Z877 22),(R (R Z5614 u36 36) u100 100),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R Z2130 u106 106),(R Z6926 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3062 127),(R Z7766 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4586 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1265,(R Z6071 u70 70),Z1265,Z1265⟩,⟨Z2382,Z7151,Z2382,Z2382⟩,Z3359⟩,⟨⟨(R u65 Z452 65),(R Z4966 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,(R Z6703 u116 116),Z1409,Z1409⟩,⟨(R u113 Z2636 113),(R Z7284 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3647⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5234 u84 84),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1808,(R (R Z6838 u30 30) u94 94),Z1808,Z1808⟩,⟨(R u49 Z2921 49),(R (R Z7642 u30 30) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3881⟩,⟨⟨Z943,(R Z5719 u38 38),Z943,Z943⟩,⟨Z2149,(R (R (R Z6982 u30 30) u70 70) u94 94),Z2149,Z2149⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7847 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R Z4228 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4374,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1023,Z1023⟩,⟨(R Z2236 u111 111),(R Z7025 u70 70),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3194⟩,⟨⟨(R u65 Z237 65),Z4708,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1317,Z6227,Z1317,Z1317⟩,⟨(R u49 Z2524 49),Z7187,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3465⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1493,Z6747,Z1493,Z1493⟩,⟨(R u113 Z2743 113),(R (R (R Z7350 u30 30) u94 94) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3724⟩,⟨⟨(R u79 Z752 79),(R (R Z5433 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1967,(R Z6881 u116 116),Z1967,Z1967⟩,⟨Z2989,(R (R (R Z7702 u30 30) u94 94) u116 116),Z2989,Z2989⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4482,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,(R (R Z5797 u38 38) u106 106),Z1148,Z1148⟩,⟨Z2313,Z7066,Z2313,Z2313⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z328 79),(R Z4819 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,(R (R (R Z6523 u30 30) u94 94) u116 116),Z1343,Z1343⟩,⟨(R u113 Z2540 113),Z7234,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3539⟩,⟨⟨Z588,(R (R Z5105 u36 36) u100 100),Z588,Z588⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z6768 u30 30) u94 94),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2801 u86 86),Z7424,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3793⟩,⟨⟨Z811,(R (R Z5552 u38 38) u106 106),Z811,Z811⟩,⟨(R u40 Z2040 40),(R Z6909 u70 70),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3023 63),Z7740,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4556 u36 36) u38 38) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5999,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2347 u111 111),(R (R Z7126 u30 30) u94 94),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3271 63)⟩,⟨⟨Z406,(R Z4910 u76 76),Z406,Z406⟩,⟨Z1396,Z6615,Z1396,Z1396⟩,⟨(R u113 Z2576 113),Z7253,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3618⟩,⟨⟨Z671,Z5167,Z671,Z671⟩,⟨(R (R Z1735 u36 36) u38 38),Z6820,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),(R (R Z7583 u30 30) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3860⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5667 u36 36) u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2135,(R Z6936 u70 70),Z2135,Z2135⟩,⟨Z3085,(R Z7794 u116 116),Z3085,Z3085⟩,Z4178⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4600 u38 38),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1283,(R (R Z6091 u70 70) u116 116),Z1283,Z1283⟩,⟨(R u112 Z2390 112),Z7161,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3393⟩,⟨⟨Z471,(R (R Z4972 u76 76) u106 106),Z471,Z471⟩,⟨Z1413,(R Z6716 u70 70),Z1413,Z1413⟩,⟨(R Z2668 u36 36),(R Z7290 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3665⟩,⟨⟨(R u15 Z728 15),(R Z5246 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1815 u100 100),(R Z6845 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2946 113),Z7651,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3915⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5753 u36 36) u38 38) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2153,(R (R (R Z6987 u30 30) u70 70) u94 94),Z2153,Z2153⟩,(R u63 Z3127 63),(R Z4250 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4326,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z974,(R (R (R Z5759 u36 36) u38 38) u100 100),Z974,Z974⟩,⟨Z2191,(R Z6995 u70 70),Z2191,Z2191⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4624 u106 106),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1290,Z6155,Z1290,Z1290⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7171 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3420⟩,⟨⟨Z483,(R Z4990 u76 76),Z483,Z483⟩,⟨Z1433,(R Z6723 u70 70),Z1433,Z1433⟩,⟨Z2700,Z7297,Z2700,Z2700⟩,Z3692⟩,⟨⟨(R u15 Z737 15),(R (R (R (R Z5268 u36 36) u38 38) u84 84) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1894 u38 38),Z6869,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2956 113),Z7677,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4440,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1071 u86 86),(R (R Z5780 u36 36) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2242,(R (R Z7034 u70 70) u116 116),Z2242,Z2242⟩,(R Z3202 u30 30)⟩,⟨⟨(R u22 Z261 22),(R (R Z4744 u76 76) u106 106),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1328,Z6311,Z1328,Z1328⟩,⟨(R u113 Z2529 113),Z7197,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3495⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,(R (R Z6753 u30 30) u94 94),Z1499,Z1499⟩,⟨(R u22 Z2762 22),Z7360,(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3733⟩,⟨⟨(R u15 Z760 15),(R (R Z5532 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z6891 u70 70),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z3002,(R (R Z7722 u30 30) u94 94),Z3002,Z3002⟩,(R (R Z4086 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4512,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1159 88),Z5831,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2328,Z7108,Z2328,Z2328⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z4860 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,Z6539,Z1371,Z1371⟩,⟨(R u49 Z2545 49),(R (R Z7240 u30 30) u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3578⟩,⟨⟨(R u15 Z622 15),Z5143,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6781,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2806,(R (R Z7439 u30 30) u94 94),Z2806,Z2806⟩,Z3820⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5585,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R Z6916 u70 70),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3045 127),Z7755,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1235,(R Z6031 u70 70),Z1235,Z1235⟩,⟨Z2367,Z7132,Z2367,Z2367⟩,Z3321⟩,⟨⟨(R u65 Z437 65),(R (R Z4923 u76 76) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1402,Z6667,Z1402,Z1402⟩,⟨(R u49 Z2597 49),Z7263,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3635⟩,⟨⟨(R Z695 u30 30),(R Z5224 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6827,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2860,(R (R Z7633 u30 30) u94 94),Z2860,Z2860⟩,Z3868⟩,⟨⟨Z925,(R (R (R Z5710 u36 36) u100 100) u106 106),Z925,Z925⟩,⟨Z2142,(R (R (R Z6960 u30 30) u70 70) u94 94),Z2142,Z2142⟩,⟨Z3096,Z7836,Z3096,Z3096⟩,(R Z4204 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4342 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z984,(R (R Z5763 u36 36) u100 100),Z984,Z984⟩,⟨Z2217,(R Z7000 u70 70),Z2217,Z2217⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z199 1),(R Z4652 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1298,Z6195,Z1298,Z1298⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z7178,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3439⟩,⟨⟨(R Z506 u76 76),(R (R Z5005 u76 76) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6729 u70 70),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2719 49),(R (R Z7332 u30 30) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3699⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,Z6873,Z1911,Z1911⟩,⟨Z2966,(R Z7686 u116 116),Z2966,Z2966⟩,(R Z4014 u38 38)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1082 22),(R (R Z5787 u36 36) u100 100),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2258,Z7049,Z2258,Z2258⟩,Z3220⟩,⟨⟨(R u15 Z305 15),Z4763,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1335 u94 94),(R (R Z6495 u30 30) u94 94),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2533 113),(R (R Z7216 u30 30) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3510⟩,⟨⟨(R u79 Z557 79),(R (R Z5040 u76 76) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6759,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2781,(R Z7374 u116 116),Z2781,Z2781⟩,Z3746⟩,⟨⟨(R u15 Z766 15),(R (R Z5543 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2015,(R Z6901 u70 70),Z2015,Z2015⟩,⟨(R Z3012 u106 106),(R (R (R Z7727 u30 30) u94 94) u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4522,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1168,(R Z5851 u106 106),Z1168,Z1168⟩,⟨Z2338,(R (R Z7118 u30 30) u94 94),Z2338,Z2338⟩,(R u127 Z3259 127)⟩,⟨⟨(R u40 Z360 40),(R (R Z4866 u36 36) u100 100),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1388,(R Z6559 u116 116),Z1388,Z1388⟩,⟨(R u49 Z2549 49),(R (R (R Z7245 u30 30) u94 94) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3594⟩,⟨⟨(R u79 Z647 79),(R (R Z5152 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6789,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2829,Z7451,Z2829,Z2829⟩,Z3830⟩,⟨⟨Z864,(R (R (R Z5608 u36 36) u38 38) u100 100),Z864,Z864⟩,⟨Z2107,(R Z6922 u70 70),Z2107,Z2107⟩,⟨(R u127 Z3056 127),Z7762,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4156 u38 38)⟩⟩,⟨⟨⟨Z146,(R (R Z4578 u36 36) u100 100),Z146,Z146⟩,⟨Z1259,(R (R (R Z6059 u30 30) u70 70) u94 94),Z1259,Z1259⟩,⟨(R u112 Z2376 112),Z7139,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3352⟩,⟨⟨(R u65 Z447 65),(R (R Z4935 u76 76) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z6683,Z1406,Z1406⟩,⟨(R u113 Z2633 113),(R Z7280 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3642⟩,⟨⟨Z710,(R (R Z5228 u84 84) u106 106),Z710,Z710⟩,⟨(R Z1786 u36 36),(R (R Z6835 u30 30) u94 94),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R Z7638 u30 30) u94 94),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩,Z3878⟩,⟨⟨Z939,(R (R Z5716 u36 36) u100 100),Z939,Z939⟩,⟨Z2146,(R (R Z6979 u70 70) u116 116),Z2146,Z2146⟩,⟨Z3107,(R Z7840 u116 116),Z3107,Z3107⟩,(R (R (R Z4216 u36 36) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4362,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z992 u24 24),(R (R (R Z5768 u36 36) u100 100) u106 106),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2224,(R Z7022 u70 70),Z2224,Z2224⟩,Z3177⟩,⟨⟨(R u1 Z207 1),(R Z4672 u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1308,Z6215,Z1308,Z1308⟩,⟨(R u49 Z2514 49),Z7183,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3460⟩,⟨⟨(R Z510 u106 106),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1490,Z6738,Z1490,Z1490⟩,⟨(R u113 Z2733 113),(R (R Z7343 u30 30) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3718⟩,⟨⟨(R u79 Z748 79),(R (R Z5293 u84 84) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1955,(R Z6878 u116 116),Z1955,Z1955⟩,⟨Z2981,(R (R Z7695 u30 30) u94 94),Z2981,Z2981⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4476 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5794 u38 38),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z7058,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,(R (R Z3229 u94 94) u128 128)⟩,⟨⟨(R u15 Z317 15),(R (R Z4777 u84 84) u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1339 u94 94),(R (R Z6513 u30 30) u94 94),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2537 113),Z7229,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3533⟩,⟨⟨Z579,(R (R Z5064 u38 38) u84 84),Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6763,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2791,(R Z7396 u116 116),Z2791,Z2791⟩,Z3765⟩,⟨⟨(R u79 Z792 79),(R (R Z5548 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R (R Z6906 u30 30) u70 70) u94 94),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z3017 u106 106),(R (R Z7732 u30 30) u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4544,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1217 88),Z5963,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2343 u111 111),(R (R Z7123 u30 30) u94 94),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u88 Z385 88),(R Z4886 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1393,Z6595,Z1393,Z1393⟩,⟨(R u113 Z2573 113),Z7249,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3615⟩,⟨⟨(R u79 Z658 79),(R Z5157 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,Z6817,Z1712,Z1712⟩,⟨(R u127 Z2841 127),(R Z7483 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3854⟩,⟨⟨Z888,(R (R Z5615 u36 36) u100 100),Z888,Z888⟩,⟨(R Z2131 u106 106),(R (R Z6929 u70 70) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),(R Z7767 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4168⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4592 u38 38),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1267,(R Z6079 u70 70),Z1267,Z1267⟩,⟨Z2383,Z7158,Z2383,Z2383⟩,Z3375⟩,⟨⟨Z455,(R Z4968 u76 76),Z455,Z455⟩,⟨Z1410,(R Z6713 u70 70),Z1410,Z1410⟩,⟨(R Z2645 u116 116),Z7285,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3651⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5236 u84 84),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1812 u100 100),Z6842,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2932 49),Z7646,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3882⟩,⟨⟨Z961,(R Z5733 u106 106),Z961,Z961⟩,⟨Z2150,(R (R (R Z6983 u30 30) u70 70) u94 94),Z2150,Z2150⟩,⟨(R (R Z3122 u116 116) u128 128),(R Z7850 u116 116),(R (R Z3122 u116 116) u128 128),(R (R Z3122 u116 116) u128 128)⟩,(R Z4232 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4384 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1025 22),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2237 u111 111),(R Z7026 u70 70),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3198⟩,⟨⟨(R u65 Z238 65),Z4728,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1318,(R (R Z6250 u30 30) u94 94),Z1318,Z1318⟩,⟨(R u113 Z2525 113),(R (R Z7191 u30 30) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3467⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1494 u94 94),Z6748,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2744 113),(R (R Z7351 u30 30) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3725⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5464 u36 36) u38 38) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1971 u104 104),(R Z6882 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2990,(R (R Z7703 u30 30) u94 94),Z2990,Z2990⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4484,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1153 u24 24),(R Z5802 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2318,Z7067,Z2318,Z2318⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z331 79),(R (R Z4828 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R (R Z6525 u30 30) u94 94),Z1364,Z1364⟩,⟨Z2541,(R Z7235 u116 116),Z2541,Z2541⟩,Z3540⟩,⟨⟨Z589,(R Z5108 u106 106),Z589,Z589⟩,⟨(R Z1629 u30 30),Z6774,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2802 u86 86),(R Z7431 u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3794⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5556 u38 38),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z6911 u70 70),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R u63 Z3024 63),Z7742,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4558 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z6007,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2348,(R (R Z7127 u30 30) u94 94),Z2348,Z2348⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R Z6619 u116 116),Z1397,Z1397⟩,⟨(R u113 Z2577 113),(R Z7254 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3619⟩,⟨⟨Z676,(R Z5175 u106 106),Z676,Z676⟩,⟨(R Z1736 u36 36),Z6821,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2850 127),(R (R Z7584 u30 30) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3861⟩,⟨⟨(R Z914 u84 84),(R (R Z5669 u36 36) u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2138,(R Z6937 u70 70),Z2138,Z2138⟩,⟨Z3086,Z7804,Z3086,Z3086⟩,Z4180⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4604 u38 38),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1285,(R Z6095 u70 70),Z1285,Z1285⟩,⟨Z2394,Z7162,Z2394,Z2394⟩,Z3397⟩,⟨⟨Z472,(R Z4976 u76 76),Z472,Z472⟩,⟨Z1414,(R Z6719 u70 70),Z1414,Z1414⟩,⟨(R Z2670 u36 36),(R Z7291 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3666⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,Z6847,Z1817,Z1817⟩,⟨(R u113 Z2947 113),Z7655,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3978⟩,⟨⟨(R Z967 u84 84),(R (R (R (R Z5754 u36 36) u38 38) u100 100) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2154,(R (R (R Z6988 u30 30) u70 70) u94 94),Z2154,Z2154⟩,(R u63 Z3128 63),(R Z4252 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24176 ok24176)
