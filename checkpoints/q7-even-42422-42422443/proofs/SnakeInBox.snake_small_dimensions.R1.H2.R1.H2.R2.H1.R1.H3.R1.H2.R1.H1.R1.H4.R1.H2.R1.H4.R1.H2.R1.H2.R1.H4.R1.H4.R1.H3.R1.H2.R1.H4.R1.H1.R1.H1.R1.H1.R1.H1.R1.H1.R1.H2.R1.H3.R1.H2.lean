import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301993096364056) (lf 891820484265033796) (lf 57349)) (node (lf 7181033515) (lf 927851484602286104) (lf 7181033515) (lf 7181033515)) (node (lf 113813078204559) (lf 981902380201885782) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440393833) (lf 108856348934156) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 110511187435657) (lf 837769597188259894) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094074901) (lf 1080973872201596956) (lf 4094074901) (lf 4094074901)) (node (lf 104576584825607806998102042) (lf 115455096930316) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445859000902036996286) (lf 1044943972181000204) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10182836931263069331474) (lf 1135026963804553306) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 102816351084699) (lf 119854821228584) (lf 102816351084699) (lf 102816351084699)) (node (lf 1597603) (lf 1004406083345154104) (lf 1597603) (lf 1597603)) (node (lf 3457327) (lf 8560118003799113007142) (lf 3457327) (lf 3457327))) (node (node (lf 1319067) (lf 8855401004873196158992) (lf 1319067) (lf 1319067)) (node (lf 13758963909) (lf 1135019268766662714) (lf 13758963909) (lf 13758963909)) (node (lf 7584211047) (lf 747672307484426248) (lf 7584211047) (lf 7584211047)) (node (lf 3490145) (lf 891810590002561074) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597575) (lf 783715955829489692) (lf 108858899562566) (lf 1597575)) (node (lf 892989) (lf 8043744270026546003992) (lf 892989) (lf 892989)) (node (lf 12470512453668972421186) (lf 9298167932724164952142) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255266907) (lf 1044926379994693644) (lf 8255266907) (lf 8255266907))) (node (node (lf 13624500363) (lf 1008908582051905594) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 109962840096808) (lf 135802102669491) (lf 135802102669491)) (node (lf 14698520733) (lf 122607894986772) (lf 14698520733) (lf 14698520733)) (node (lf 3162371) (lf 134148203937804) (lf 3162371) (lf 3162371))) (node (node (lf 12282159239) (lf 8043465042451602014224) (lf 12282159239) (lf 12282159239)) (node (lf 8389107771) (lf 98964100087860) (lf 8389107771) (lf 8389107771)) (node (lf 134155989721284) (lf 122608163848252) (lf 134155989721284) (lf 134155989721284)) (node (lf 3440961) (lf 909818391442309158) (lf 3440961) (lf 3440961))) (node (node (lf 2214830105) (lf 810731499300388888) (lf 2214830105) (lf 2214830105)) (node (lf 113812943986823) (lf 131955086458944) (lf 113812943986823) (lf 113812943986823)) (node (lf 13577380161132323242088) (lf 74774038609928) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3457393) (lf 846777890921480248) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630683653) (lf 10939269160) (lf 134148203937872) (lf 4630683653)) (node (lf 16107552912) (lf 1080949679992406044) (lf 16107552912) (lf 16107552912)) (node (lf 1761367) (lf 1004393985495842824) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227619388) (lf 97861903990796) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 13892706443) (lf 117661167542358) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136309) (lf 1135009369000722472) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 1004403883113906214) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 1098976173398310932) (lf 3457297) (lf 3457297))) (node (node (lf 87971199107208) (lf 1080943082922639376) (lf 87971199107208) (lf 87971199107208)) (node (lf 103916332548252) (lf 981883682867068980) (lf 103916332548252) (lf 103916332548252)) (node (lf 1908841) (lf 122608834936902) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 828755795830571050) (lf 3342663) (lf 3342663))) (node (node (lf 1368227) (lf 810731500105793560) (lf 1368227) (lf 1368227)) (node (lf 1044945627757707400) (lf 117661436018774) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662547) (lf 6936804508817045258248) (lf 16443662547) (lf 16443662547)) (node (lf 3187075) (lf 101160975990840) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 138551552344104) (lf 11208417415) (lf 11208417415)) (node (lf 6863008549520194945170) (lf 7600896313666168111132) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553951430) (lf 122606686879756) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 909407) (lf 891816085010481164) (lf 909407) (lf 909407))) (node (node (lf 87970662170760) (lf 13691543672) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279021593) (lf 13422755880) (lf 66524279021593) (lf 66524279021593)) (node (lf 942187) (lf 1004403883382341674) (lf 942187) (lf 942187)) (node (lf 3408159) (lf 5906235412) (lf 3408159) (lf 3408159))) (node (node (lf 14698111115) (lf 112163608985616) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 927853685638807606) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925227) (lf 1044950569250971730) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 93465736839210) (lf 3490135) (lf 3490135))) (node (node (lf 127005875364007) (lf 837753097870065688) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478226456770) (lf 1008926176720978010) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980549861) (lf 909801898767892488) (lf 16980549861) (lf 16980549861)) (node (lf 109962102702096) (lf 891816087560699964) (lf 109962102702096) (lf 109962102702096))))) (node (node (node (node (lf 90119) (lf 112161126023192) (lf 107759387934788) (lf 90119)) (node (lf 129204361715851) (lf 1080973871933161496) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998018190) (lf 1008926176989413466) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306077753) (lf 7247921164) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 900803497552822404) (lf 927841589735833654) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702591025331) (lf 963882480913006620) (lf 134702591025331) (lf 134702591025331)) (node (lf 16846119115) (lf 14965997580) (lf 16846119115) (lf 16846119115)) (node (lf 8658067553) (lf 111056580591628) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237015) (lf 1135030262339436640) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 131949449314344) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 122607895183416) (lf 7852597349) (lf 7852597349)) (node (lf 3277107) (lf 846767995316830246) (lf 3277107) (lf 3277107))) (node (node (lf 1826977) (lf 1008885489422041104) (lf 1826977) (lf 1826977)) (node (lf 15369609413) (lf 9298167921729048674362) (lf 15369609413) (lf 15369609413)) (node (lf 16175194347) (lf 846751500762972168) (lf 16175194347) (lf 16175194347)) (node (lf 3260771) (lf 1098976173398556722) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1335443) (lf 109964250284060) (lf 1044943972449714246) (lf 1335443)) (node (lf 11142328850567594852366) (lf 9298122867041077215256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698602707) (lf 1008923972329013334) (lf 14698602707) (lf 14698602707)) (node (lf 16980599003) (lf 846770192460890124) (lf 16980599003) (lf 16980599003))) (node (node (lf 9887580933094851559428) (lf 13691805760) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 100617327796375) (lf 109963242799144) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980385997) (lf 122609103093780) (lf 16980385997) (lf 16980385997)) (node (lf 3285391) (lf 91264834125844) (lf 3285391) (lf 3285391))) (node (node (lf 1253401) (lf 6862891436130552741904) (lf 1253401) (lf 1253401)) (node (lf 68723839311925) (lf 963880283500363828) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274535) (lf 122608700555332) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 91266713518118) (lf 3547567) (lf 3547567))) (node (node (lf 2214797329) (lf 109961363652632) (lf 2214797329) (lf 2214797329)) (node (lf 118211393151111) (lf 1008919572671742016) (lf 118211393151111) (lf 118211393151111)) (node (lf 17248952553) (lf 6936723444023752441864) (lf 17248952553) (lf 17248952553)) (node (lf 3178869) (lf 7305793459875714990136) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1105927) (lf 13423370280) (lf 1044950569250914386) (lf 1105927)) (node (lf 11289920815357227335731) (lf 810733699129049116) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 65426915254343) (lf 1004410478170505224) (lf 65426915254343) (lf 65426915254343)) (node (lf 139105067245757) (lf 1098976173398310924) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7600842263877932630150) (lf 131954818703472) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772715033) (lf 117653516058664) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827023) (lf 1004413778718703654) (lf 1827023) (lf 1827023)) (node (lf 3195157) (lf 1098979471933243412) (lf 3195157) (lf 3195157))) (node (node (lf 101165808427144) (lf 900818891184701456) (lf 101165808427144) (lf 101165808427144)) (node (lf 138551150149788) (lf 837769590544482358) (lf 138551150149788) (lf 138551150149788)) (node (lf 66528037642281) (lf 1004418179181199434) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211601) (lf 7231970447087142141994) (lf 3211601) (lf 3211601))) (node (node (lf 335877) (lf 7896017195049270280216) (lf 335877) (lf 335877)) (node (lf 1663051) (lf 13691846776) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 828737105475076104) (lf 16846315731) (lf 16846315731)) (node (lf 3416479) (lf 8560235107285029503032) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 112161864310830) (lf 1122313) (lf 1122313)) (node (lf 8929061901273685835922) (lf 9297996768450533867548) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 122607492284428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105583) (lf 103359999082508) (lf 2105583) (lf 2105583))) (node (node (lf 5570453523) (lf 963883583041880142) (lf 5570453523) (lf 5570453523)) (node (lf 101717040857240) (lf 123158993305640) (lf 101717040857240) (lf 101717040857240)) (node (lf 1990885) (lf 93465736896554) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 7248478228) (lf 3522847) (lf 3522847))) (node (node (lf 15944730714125) (lf 1008916277358231568) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 8265105215404137693238) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 127550328922200) (lf 16040943819) (lf 16040943819)) (node (lf 3277145) (lf 1098971775352274986) (lf 3277145) (lf 3277145))) (node (node (lf 1035927981061849222) (lf 837753101628162072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 1080987069293920352) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135041812513980596) (lf 1098953083654373384) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 963859940119330832) (lf 103359999246396) (lf 963859940119330832) (lf 963859940119330832))))) (node (node (node (node (lf 1106053) (lf 963877532842246168) (lf 107759388000324) (lf 1106053)) (node (lf 1053937981793255562) (lf 963882480644571160) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843434513) (lf 131955086524528) (lf 62127843434513) (lf 62127843434513)) (node (lf 113643749955258445950943320) (lf 828753594659684364) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 2885787659) (lf 1008906383028650038) (lf 2885787659) (lf 2885787659)) (node (lf 134152768102578) (lf 112160655999004) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956382669815962) (lf 7248535564) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034753) (lf 115454224498700) (lf 8658034753) (lf 8658034753))) (node (node (lf 5838675991) (lf 138551552344184) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 963880283097710638) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 105015709368376) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 882796791798988838) (lf 3424567) (lf 3424567))) (node (node (lf 1826971) (lf 702645109048705048) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 123158724870208) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 74772159496200) (lf 16040943823) (lf 16040943823)) (node (lf 3211625) (lf 1044932977333436466) (lf 3211625) (lf 3211625)))) (node (node (node (lf 872488965) (lf 963877533110681628) (lf 9002956974950468698186) (lf 872488965)) (node (lf 16040452267) (lf 1008889887468552216) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1080987063925211232) (lf 14698569875) (lf 14698569875)) (node (lf 16846250203) (lf 93463857414156) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301723147) (lf 131952334995520) (lf 5301723147) (lf 5301723147)) (node (lf 7010591510958326464662) (lf 109963377033256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1679517) (lf 14965997588) (lf 1679517) (lf 1679517)) (node (lf 3178761) (lf 93465736462356) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 8264843985735028801552) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 109963243356212) (lf 4094074909) (lf 4094074909)) (node (lf 15638257863) (lf 1098986069003329604) (lf 15638257863) (lf 15638257863)) (node (lf 3260741) (lf 1098969576328855590) (lf 3260741) (lf 3260741))) (node (node (lf 6509830161) (lf 981868287690604568) (lf 6509830161) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 1008926169741606976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852679251) (lf 8560036922513145774088) (lf 7852679251) (lf 7852679251)) (node (lf 3342709) (lf 8560172056890246201400) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4764917767) (lf 119857706909736) (lf 127550597431384) (lf 4764917767)) (node (lf 100617462112403) (lf 810733702887145500) (lf 100617462112403) (lf 100617462112403)) (node (lf 103366625961301253300994070) (lf 1044909887320743944) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249050813) (lf 909828284765110284) (lf 17249050813) (lf 17249050813))) (node (node (lf 10035172900632860393480) (lf 113263389466702) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953542169) (lf 8053588008) (lf 35737953542169) (lf 35737953542169)) (node (lf 106390194929471083827036192) (lf 1044926379995160614) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3375385) (lf 103361341259796) (lf 3375385) (lf 3375385))) (node (node (lf 6107389979) (lf 819734301314039824) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 1008906378532094006) (lf 516143) (lf 516143)) (node (lf 132506789404873) (lf 1099000918181838922) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342673) (lf 882798991359115306) (lf 3342673) (lf 3342673))) (node (node (lf 30239724216359) (lf 9297969744653746339864) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 1008919579651211342) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007157) (lf 8560136001704948105224) (lf 2007157) (lf 2007157)) (node (lf 3383707) (lf 101162318233656) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740061028098481635332) (lf 1008913530592428078) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4094074931) (lf 1008892084880932892) (lf 4094074931) (lf 4094074931)) (node (lf 66526963769369) (lf 122608163454988) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056431) (lf 891820483057057804) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 1008923975214694486) (lf 14161240211) (lf 14161240211)) (node (lf 94902964506261946789871642) (lf 963883575726948392) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990887) (lf 1004410480989077554) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 134148204101652) (lf 3309861) (lf 3309861))) (node (node (lf 12684861595) (lf 963882480107700240) (lf 12684861595) (lf 12684861595)) (node (lf 1663171) (lf 112162668806202) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 134148203995224) (lf 15772246187) (lf 15772246187)) (node (lf 3440987) (lf 828760193877082162) (lf 3440987) (lf 3440987))) (node (node (lf 31338833174537) (lf 927825091357048856) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523139655) (lf 1135039060915486832) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986896983) (lf 1044909887589253128) (lf 7986896983) (lf 7986896983)) (node (lf 89619862323216) (lf 945859281747066940) (lf 89619862323216) (lf 89619862323216))))) (node (node (node (node (lf 1597573) (lf 107212585238552) (lf 1098986069003436100) (lf 1597573)) (node (lf 352269) (lf 112160387563544) (lf 352269) (lf 352269)) (node (lf 1513271052884099088) (lf 8855401038958056620110) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2056315) (lf 909818389160312844) (lf 2056315) (lf 2056315))) (node (node (lf 11476787339) (lf 1135007172595253302) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 963856090218020892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794253) (lf 134155384815628) (lf 1794253) (lf 1794253)) (node (lf 17249050865) (lf 134148203872268) (lf 17249050865) (lf 17249050865))) (node (node (lf 12282175639) (lf 6715299469142098378768) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311931) (lf 837768491032854580) (lf 68723839311931) (lf 68723839311931)) (node (lf 827461) (lf 1004411581171810364) (lf 827461) (lf 827461)) (node (lf 3522875) (lf 891803991590617126) (lf 3522875) (lf 3522875))) (node (node (lf 1564815) (lf 8043483061248158040088) (lf 1564815) (lf 1564815)) (node (lf 12027736546106338197510) (lf 113263388508224) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040714415) (lf 74774038544392) (lf 16040714415) (lf 16040714415)) (node (lf 3244397) (lf 7305757431078695960632) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1409392645) (lf 107212853674012) (lf 1098989367538319434) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 837755296490520604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2007251) (lf 122607492390962) (lf 2007251) (lf 2007251)) (node (lf 2072701) (lf 93465736462348) (lf 2072701) (lf 2072701))) (node (node (lf 9731956871) (lf 13691846819) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 100063611633704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 134148203995156) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 97861903990804) (lf 3326217) (lf 3326217))) (node (node (lf 84628054252200188107210772) (lf 112159850037264) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399665309) (lf 1008918478797406260) (lf 103916399665309) (lf 103916399665309)) (node (lf 16577781959) (lf 1004418178912763974) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 801734197529428010) (lf 3211591) (lf 3211591))) (node (node (lf 10805780625) (lf 1134990677302902808) (lf 10805780625) (lf 10805780625)) (node (lf 128106595147913) (lf 1135030259721961536) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255332403) (lf 765686710691774472) (lf 8255332403) (lf 8255332403)) (node (lf 3449251) (lf 891813888537444408) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 131952334995496) (lf 11208302727) (lf 11208302727)) (node (lf 133602810945683) (lf 819740902141902876) (lf 133602810945683) (lf 133602810945683)) (node (lf 135804116164807) (lf 1099000913752653832) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 1044936275599491084) (lf 1007727) (lf 1007727))) (node (node (lf 10035389081661512728584) (lf 123158993305667) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 66524279119897) (lf 117661166649384) (lf 66524279119897) (lf 66524279119897)) (node (lf 942181) (lf 122606687453222) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 108858899480596) (lf 3391773) (lf 3391773))) (node (node (lf 14698127515) (lf 109960826978320) (lf 14698127515) (lf 14698127515)) (node (lf 11806208975238779568160) (lf 963880283634581558) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1080992019110461640) (lf 14966161488) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293523) (lf 93465736773674) (lf 3293523) (lf 3293523))) (node (node (lf 10847144912193109426215) (lf 7600878297068635340824) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 129206375243915) (lf 1008923977697722454) (lf 129206375243915) (lf 129206375243915)) (node (lf 13724936101522781798452) (lf 7748524298456525225992) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 878287698908119056) (lf 882808886963765308) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 110511187370119) (lf 109964250480692) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094107701) (lf 112163609083932) (lf 4094107701) (lf 4094107701)) (node (lf 12765696389844703002698) (lf 122608834625548) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2023647) (lf 107759387836428) (lf 2023647) (lf 2023647))) (node (node (lf 29139004465171) (lf 1008926174237950042) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916399648923) (lf 1135020364117164072) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 1004418177570586674) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 6936804525309719674918) (lf 3309863) (lf 3309863))) (node (node (lf 270351) (lf 112159850692624) (lf 270351) (lf 270351)) (node (lf 178125514752004) (lf 102262634971194) (lf 178125514752004) (lf 178125514752004)) (node (lf 7584194661) (lf 1099005860212703327) (lf 7584194661) (lf 7584194661)) (node (lf 3375457) (lf 846774591849726002) (lf 3375457) (lf 3375457))) (node (node (lf 7046766601) (lf 1080947480969347096) (lf 7046766601) (lf 7046766601)) (node (lf 44535523106831) (lf 1008919579919646798) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577781975) (lf 93461307097100) (lf 16577781975) (lf 16577781975)) (node (lf 107212584583192) (lf 1098981670956761148) (lf 107212584583192) (lf 107212584583192)))))) (node (node (node (node (node (lf 90117) (lf 89620398735384) (lf 891820485607211076) (lf 90117)) (node (lf 7181131819) (lf 963880281621315608) (lf 7181131819) (lf 7181131819)) (node (lf 1071978770998051014) (lf 1008923977966157910) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528440393817) (lf 5368872972) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 684626317392527492) (lf 100066497396790) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7852236853) (lf 109961632743452) (lf 7852236853) (lf 7852236853)) (node (lf 14698569931) (lf 122609640030220) (lf 14698569931) (lf 14698569931)) (node (lf 2105473) (lf 108858899480588) (lf 2105473) (lf 2105473))) (node (node (lf 10182836929063844724740) (lf 1080987068958376032) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001260109995) (lf 1080987063388209192) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 1004410481391730744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162419) (lf 828753598149492774) (lf 3162419) (lf 3162419))) (node (node (lf 1319063) (lf 963849493148254224) (lf 1319063) (lf 1319063)) (node (lf 125907840344261) (lf 8265105217603160948794) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584211023) (lf 765686706262343688) (lf 7584211023) (lf 7584211023)) (node (lf 3514795) (lf 9002902918560800620594) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 819744752848519196) (lf 945864780647383110) (lf 1204363)) (node (lf 892941) (lf 8265105198911463276568) (lf 892941) (lf 892941)) (node (lf 12470404365078690807826) (lf 8265123247394833252438) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255135803) (lf 91266713174028) (lf 8255135803) (lf 8255135803))) (node (node (lf 909820593553129611) (lf 1008913531397734458) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 101717107859607) (lf 112161863352360) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843405) (lf 122608163454996) (lf 1843405) (lf 1843405)) (node (lf 3187075) (lf 127550597431308) (lf 3187075) (lf 3187075))) (node (node (lf 14429642887) (lf 8264825971336519286800) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 1135006070465888308) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 1004411581708681284) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 9002920926362240368678) (lf 3473729) (lf 3473729))) (node (node (lf 2214830097) (lf 819738698689347608) (lf 2214830097) (lf 2214830097)) (node (lf 127008023060679) (lf 13691191360) (lf 127008023060679) (lf 127008023060679)) (node (lf 13577380161132323242064) (lf 1098953083653881864) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3482023) (lf 8560136028093227171896) (lf 3482023) (lf 3482023)))) (node (node (node (lf 565253) (lf 4496818216) (lf 127550597431376) (lf 565253)) (node (lf 1966224) (lf 85769960357916) (lf 1966224) (lf 1966224)) (node (lf 48934106587207) (lf 1004400582565707784) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025499227553852) (lf 97862440861708) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 11745222791) (lf 123158725419104) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558569) (lf 13422297128) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843423) (lf 1004406082137194534) (lf 1843423) (lf 1843423)) (node (lf 3490065) (lf 846777889042399252) (lf 3490065) (lf 3490065))) (node (node (lf 101165808427158) (lf 79172890591248) (lf 101165808427158) (lf 101165808427158)) (node (lf 138551150198964) (lf 8855446060660679245876) (lf 138551150198964) (lf 138551150198964)) (node (lf 62129454243881) (lf 1098987168514957382) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162443) (lf 8560118005998136262698) (lf 3162443) (lf 3162443))) (node (node (lf 1400995) (lf 900818891721572376) (lf 1400995) (lf 1400995)) (node (lf 1044945627757707400) (lf 119860459274330) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662515) (lf 828737103596027912) (lf 16443662515) (lf 16443662515)) (node (lf 3219847) (lf 1044936275599687736) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 810743601377476654) (lf 13355901063) (lf 13355901063)) (node (lf 8929061901273753084066) (lf 8264979100320919928860) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 999917328870719638) (lf 105014769303564) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 115457138689183988937637950) (lf 909830483788398604) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1204243) (lf 13691805816) (lf 1204243) (lf 1204243)) (node (lf 101717107974297) (lf 138551887888424) (lf 101717107974297) (lf 101717107974297)) (node (lf 13060808272824844976194) (lf 1004418177033715754) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3440927) (lf 7248412692) (lf 3440927) (lf 3440927))) (node (node (lf 14698373275) (lf 927851484065415184) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 1008918478931623990) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 122609640243282) (lf 7315742795) (lf 7315742795)) (node (lf 3539287) (lf 1098971775352111146) (lf 3539287) (lf 3539287))) (node (node (lf 819750800901554310) (lf 918836588765986840) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 1080983770759037018) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104664461493) (lf 74772696924168) (lf 139104664461493) (lf 139104664461493)) (node (lf 109964250185744) (lf 7748542341442337062972) (lf 109964250185744) (lf 109964250185744))))) (node (node (node (node (lf 155655) (lf 112163273506840) (lf 1098986069003206724) (lf 155655)) (node (lf 129205167022219) (lf 109961364307992) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092016033906830) (lf 1080987069562355808) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305946681) (lf 134148203380748) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 900803498022609030) (lf 927848737836482614) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 134702859460787) (lf 981896879422521372) (lf 134702859460787) (lf 134702859460787)) (node (lf 14698504347) (lf 127550328922124) (lf 14698504347) (lf 14698504347)) (node (lf 8658067521) (lf 1044946171204288524) (lf 8658067521) (lf 8658067521))) (node (node (lf 1677910035) (lf 1135030264486920288) (lf 1677910035) (lf 1677910035)) (node (lf 9224227824150620029082) (lf 138546787581992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 1004418177973239864) (lf 7047258181) (lf 7047258181)) (node (lf 3309875) (lf 8560136018197622521894) (lf 3309875) (lf 3309875))) (node (node (lf 1269911) (lf 702645107438092312) (lf 1269911) (lf 1269911)) (node (lf 13758931077) (lf 13691846720) (lf 13758931077) (lf 13758931077)) (node (lf 16175194343) (lf 882780298318807048) (lf 16175194343) (lf 16175194343)) (node (lf 3309923) (lf 945853784188928050) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1597587) (lf 112161126055964) (lf 1098987168515063878) (lf 1597587)) (node (lf 11142328850567594819598) (lf 8265123213309972791320) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309215443) (lf 9298167937122211463254) (lf 16309215443) (lf 16309215443)) (node (lf 16980598971) (lf 882798990016725004) (lf 16980598971) (lf 16980598971))) (node (node (lf 1171471) (lf 113260637044800) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 112162266054696) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101173917) (lf 14965932052) (lf 15101173917) (lf 15101173917)) (node (lf 3293443) (lf 91265370996756) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 702640711002193936) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575901) (lf 981894682009878580) (lf 4362575901) (lf 4362575901)) (node (lf 6912794663) (lf 107764958199876) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 1098969576328790054) (lf 3178821) (lf 3178821))) (node (node (lf 4362346521) (lf 112160386908184) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489772093634) (lf 113257751363648) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 140753663541480) (lf 747672310303211528) (lf 140753663541480) (lf 140753663541480)) (node (lf 3195253) (lf 882806687403638840) (lf 3195253) (lf 3195253)))) (node (node (node (lf 2617319431) (lf 13691805736) (lf 115455969394770) (lf 2617319431)) (node (lf 11289920813158069854226) (lf 900818891990007836) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48934106488855) (lf 1004411577682149384) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980598973) (lf 846777889042399244) (lf 16980598973) (lf 16980598973))) (node (node (lf 1187857) (lf 13423370360) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 119852807749672) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 122606687223846) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 882808885621522452) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 918833289694183440) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 109963377115190) (lf 532543) (lf 532543)) (node (lf 13282196226605860044900) (lf 122609103208522) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244369) (lf 846770193803214890) (lf 3244369) (lf 3244369))) (node (node (lf 827433) (lf 8043591147639215128600) (lf 827433) (lf 827433)) (node (lf 50033081278475) (lf 138552156946556) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846315699) (lf 7231970428395444469768) (lf 16846315699) (lf 16846315699)) (node (lf 3506557) (lf 945857084065988664) (lf 3506557) (lf 3506557)))) (node (node (node (lf 22541666230281) (lf 112163273687086) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 109961632284700) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 105015708942348) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105567) (lf 1044938474622779404) (lf 2105567) (lf 2105567))) (node (node (lf 12013723795) (lf 1008919577168183374) (lf 12013723795) (lf 12013723795)) (node (lf 12416630936) (lf 131955086458920) (lf 12416630936) (lf 12416630936)) (node (lf 1876163) (lf 122606955888682) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 134148203937812) (lf 3178789) (lf 3178789))) (node (node (lf 33537050976269) (lf 109960827437072) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 963870383869182006) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 12818677848) (lf 16040943787) (lf 16040943787)) (node (lf 3342681) (lf 6936804531906789441586) (lf 3342681) (lf 3342681))) (node (node (lf 3825541159) (lf 9297996766251510611992) (lf 3825541159) (lf 3825541159)) (node (lf 13758980293) (lf 123158725066848) (lf 13758980293) (lf 13758980293)) (node (lf 2023543) (lf 945830694444744712) (lf 2023543) (lf 2023543)) (node (lf 963877532305375248) (lf 1044938474622943292) (lf 963877532305375248) (lf 963877532305375248))))) (node (node (node (node (lf 1138821) (lf 1008895936929988632) (lf 1098986069003272260) (lf 1138821)) (node (lf 1053944578863022218) (lf 981896879154085912) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192721) (lf 138552156323960) (lf 62128917192721) (lf 62128917192721)) (node (lf 113643749955258445950943288) (lf 846767993437601804) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5033271307) (lf 1008913531129298998) (lf 5033271307) (lf 5033271307)) (node (lf 134153036538034) (lf 1135019266753396764) (lf 134153036538034) (lf 134153036538034)) (node (lf 1843419) (lf 14966161420) (lf 1843419) (lf 1843419)) (node (lf 8657969249) (lf 5906235404) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838921751) (lf 5756068777307456864272) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026805) (lf 927853685101936686) (lf 35738222026805) (lf 35738222026805)) (node (lf 893029) (lf 122607895412792) (lf 893029) (lf 893029)) (node (lf 3359035) (lf 882796792335859750) (lf 3359035) (lf 3359035))) (node (node (lf 1237135) (lf 900805697581842456) (lf 1237135) (lf 1237135)) (node (lf 56630687948871) (lf 131954818023488) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943791) (lf 945830694041518088) (lf 16040943791) (lf 16040943791)) (node (lf 3260777) (lf 9003056040948131495986) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1409359877) (lf 1008895937198424092) (lf 111057922883658) (lf 1409359877)) (node (lf 11745419407) (lf 9298167903037351002136) (lf 11745419407) (lf 11745419407)) (node (lf 16309182611) (lf 1135030259722158176) (lf 16309182611) (lf 16309182611)) (node (lf 16846250171) (lf 945849385739436044) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301723143) (lf 10939727936) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651925158) (lf 112162400288808) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2072733) (lf 127550328922132) (lf 2072733) (lf 2072733)) (node (lf 3211529) (lf 828760191729549332) (lf 3211529) (lf 3211529))) (node (node (lf 48932092846101) (lf 819734300642836496) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107765) (lf 1135017069340753972) (lf 8389107765) (lf 8389107765)) (node (lf 15638257831) (lf 1099000917779185732) (lf 15638257831) (lf 15638257831)) (node (lf 3293509) (lf 1044926380263669798) (lf 3293509) (lf 3293509))) (node (node (lf 6510092321) (lf 1008889885857480728) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 119854821228608) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679219) (lf 747672312182259720) (lf 7852679219) (lf 7852679219)) (node (lf 3252619) (lf 882806689282687032) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 119859854393384) (lf 1099005860212703320) (lf 4765048839)) (node (lf 133602945179827) (lf 9297969746852769595420) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038939215151126) (lf 74774039224328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549821) (lf 101160438923276) (lf 16980549821) (lf 16980549821))) (node (node (lf 82209907356971112272592904) (lf 117661435977814) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524816023605) (lf 138546787123240) (lf 66524816023605) (lf 66524816023605)) (node (lf 140752589668512) (lf 1044957720237375526) (lf 140752589668512) (lf 140752589668512)) (node (lf 3424537) (lf 1098981670956531732) (lf 3424537) (lf 3424537))) (node (node (lf 10537361555) (lf 900819990696345616) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 100063611715638) (lf 1564859) (lf 1564859)) (node (lf 132506789388489) (lf 122609640030288) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162451) (lf 882798992701292586) (lf 3162451) (lf 3162451))) (node (node (lf 30239321546759) (lf 819738699360550936) (lf 30239321546759) (lf 30239321546759)) (node (lf 129206509478091) (lf 113263120416846) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727597867123) (lf 846751503984590856) (lf 68727597867123) (lf 68727597867123)) (node (lf 3408255) (lf 1098979471933505592) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9740061028098951421956) (lf 1135002774548742190) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3557187605) (lf 1080949679992602652) (lf 3557187605) (lf 3557187605)) (node (lf 1549304248956297302) (lf 107764957872140) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2056415) (lf 107757508788236) (lf 2056415) (lf 2056415))) (node (node (lf 14161436819) (lf 1008923977362178134) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 1008919572671741992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 1004411580500721714) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 6789167522324991524902) (lf 3326245) (lf 3326245))) (node (node (lf 12684894365) (lf 981896878617214992) (lf 12684894365) (lf 12684894365)) (node (lf 1728707) (lf 927843783054721082) (lf 1728707) (lf 1728707)) (node (lf 1126030764498567338) (lf 134155384815704) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3490139) (lf 828760195219259442) (lf 3490139) (lf 3490139))) (node (node (lf 57727112241161) (lf 963853888912883736) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806795) (lf 138551887888504) (lf 61028331806795) (lf 61028331806795)) (node (lf 7986667575) (lf 9003056017858387312648) (lf 7986667575) (lf 7986667575)) (node (lf 1135014318145765392) (lf 945859283089244220) (lf 1135014318145765392) (lf 1135014318145765392))))) (node (node (node (node (lf 1138823) (lf 1135014318682636312) (lf 909835983628353606) (lf 1138823)) (node (lf 892971) (lf 1135019266484961304) (lf 892971) (lf 892971)) (node (lf 1513271053890756624) (lf 963883578008715342) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8389615707) (lf 91264834125836) (lf 8389615707) (lf 8389615707))) (node (node (lf 13624270987) (lf 1135014320695902262) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 8265123215508996046876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2072795) (lf 122606686879764) (lf 2072795) (lf 2072795)) (node (lf 17249050849) (lf 115455969345548) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429659287) (lf 684626312492679184) (lf 14429659287) (lf 14429659287)) (node (lf 33539064504349) (lf 900822192135553076) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443580645) (lf 1004418178241675324) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 891803992932794406) (lf 3350935) (lf 3350935))) (node (node (lf 1826959) (lf 8264843990133075312664) (lf 1826959) (lf 1826959)) (node (lf 12027736550504384708614) (lf 117661435084864) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8855513644349823500462) (lf 1098953083653816328) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309933) (lf 7453331383668640809016) (lf 3309933) (lf 3309933)))) (node (node (node (lf 106501) (lf 1134996726765027356) (lf 115455969345616) (lf 106501)) (node (lf 16174669969) (lf 85766202261532) (lf 16174669969) (lf 16174669969)) (node (lf 16443400389) (lf 122608834625599) (lf 16443400389) (lf 16443400389)) (node (lf 70926889558125) (lf 1098971775351734284) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11745239183) (lf 13691846851) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 102258876825640) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 134155384815636) (lf 794719) (lf 794719)) (node (lf 3326221) (lf 97862440861716) (lf 3326221) (lf 3326221))) (node (node (lf 84628054252200188107210760) (lf 927820693310341136) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 139100906021045) (lf 112162266611764) (lf 139100906021045) (lf 139100906021045)) (node (lf 16577781927) (lf 122608834773062) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 801734199408476202) (lf 3227975) (lf 3227975))) (node (node (lf 15100813465) (lf 783709902341521432) (lf 15100813465) (lf 15100813465)) (node (lf 128106595131529) (lf 131949449314368) (lf 128106595131529) (lf 128106595131529)) (node (lf 7718199347) (lf 801715505831755784) (lf 7718199347) (lf 7718199347)) (node (lf 3473785) (lf 9002902921859335503928) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13355786375) (lf 10939727912) (lf 13355786375) (lf 13355786375)) (node (lf 102816619585683) (lf 837755296893321244) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 12817956876) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007711) (lf 101162317971468) (lf 1007711) (lf 1007711))) (node (node (lf 10035389081661512712200) (lf 123158994116704) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 35737953443865) (lf 119860189937704) (lf 35737953443865) (lf 35737953443865)) (node (lf 827459) (lf 1098969576328912934) (lf 827459) (lf 827459)) (node (lf 3490077) (lf 1098987168514752532) (lf 3490077) (lf 3490077))) (node (node (lf 12550627475) (lf 112159850233872) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 1008916279908368438) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 128108541542600) (lf 134155384815696) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342675) (lf 1098971775352045610) (lf 3342675) (lf 3342675))) (node (node (lf 10847144907794660253702) (lf 7896026202248525037592) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 129207314800843) (lf 1080981571735781462) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980549875) (lf 891787498916200456) (lf 16980549875) (lf 16980549875)) (node (lf 89619861667856) (lf 882808888305942588) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 84122371432581) (lf 112163273736244) (lf 84122371432581) (lf 84122371432581)) (node (lf 3825639445) (lf 927851484870721564) (lf 3825639445) (lf 3825639445)) (node (lf 12765570287405265141786) (lf 111063492804620) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2023615) (lf 909835981346619404) (lf 2023615) (lf 2023615))) (node (node (lf 15944596496389) (lf 1008926176385433690) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001394393267) (lf 1008923970718318632) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925283) (lf 122607492595762) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 7231952430489609371686) (lf 3326247) (lf 3326247))) (node (node (lf 778273) (lf 1135019265948090384) (lf 778273) (lf 778273)) (node (lf 1459221259480481796) (lf 1135009369000771642) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8389533805) (lf 134148204101727) (lf 8389533805) (lf 8389533805)) (node (lf 3408225) (lf 7748479285549995622450) (lf 3408225) (lf 3408225))) (node (node (lf 10920940896786378440712) (lf 83570937298968) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 61028197556295) (lf 1080977173957705806) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781943) (lf 101158828015628) (lf 16577781943) (lf 16577781943)) (node (lf 810737553325326360) (lf 1044938474891575356) (lf 810737553325326360) (lf 810737553325326360)))))) (node (node (node (node (node (lf 155653) (lf 107212584779800) (lf 909834882774548548) (lf 155653)) (node (lf 102816082649227) (lf 981894680130830360) (lf 102816082649227) (lf 102816082649227)) (node (lf 999912930287337614) (lf 1080981572004216918) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528440295513) (lf 5905743884) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7379382255801213173892) (lf 109963377926198) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7852171285) (lf 1135017067730141212) (lf 7852171285) (lf 7852171285)) (node (lf 16846119123) (lf 12818513932) (lf 16846119123) (lf 16846119123)) (node (lf 8658067577) (lf 1098987168514752524) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182836931262867980292) (lf 123156242038880) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001260109979) (lf 123153356161064) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 1004411580903374904) (lf 1876069) (lf 1876069)) (node (lf 3195187) (lf 7231970444888118886438) (lf 3195187) (lf 3195187))) (node (node (lf 1319055) (lf 8265123208911926280208) (lf 1319055) (lf 1319055)) (node (lf 15369576645) (lf 963872582892437562) (lf 15369576645) (lf 15369576645)) (node (lf 7584210991) (lf 801715503818178568) (lf 7584210991) (lf 7584210991)) (node (lf 3539297) (lf 7748542335944778924082) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335435) (lf 837759151358033948) (lf 108858899628102) (lf 1335435)) (node (lf 7315365901) (lf 8855401009271242670104) (lf 7315365901) (lf 7315365901)) (node (lf 12470512451469747699730) (lf 981902374564741206) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980599027) (lf 801734195516096524) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944059559947) (lf 1135009371618508858) (lf 15944059559947) (lf 15944059559947)) (node (lf 135802102669479) (lf 819754091852234792) (lf 135802102669479) (lf 135802102669479)) (node (lf 2072801) (lf 122608700391444) (lf 2072801) (lf 2072801)) (node (lf 3219847) (lf 1099005860212703244) (lf 3219847) (lf 3219847))) (node (node (lf 14429905047) (lf 684626316250775568) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 112163609280564) (lf 4362575925) (lf 4362575925)) (node (lf 7986815079) (lf 1004418178778546244) (lf 7986815079) (lf 7986815079)) (node (lf 3506497) (lf 91265371340838) (lf 3506497) (lf 3506497))) (node (node (lf 4362346525) (lf 837753097467265048) (lf 4362346525) (lf 4362346525)) (node (lf 118210990497927) (lf 138552156323904) (lf 118210990497927) (lf 118210990497927)) (node (lf 13577380161132323209296) (lf 6272640657369000624136) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3506545) (lf 846777892263657528) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13221568645) (lf 13086752808) (lf 1099005860212703312) (lf 13221568645)) (node (lf 1466419) (lf 1134992876326158364) (lf 1466419) (lf 1466419)) (node (lf 65426915254355) (lf 1004403881100640264) (lf 65426915254355) (lf 65426915254355)) (node (lf 14020102025498824900668) (lf 1044932977064558604) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 13892706439) (lf 123158725681248) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558553) (lf 13690732584) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 1004410480183771174) (lf 1827035) (lf 1827035)) (node (lf 3522833) (lf 101160438923284) (lf 3522833) (lf 3522833))) (node (node (lf 101165338640520) (lf 1134986279256391696) (lf 101165338640520) (lf 101165338640520)) (node (lf 1135011022429913244) (lf 9298167918430513791028) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 66527500754985) (lf 1099000917913403462) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195211) (lf 828755797172748330) (lf 3195211) (lf 3195211))) (node (node (lf 1466531) (lf 918833290231054360) (lf 1466531) (lf 1466531)) (node (lf 127556839325832) (lf 123158994157664) (lf 127556839325832) (lf 127556839325832)) (node (lf 16577880275) (lf 828737104132898824) (lf 16577880275) (lf 16577880275)) (node (lf 3375485) (lf 101162318168120) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13356032135) (lf 837765199141748782) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 8855274910680699322396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 122606955347980) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105595) (lf 103359462211596) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 138552156905596) (lf 3422724115) (lf 3422724115)) (node (lf 101717040857240) (lf 113263388508200) (lf 101717040857240) (lf 101717040857240)) (node (lf 1892581) (lf 122606955724842) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 134148203872276) (lf 3473695) (lf 3473695))) (node (node (lf 8043618171440365453450) (lf 963880281084444688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 112162400829494) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 1098993765584724050) (lf 7315742763) (lf 7315742763)) (node (lf 3178841) (lf 1044928579286925354) (lf 3178841) (lf 3178841))) (node (node (lf 1035927981531652258) (lf 7896044216647034552344) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634004080183119200394) (lf 119860190183514) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980549813) (lf 1044909887320621064) (lf 16980549813) (lf 16980549813)) (node (lf 112161125957648) (lf 909830484728037436) (lf 112161125957648) (lf 112161125957648))))) (node (node (node (node (lf 155659) (lf 927831143637172248) (lf 945863679793578052) (lf 155659)) (node (lf 837765199679471754) (lf 1135017067461705752) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192783) (lf 123158993502304) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926621024345) (lf 765703198936973324) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 900803498022609028) (lf 963870386754863158) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 134702859493557) (lf 1008918477186793500) (lf 134702859493557) (lf 134702859493557)) (node (lf 120410684874907) (lf 127558314950668) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034801) (lf 111057922768908) (lf 8658034801) (lf 8658034801))) (node (node (lf 1677910023) (lf 131954482544752) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150619963546) (lf 112161863499822) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 860261) (lf 105015709204536) (lf 860261) (lf 860261)) (node (lf 3326259) (lf 846767996659007526) (lf 3326259) (lf 3326259))) (node (node (lf 1269903) (lf 6715317487938654404632) (lf 1269903) (lf 1269903)) (node (lf 15369543813) (lf 113263120072768) (lf 15369543813) (lf 15369543813)) (node (lf 16175194319) (lf 891787497707765768) (lf 16175194319) (lf 16175194319)) (node (lf 3342691) (lf 1044932977064869938) (lf 3342691) (lf 3342691)))) (node (node (node (lf 7158066364012550996100) (lf 112163273539612) (lf 111057922818122) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 981868289704280088) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 1080981566367072342) (lf 14430134419) (lf 14430134419)) (node (lf 16846315739) (lf 891806189405683724) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154255887) (lf 117658683621440) (lf 3154255887) (lf 3154255887)) (node (lf 135801968418967) (lf 1008905279020367912) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980385949) (lf 115455096930324) (lf 16980385949) (lf 16980385949)) (node (lf 3326211) (lf 828755793682972692) (lf 3326211) (lf 3326211))) (node (node (lf 48930482233365) (lf 900805697044971536) (lf 48930482233365) (lf 48930482233365)) (node (lf 8389140541) (lf 1008916279774150708) (lf 8389140541) (lf 8389140541)) (node (lf 16040927463) (lf 107759388057668) (lf 16040927463) (lf 16040927463)) (node (lf 3195205) (lf 1044926379995103270) (lf 3195205) (lf 3195205))) (node (node (lf 6509830169) (lf 927825091356852248) (lf 6509830169) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 1008923970718318656) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990771) (lf 7748380183268449107976) (lf 1990771) (lf 1990771)) (node (lf 3277173) (lf 7748515317645549535288) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4764803079) (lf 113260637044776) (lf 1098993765584666706) (lf 4764803079)) (node (lf 11289920815357093109778) (lf 918833290499489820) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 65426915254295) (lf 1004418174752014344) (lf 65426915254295) (lf 65426915254295)) (node (lf 17249050869) (lf 882806686598234124) (lf 17249050869) (lf 17249050869))) (node (node (lf 44531361898509) (lf 138551888470140) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524279136281) (lf 123151745286184) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450662432) (lf 1004418176765280294) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3293461) (lf 103359462211604) (lf 3293461) (lf 3293461))) (node (node (lf 3959660571) (lf 7896017190651223769104) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 112162400370742) (lf 516155) (lf 516155)) (node (lf 13282160193960349040680) (lf 111057922941002) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260753) (lf 846770194340085802) (lf 3260753) (lf 3260753))) (node (node (lf 1315106070263562244) (lf 8264952076524132401176) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 12175256455500754599946) (lf 963883583377424462) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16309182643) (lf 846751502105542664) (lf 16309182643) (lf 16309182643)) (node (lf 3539325) (lf 9002956965054864048184) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9739988966106397196292) (lf 981880387217866798) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3825639475) (lf 112160655540252) (lf 3825639475) (lf 3825639475)) (node (lf 53332287348761) (lf 122607894986764) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105535) (lf 103361341259788) (lf 2105535) (lf 2105535))) (node (node (lf 14161207443) (lf 1008919579315667022) (lf 14161207443) (lf 14161207443)) (node (lf 12416614552) (lf 13691191336) (lf 12416614552) (lf 12416614552)) (node (lf 1876131) (lf 1099000916034355242) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 127550597431316) (lf 3195173) (lf 3195173))) (node (node (lf 10478020867438799962132) (lf 1135017066924834832) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1614019) (lf 1008906380142968886) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 7248535640) (lf 16846250187) (lf 16846250187)) (node (lf 3359067) (lf 7231952437086679138354) (lf 3359067) (lf 3359067))) (node (node (lf 2751782921) (lf 109961363849240) (lf 2751782921) (lf 2751782921)) (node (lf 13758972100) (lf 1135030264822464608) (lf 13758972100) (lf 13758972100)) (node (lf 8121147479) (lf 1044909887320686600) (lf 8121147479) (lf 8121147479)) (node (lf 1008895936393117712) (lf 103361341423676) (lf 1008895936393117712) (lf 1008895936393117712))))) (node (node (node (node (lf 1204357) (lf 1008913529116033048) (lf 1044942872938086468) (lf 1204357)) (node (lf 8633913991695749628042) (lf 1008918476918358040) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271053890756686) (lf 8043744299713359953998) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 113643749955258445950812216) (lf 882796790993436684) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 2885804043) (lf 100066497855542) (lf 2885804043) (lf 2885804043)) (node (lf 134153036562613) (lf 8265069172313467502620) (lf 134153036562613) (lf 134153036562613)) (node (lf 16980386011) (lf 134153237331980) (lf 16980386011) (lf 16980386011)) (node (lf 8657969217) (lf 127550328799244) (lf 8657969217) (lf 8657969217))) (node (node (lf 10268893331) (lf 684626310882066448) (lf 10268893331) (lf 10268893331)) (node (lf 4362575931) (lf 1008918478394753070) (lf 4362575931) (lf 4362575931)) (node (lf 7852564549) (lf 1099000916973879352) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 8560172046994641551398) (lf 3391803) (lf 3391803))) (node (node (lf 1564823) (lf 918820096091324440) (lf 1564823) (lf 1564823)) (node (lf 12027736550504854511682) (lf 13422755904) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911055) (lf 74772696367112) (lf 16040911055) (lf 16040911055)) (node (lf 3309929) (lf 1098976173398786098) (lf 3309929) (lf 3309929)))) (node (node (node (lf 73733) (lf 1008913529384468508) (lf 1098989367538155594) (lf 73733)) (node (lf 16040452263) (lf 1080947481506611224) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 122604673818632) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 93464394285068) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301985295) (lf 13087211584) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 927841584031383592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980222109) (lf 7248535572) (lf 16980222109) (lf 16980222109)) (node (lf 3260681) (lf 846774590507466772) (lf 3260681) (lf 3260681))) (node (node (lf 48932092846089) (lf 79169132494864) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570810909) (lf 927853685504589876) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911047) (lf 1004413780866187334) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 9003056034351061729318) (lf 3342661) (lf 3342661))) (node (node (lf 10805813401) (lf 1080947480969150488) (lf 10805813401) (lf 10805813401)) (node (lf 128106595147973) (lf 1080987063388209216) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986896979) (lf 9002758780282980319240) (lf 7986896979) (lf 7986896979)) (node (lf 3375481) (lf 891813887195267128) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9597689991) (lf 123156241842216) (lf 134148204101720) (lf 9597689991)) (node (lf 102816485367955) (lf 819740898383806492) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038939215052822) (lf 122604674187272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153060609606975676) (lf 945857082320945164) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10035389073414974177288) (lf 119860459233370) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638497305) (lf 13691846696) (lf 31339638497305) (lf 31339638497305)) (node (lf 843877) (lf 105014501408806) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 107758045659156) (lf 3490073) (lf 3490073))) (node (node (lf 10537361547) (lf 918834389205827600) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 112163609296950) (lf 1564855) (lf 1564855)) (node (lf 1080992019110461640) (lf 14965997648) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195219) (lf 891806191956049962) (lf 3195219) (lf 3195219))) (node (node (lf 56628540153895) (lf 900819991233216536) (lf 56628540153895) (lf 56628540153895)) (node (lf 113813212455051) (lf 1135020369217814606) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727597867061) (lf 882780301003620360) (lf 68727597867061) (lf 68727597867061)) (node (lf 3506559) (lf 1044936275868319800) (lf 3506559) (lf 3506559)))) (node (node (node (lf 84122371432583) (lf 819754099167117364) (lf 84122371432583) (lf 84122371432583)) (node (lf 7852171315) (lf 85769960554524) (lf 7852171315) (lf 7852171315)) (node (lf 1549291054346977304) (lf 107758515421196) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2056383) (lf 107758045659148) (lf 2056383) (lf 2056383))) (node (node (lf 945853788618670227) (lf 117658683899990) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 94905178124558541550600218) (lf 1080977167783411752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 1004413779524010034) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 765703203366191142) (lf 3162407) (lf 3162407))) (node (node (lf 103364831715482) (lf 1008918476381487120) (lf 103364831715482) (lf 103364831715482)) (node (lf 1613893) (lf 1008908577555349562) (lf 1613893) (lf 1613893)) (node (lf 7584194667) (lf 127550597431391) (lf 7584194667) (lf 7584194667)) (node (lf 3539291) (lf 9002839868166017318962) (lf 3539291) (lf 3539291))) (node (node (lf 3825541129) (lf 981868287690801176) (lf 3825541129) (lf 3825541129)) (node (lf 44535523139599) (lf 963883583645859918) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577880279) (lf 1098953083654602760) (lf 16577880279) (lf 16577880279)) (node (lf 878287699444989976) (lf 1044938474623008828) (lf 878287699444989976) (lf 878287699444989976))))) (node (node (node (node (lf 1204359) (lf 89620666974236) (lf 9002920943954426413126) (lf 1204359)) (node (lf 7315218445) (lf 7896134288639582126104) (lf 7315218445) (lf 7315218445)) (node (lf 1728595) (lf 8265123242996786741326) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 945847186716147724) (lf 8389615675) (lf 8389615675))) (node (node (lf 11476885643) (lf 102265520652346) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957927) (lf 1008892086491807772) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794205) (lf 122606955347988) (lf 1794205) (lf 1794205)) (node (lf 17248952545) (lf 127550328864780) (lf 17248952545) (lf 17248952545))) (node (node (lf 12282159251) (lf 918817896531165200) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860085) (lf 109963242897460) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241477) (lf 122608163684412) (lf 15638241477) (lf 15638241477)) (node (lf 3375425) (lf 9002902911963730853926) (lf 3375425) (lf 3375425))) (node (node (lf 8191210140627507527822) (lf 702645112806801432) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393167559) (lf 119860458373184) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974385) (lf 801715503818244104) (lf 1974385) (lf 1974385)) (node (lf 3285391) (lf 846777890384609336) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 107214463729704) (lf 127550328864848) (lf 4630618117)) (node (lf 1425552) (lf 109961632088092) (lf 1425552) (lf 1425552)) (node (lf 2007237) (lf 122604673400840) (lf 2007237) (lf 2007237)) (node (lf 68727329366077) (lf 828760191729549324) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892722831) (lf 113263120769102) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558581) (lf 109963645501480) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 1004396186532397094) (lf 778331) (lf 778331)) (node (lf 3408145) (lf 1044932977064558612) (lf 3408145) (lf 3408145))) (node (node (lf 101715094462601) (lf 963849490866176016) (lf 101715094462601) (lf 101715094462601)) (node (lf 139100906021021) (lf 1135019268364009524) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 1044943972181205062) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 7231952432688632627242) (lf 3260743) (lf 3260743))) (node (node (lf 15100813457) (lf 918829991696121880) (lf 15100813457) (lf 15100813457)) (node (lf 127556839325892) (lf 138546787582016) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577896691) (lf 801715507710803976) (lf 16577896691) (lf 16577896691)) (node (lf 3506553) (lf 909828285704781880) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11208351879) (lf 13087211560) (lf 11208351879) (lf 11208351879)) (node (lf 133603213631667) (lf 900822190524940316) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164759) (lf 14965440524) (lf 135804116164759) (lf 135804116164759)) (node (lf 974959) (lf 1098979471933243404) (lf 974959) (lf 974959))) (node (node (lf 9731956873) (lf 131955086876784) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023593) (lf 123158724870184) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 1099000915765919782) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 1044946171204288532) (lf 3522845) (lf 3522845))) (node (node (lf 14698111123) (lf 1008885487811166224) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 1080973873946427446) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131957033582792) (lf 115455096979538) (lf 131957033582792) (lf 131957033582792)) (node (lf 3359063) (lf 945849386142416938) (lf 3359063) (lf 3359063))) (node (node (lf 10847144912192706764806) (lf 8264961083723387158552) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 120410416439435) (lf 117661166927958) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104664576181) (lf 891787500258377736) (lf 139104664576181) (lf 139104664576181)) (node (lf 819744752043212816) (lf 7748524327043827548220) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 110510650499205) (lf 927840490224205876) (lf 110510650499205) (lf 110510650499205)) (node (lf 7852204085) (lf 963880281889751068) (lf 7852204085) (lf 7852204085)) (node (lf 12765696389844703002650) (lf 6375997452) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1958111) (lf 108857020432396) (lf 1958111) (lf 1958111))) (node (node (lf 29139004497941) (lf 1080983768276009050) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 117655797940264) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 122607492759602) (lf 1990851) (lf 1990851)) (node (lf 3424553) (lf 828753596270444582) (lf 3424553) (lf 3424553))) (node (node (lf 221199) (lf 7896134284241535614992) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 1135017069743407162) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314408036) (lf 134155384815724) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440993) (lf 846774593728774194) (lf 3440993) (lf 3440993))) (node (node (lf 1400875) (lf 1134990677303099416) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 113263388852302) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577650871) (lf 103358119706636) (lf 16577650871) (lf 16577650871)) (node (lf 878300893584719896) (lf 9003056046445689634876) (lf 878300893584719896) (lf 878300893584719896)))))) (node (node (node (node (node (lf 548869) (lf 109964250251288) (lf 107758045757508) (lf 548869)) (node (lf 129205167055019) (lf 1008916277895102488) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998050958) (lf 117661435363414) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306077785) (lf 127550328307724) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 900799099506311300) (lf 112163273752630) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103916265447603) (lf 927853683893977116) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569883) (lf 6376062988) (lf 14698569883) (lf 14698569883)) (node (lf 8658067569) (lf 111056043720716) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182836931263069331460) (lf 123158389522528) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 7010609527555859234970) (lf 1135030259721961512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 1004413779926663224) (lf 7315726437) (lf 7315726437)) (node (lf 3227955) (lf 846767994779959334) (lf 3227955) (lf 3227955))) (node (node (lf 1564833) (lf 981863891657768976) (lf 1564833) (lf 1564833)) (node (lf 13490495621) (lf 1008908579166224442) (lf 13490495621) (lf 13490495621)) (node (lf 7449731119) (lf 828737101985054728) (lf 7449731119) (lf 7449731119)) (node (lf 3162467) (lf 97863783284786) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1597579) (lf 89620667170844) (lf 1098987168514900038) (lf 1597579)) (node (lf 1433647) (lf 963853891194765336) (lf 1433647) (lf 1433647)) (node (lf 12470512453668770955282) (lf 8855446079352376918102) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599019) (lf 828755793682972684) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946296333) (lf 13691543616) (lf 1946296333) (lf 1946296333)) (node (lf 135802102669463) (lf 98960341893160) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843357) (lf 122608834625556) (lf 1843357) (lf 1843357)) (node (lf 3260675) (lf 134148204101644) (lf 3260675) (lf 3260675))) (node (node (lf 7896026202252887867526) (lf 702640709391581200) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738221977629) (lf 927851486481334324) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274567) (lf 107758515585092) (lf 7047274567) (lf 7047274567)) (node (lf 3522881) (lf 1044926379995037734) (lf 3522881) (lf 3522881))) (node (node (lf 6509830173) (lf 83567179005976) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 963883575726948416) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194345) (lf 6789149491433807593480) (lf 16175194345) (lf 16175194345)) (node (lf 3539313) (lf 9002857885863061717048) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13154451589) (lf 13423108136) (lf 134148204101712) (lf 13154451589)) (node (lf 30240126951443) (lf 6862999529118679597084) (lf 30240126951443) (lf 30240126951443)) (node (lf 48934106587159) (lf 1004406080123928584) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599029) (lf 97863783038988) (lf 16980599029) (lf 16980599029))) (node (node (lf 13892968591) (lf 131954818441328) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 113254932676648) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 1004411579695415334) (lf 1827031) (lf 1827031)) (node (lf 3178773) (lf 101162317971476) (lf 3178773) (lf 3178773))) (node (node (lf 828750302635278472) (lf 918829991159250960) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138551150198940) (lf 1135006070466347060) (lf 138551150198940) (lf 138551150198940)) (node (lf 66527500738601) (lf 122609103142986) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178833) (lf 9002839863767970807850) (lf 3178833) (lf 3178833))) (node (node (lf 434217) (lf 7600869289869380583448) (lf 434217) (lf 434217)) (node (lf 127556839309448) (lf 131955087179888) (lf 127556839309448) (lf 127556839309448)) (node (lf 16577880243) (lf 8560117987306438590472) (lf 16577880243) (lf 16577880243)) (node (lf 3391869) (lf 1098979471933440056) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7305658333200028598407) (lf 95668450885678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061900174174208146) (lf 837755300651417628) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553853078) (lf 105015306240012) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105591) (lf 945859281344233484) (lf 2105591) (lf 2105591))) (node (node (lf 5570207763) (lf 963883580894396494) (lf 5570207763) (lf 5570207763)) (node (lf 12416630964) (lf 117661435084840) (lf 12416630964) (lf 12416630964)) (node (lf 1925349) (lf 105014769844266) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 127550328864788) (lf 3490079) (lf 3490079))) (node (node (lf 1286173) (lf 981894679593959440) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 927841586850152502) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 1099000918718709842) (lf 7181262891) (lf 7181262891)) (node (lf 3211609) (lf 9003056036550084984874) (lf 3211609) (lf 3211609))) (node (node (lf 1035923583015338118) (lf 8264979098121896673304) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 1135026966287581274) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443547829) (lf 74774039101448) (lf 16443547829) (lf 16443547829)) (node (lf 112163273441296) (lf 909830486070214716) (lf 112163273441296) (lf 112163273441296))))) (node (node (node (node (lf 9518817189505810874372) (lf 963859940656201752) (lf 1044942872669519940) (lf 9518817189505810874372)) (node (lf 1053944579064422562) (lf 927853683625541656) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750412305) (lf 1135030265090900064) (lf 53331750412305) (lf 53331750412305)) (node (lf 66527500640313) (lf 801731996492808204) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1138699) (lf 981884785264377910) (lf 1138699) (lf 1138699)) (node (lf 103366442524850) (lf 1080976071224852508) (lf 103366442524850) (lf 103366442524850)) (node (lf 138003407790235) (lf 12818677772) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034785) (lf 1098989367538040844) (lf 8658034785) (lf 8658034785))) (node (node (lf 3691192343) (lf 1135039058432458864) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 112163609231406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 122607895248952) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 9002857875967457067046) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 6862891440528599253016) (lf 1564827) (lf 1564827)) (node (lf 8412634141899923931268) (lf 117661166649408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175194287) (lf 909801896485683208) (lf 16175194287) (lf 16175194287)) (node (lf 3178857) (lf 1098976173398622258) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1089541) (lf 927831143905607708) (lf 945866979670638666) (lf 1089541)) (node (lf 11745452175) (lf 8855446045267516456984) (lf 11745452175) (lf 11745452175)) (node (lf 16309248211) (lf 1135024762164019286) (lf 16309248211) (lf 16309248211)) (node (lf 16846315707) (lf 909820588183601164) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301739535) (lf 123156241842240) (lf 5301739535) (lf 5301739535)) (node (lf 135801968320663) (lf 100059853537320) (lf 135801968320663) (lf 135801968320663)) (node (lf 2072781) (lf 122609640030228) (lf 2072781) (lf 2072781)) (node (lf 3350935) (lf 93463857414164) (lf 3350935) (lf 3350935))) (node (node (lf 31337759285257) (lf 918820095554453520) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311901) (lf 1080973873812209716) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 122608700719172) (lf 16577798375) (lf 16577798375)) (node (lf 3227973) (lf 91266713583654) (lf 3227973) (lf 3227973))) (node (node (lf 4362346513) (lf 963853888912687128) (lf 4362346513) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 117655797940288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986913395) (lf 747672310840082440) (lf 7986913395) (lf 7986913395)) (node (lf 3309941) (lf 882806687940509752) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2617368583) (lf 117660831105064) (lf 1098993765584830546) (lf 2617368583)) (node (lf 102816619602099) (lf 7896017197248293535772) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 122604674023432) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224719037) (lf 891813885987192844) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 44531361882121) (lf 113263389204558) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953542185) (lf 131948912050216) (lf 35737953542185) (lf 35737953542185)) (node (lf 12987084341976450596896) (lf 122606687289382) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326229) (lf 103359999082516) (lf 3326229) (lf 3326229))) (node (node (lf 6107144219) (lf 8264952072126085890064) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 927841584031465526) (lf 516151) (lf 516151)) (node (lf 13282196222757368004648) (lf 122609103372362) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293521) (lf 846770195682263082) (lf 3293521) (lf 3293521))) (node (node (lf 1368103) (lf 8855247886883911794712) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 981897981886939214) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224480056519836713138) (lf 846751502642413576) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3359103) (lf 1044936275599753272) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740061023700435124228) (lf 1008901984982138926) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339638579221) (lf 927827290380304412) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882073) (lf 105015977410572) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056439) (lf 1098981670956531724) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 113260637388878) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 138552156323880) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 1004403883919212594) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 1099005860212703252) (lf 3260709) (lf 3260709))) (node (node (lf 10478020867438799962124) (lf 927853683088670736) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630403) (lf 109963645550650) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 14966161496) (lf 16846250155) (lf 16846250155)) (node (lf 3391835) (lf 828760193340211250) (lf 3391835) (lf 3391835))) (node (node (lf 7046766631) (lf 112160387104792) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 131954818089072) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 74774039166984) (lf 8121147447) (lf 8121147447)) (node (lf 1008913528579162128) (lf 1098981670956695612) (lf 1008913528579162128) (lf 1008913528579162128))))) (node (node (node (node (lf 1335429) (lf 89620399194136) (lf 9003056050843736145988) (lf 1335429)) (node (lf 499755) (lf 1080976070956417048) (lf 499755) (lf 499755)) (node (lf 1513262256791076880) (lf 8265105228598277226574) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 113643749955258445145505848) (lf 891803990382395404) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5033517067) (lf 107214598504502) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 8265105201110486532124) (lf 1499191) (lf 1499191)) (node (lf 15101288605) (lf 134148203995148) (lf 15101288605) (lf 15101288605)) (node (lf 8657838145) (lf 7248412684) (lf 8657838145) (lf 8657838145))) (node (node (lf 10268893319) (lf 6641512492847125954576) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026781) (lf 819754092523339828) (lf 35738222026781) (lf 35738222026781)) (node (lf 958565) (lf 1004410481660166204) (lf 958565) (lf 958565)) (node (lf 3506491) (lf 7453376409769309945894) (lf 3506491) (lf 3506491))) (node (node (lf 1826967) (lf 7895909108658213191704) (lf 1826967) (lf 1826967)) (node (lf 12027664488512300269574) (lf 138551887888448) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911023) (lf 1044909887320064008) (lf 16040911023) (lf 16040911023)) (node (lf 3342697) (lf 7231970454783723536440) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630585349) (lf 1080953531236483100) (lf 1044946171472969802) (lf 4630585349)) (node (lf 131403384971407) (lf 1134990677303558168) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728709) (lf 122606687084582) (lf 1728709) (lf 1728709)) (node (lf 9298289549712696230074) (lf 1044928579017981964) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956875) (lf 138549404860480) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 1008906378532012072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266031079580) (lf 14966161428) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 3293449) (lf 891810587452260372) (lf 3293449) (lf 3293449))) (node (node (lf 84626873552489231146975240) (lf 109960826781712) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107741) (lf 963882482523619380) (lf 8389107741) (lf 8389107741)) (node (lf 16040911015) (lf 122608834707526) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 1098969576329019430) (lf 3162439) (lf 3162439))) (node (node (lf 10805813393) (lf 83570937102360) (lf 10805813393) (lf 10805813393)) (node (lf 110514274869385) (lf 123153356161088) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255332435) (lf 6789167505832317108232) (lf 8255332435) (lf 8255332435)) (node (lf 3424633) (lf 8560181064089500958776) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10134560903) (lf 123158389325864) (lf 1099005860212736104) (lf 10134560903)) (node (lf 133603213615283) (lf 918834390011133980) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038389123694614) (lf 1098953083654496264) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1056863) (lf 101160975794188) (lf 1056863) (lf 1056863))) (node (node (lf 10035389081661512728588) (lf 123158993854560) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524279119913) (lf 113263120072744) (lf 66524279119913) (lf 66524279119913)) (node (lf 876645) (lf 91266713640998) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 1044943972181000212) (lf 3375389) (lf 3375389))) (node (node (lf 12550643867) (lf 819734305072136208) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 927851486615552054) (lf 1564847) (lf 1564847)) (node (lf 131957033582820) (lf 7248535632) (lf 131957033582820) (lf 131957033582820)) (node (lf 3277139) (lf 1044928579018293290) (lf 3277139) (lf 3277139))) (node (node (lf 10846928735012546469894) (lf 918834389742698520) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 120410282221707) (lf 981902379933450326) (lf 120410282221707) (lf 120410282221707)) (node (lf 13724918087124272316468) (lf 7453376393276635529224) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 734170311808974864) (lf 1098979471933669432) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 110510650499207) (lf 98966985769012) (lf 110510650499207) (lf 110510650499207)) (node (lf 64324987412501) (lf 1134992876326354972) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549304248486510616) (lf 122608700391436) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2023663) (lf 1044942872669356044) (lf 2023663) (lf 2023663))) (node (node (lf 15944596496403) (lf 1135024766928781398) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916399648939) (lf 113257751363624) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 122607492530226) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 801731998506172454) (lf 3211559) (lf 3211559))) (node (node (lf 270363) (lf 1080976070419546128) (lf 270363) (lf 270363)) (node (lf 178127595151426) (lf 1080966172667019322) (lf 178127595151426) (lf 178127595151426)) (node (lf 8389501035) (lf 127558314983528) (lf 8389501035) (lf 8389501035)) (node (lf 3318163) (lf 7231970451485188653106) (lf 3318163) (lf 3318163))) (node (node (lf 7046897705) (lf 1008889885857677336) (lf 7046897705) (lf 7046897705)) (node (lf 61028331806791) (lf 981897982155374670) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880247) (lf 91262015406092) (lf 16577880247) (lf 16577880247)) (node (lf 89620398538776) (lf 103361341489212) (lf 89620398538776) (lf 89620398538776))))) (node (node (node (node (lf 1335431) (lf 107212853018652) (lf 108857557385286) (lf 1335431)) (node (lf 499725) (lf 927825094175735832) (lf 499725) (lf 499725)) (node (lf 63228026216531) (lf 981897976518230094) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332443) (lf 91265370996748) (lf 8255332443) (lf 8255332443))) (node (node (lf 13624369291) (lf 112162669617210) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957911) (lf 9298167905236374257692) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980336845) (lf 122607492284436) (lf 16980336845) (lf 16980336845)) (node (lf 141304157569248) (lf 7248478220) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 14429642899) (lf 7895891089861657165840) (lf 14429642899) (lf 14429642899)) (node (lf 4094124061) (lf 112162266153012) (lf 4094124061) (lf 4094124061)) (node (lf 16443547845) (lf 105015977803836) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 909818390100131878) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 9297861658262689251352) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 123158993305664) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129722695761) (lf 74772159561736) (lf 62129722695761) (lf 62129722695761)) (node (lf 3375473) (lf 7748479288848530505784) (lf 3375473) (lf 3375473)))) (node (node (node (lf 172037) (lf 100066497314856) (lf 7248478288) (lf 172037)) (node (lf 1966254) (lf 112160655343644) (lf 1966254) (lf 1966254)) (node (lf 16376283332) (lf 122604673466376) (lf 16376283332) (lf 16376283332)) (node (lf 114852675792889672658419772) (lf 891810587452260364) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11745222795) (lf 113263121031246) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813353) (lf 102262634922024) (lf 31339772813353) (lf 31339772813353)) (node (lf 778327) (lf 1004400584578973734) (lf 778327) (lf 778327)) (node (lf 3440913) (lf 97863783038996) (lf 3440913) (lf 3440913))) (node (node (lf 101715631349897) (lf 1008885487810969616) (lf 101715631349897) (lf 101715631349897)) (node (lf 139100905971869) (lf 8265105214304626065460) (lf 139100905971869) (lf 139100905971869)) (node (lf 9076870068535266164902) (lf 108858899685446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293511) (lf 828755795293700138) (lf 3293511) (lf 3293511))) (node (node (lf 1008894837687255184) (lf 783709906099617816) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 110514207752328) (lf 113263389507662) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846332147) (lf 9002812823478508863496) (lf 16846332147) (lf 16846332147)) (node (lf 3539321) (lf 909828287046959160) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13355835527) (lf 138549404860456) (lf 13355835527) (lf 13355835527)) (node (lf 133603213598867) (lf 918836589034422300) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116066455) (lf 105014500835340) (lf 135804116066455) (lf 135804116066455)) (node (lf 974943) (lf 882808885621522444) (lf 974943) (lf 974943))) (node (node (lf 10805715081) (lf 131955087138928) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023577) (lf 131954818023464) (lf 66524816023577) (lf 66524816023577)) (node (lf 843843) (lf 1004400584847409194) (lf 843843) (lf 843843)) (node (lf 3359007) (lf 111057922768916) (lf 3359007) (lf 3359007))) (node (node (lf 12550627467) (lf 79172890787856) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 109963377573942) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 131957033566408) (lf 122609640079442) (lf 131957033566408) (lf 131957033566408)) (node (lf 3424599) (lf 1044928579018358826) (lf 3424599) (lf 3424599))) (node (node (lf 100617059360903) (lf 819738703118647320) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314768011) (lf 1135024767264325718) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662517) (lf 909801897425715208) (lf 16443662517) (lf 16443662517)) (node (lf 89619861864464) (lf 891816086218522684) (lf 89619861864464) (lf 89619861864464)))) (node (node (node (lf 110511187370117) (lf 1008905283517022260) (lf 110511187370117) (lf 110511187370117)) (node (lf 64325255864341) (lf 1008916278163537948) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765696389844702937114) (lf 14965932044) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1958079) (lf 108857557303308) (lf 1958079) (lf 1958079))) (node (node (lf 10182728842672787832836) (lf 119859854639194) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001394393259) (lf 1135024762163740712) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990819) (lf 1099000916571226162) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 828753596807315494) (lf 3359023) (lf 3359023))) (node (node (lf 86441664369572614215221262) (lf 8265105194513416765456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 1008918479200059450) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1957999) (lf 74768132964360) (lf 1957999) (lf 1957999)) (node (lf 3473761) (lf 9002857882564526833714) (lf 3473761) (lf 3473761))) (node (node (lf 3959808043) (lf 112163609051160) (lf 3959808043) (lf 3959808043)) (node (lf 131405532717255) (lf 1135020369486250062) (lf 131405532717255) (lf 131405532717255)) (node (lf 1112522164304265398) (lf 107756703088652) (lf 1112522164304265398) (lf 1112522164304265398)) (node (lf 819744752580083736) (lf 1098981670956924988) (lf 819744752580083736) (lf 819744752580083736)))))))
set_option maxRecDepth 524288 in
private def p32835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5415942b786aa0ada15cc35505710c3e1a9830e86130d4c184430786a60c1a0f4c1c103d107960e081e48427070c1094261838a0982132c1c504c910d61b9843483c707040f143b186de0ec2234c4c708d1119e263846688cb131c23242b186aa0ac215ac355056909a60e2826884c707141314267838a099a10ac1c304290ece1b783b2875f0dbc1d743ab86de0eaa1d6c36f07590f961b883e487cf0dc41f34461898e1182231c4c708c5450e2c69066892313142484f7586e23dd2882c36f22852d4e0e191048a0314045a9508b898e422a855c1c52155425e1aa9096a0ff070483f51658a3617a28b1c77d0da71ee4369516182320502370c6e102fd457e020837ea2bb04148add0ef06fd4566073837ca2af146c2ab915589e217a237ec7b90df91d863c187608e231ee438847058e0a092a8a9c15702e94546020914f8bae45361bf87330f5d452e072837ca29308bc04c8210a28f1b343d7514580b201941e1514380ca14f41d940c3818602fc016514189e600840f3513f89761a5c26649d5a27e27544d482c51561275616d89d4a27f27b45a582c9158544f608d912ca277058405b819c8dbb1ca436e51258366449289cc081221d44de3158308a26b081c18444d189761342557c5330ab5274e2c585890a05268e1aa8119056121163be87b78f721eda402c805108a269c16389a2908b0b7c1668aae900b0b8416582dd13a51fe640287f905be2112402c2e105ba2012899c5330aad44c6116820ea25f140c2ab8625215d2ae612587030e550df61b28041020643bc1be49df9572277a88ac37306da10fa533d11514ea0c54533512d898e17e41d18466a25706ec0a15129941601ac4b551278d3242bc88b8502916b217445a82db1031449625d8697099a42ec831512386e215c42814b5389e600840f4430b86a60c2a55ccb5305b60b1455c4b5395a20b245a949df93be26dc16189faa24300640108082a23f445c88c511d803a020a88dc269005a08140af830ca23301640f451178a7614dc3405115863e0cac5bc51138c560c2a857c699215d27564ea82c313d944463ca86b78eee1ada887c1b9028d443615b811902420222747ce851d1e0fc474c510b838214cc0f25109815a08aa186c3530619441e1a9862b061944162b880a10425440e285854ea203165c2c98502a1ff110c23b44d38d3a134a87ec961014e29e287dc9ff178211bc5e450f988de11b45f54f419e8204d40988dfa9e83395c0978e049d5b36dc75681311e8143de08d8464a1eb06040c581408e671ddc39946cd8eee1b32879c5a90b4e1a02878c2e10bad43be39a86cf8e361b3a876c4ef09e218da875c4e709d218da834c53d20d10d7e344834b03660cb41af50e98d160d72873c4bb0d26104c267437b86ca14441bd50e58b660394081824b0e061b1a871c36f0992131c1d950e18262040a381c7c10e05437e2bd8c0ea1bb06e486dc0bd01c143660fa81ed1df5402e28b8513203105260a490090a2a411a0a4c50f0a22402a0a2c1450306052286bc0f308690a661a78298a1ab1acc39650b7869642da869c03706f543461b7805f018e0eca867c29d20d14336209840d12dd432e38e86ff8fa21bfa864c18703320382863c77b0db31f2436c50c588e20232312c6270c4a140a0f3c1c103cd41a60e09068a18715b41f283e1004a18b428150c18a36155a85fc14f08fd001e26480c7000d42f625d81b3216e133c85dc7250f031e0c3c050b9869e0b0c85bc1b306c142d60dc8140a167188c0a882f2a1630d4c31990af8b121a02856c4c506a618d434050ab8b9a03cc13250a984ee039408250a785b60b245a650a58a1a0732851c52b00a60e6a850c09d09ea13cc277821502b600b284fc06f0deb1bb4359c7c30d651a8e35186f503b542761f88fc0a13718ac340475d8eba1f443685095a12a3d021bbc36506ed0dfe1b2837ea13306d40a147998f661e6284bc5fd024a0ad284ac21d1fa11d0e3a187c10e55424e7e882231cad424628a804106fd423e2e5863504cd42360738104a11717f40928464a113069c0bf84cd0dbe1f443bc50878dde1b2e3ce86caa10b05fc3b787c90dc1420e08885ed0276185c3dac6d50f061ef2046c34f021e17bc14d86170e1e1f443da408b811a004404550818986134a83ec37120f941fe29982a300c207a2816d02d07ea0ff4810502da05a0fe480d507d8ae202841f250758c660c22382c7030f821ea2203d0750de9001e2cc84068007001c0018704a0f716cc12546fb8992101a357c6af0df51cfe3bb873ea0f3198c2d287cf0fa21e7a83bc7c10e851cde3518736a0eb1f043c747458e721d123abc11b03391aa635487568f23001c000852707311a9635287908e131aa438447398d4a1ce2382c563079d1bde37b87c30e0941ce3e186f6a0e31f0437a506f8efe1b063d186c08247047c091802ca0db048408e802ca0d7045c08a802ca0d301940f45067898a0f4420350658e261f443e2506386960d7a160c0a701a10af616082d3057a0b3c55c42c185822d4c15f8ad085830b0416b8aaea0c32864606846d180d3dd60aa815907cd3dae7ba8f6b04fa09b47bf4f7584f23dd27b5cf6b1eeb0a0c1388f749ed73dac13a8fa6a0bf2f142098960a0bb19b4335805d00c206721bcc36506f1416e01a803f007635fa82cc1b306b9) (ReplayFast.packedGroup 6 0x11c48e8524182ae0ce40ba523f86a6055c0ce5205818a1634902523d82ae0c3260fc95f081e2eaa4c3cc1f081e261a91dc693247315ec9104b318422164459852378b32031c204523582aa46660609198a42f044c90b523388262faa8c4c1b303fe0c54311815123120bd4918c7150e3d08a68658228a20f0cf4883522f83664622916c62302a21c4c17a51b58c4646d2915cbeb12d6103c5e951f382ae444a38bc71702dd157e3c491f28abb1574272855ea45310a4232522780960772912c56f0425488e07e81a102d9488630d8642a43f1c5c0b6521d823a0ac290dc12508cd486608d8466a26b133489a8640a42f17cc14c5109814e442290ac15d03391c5e36d8716a427186c3d687cb0c85484608d90bca41f10a48454b3b8d4a1cb2528ca51167547268e4836094a312c4528520da236020a5a3d135099929465288b3a96830cac8fe4a51895e294459d4b318ae21bea590c1bd09a529465288b21034a2d1c8d0871f0f3a1c9438d868b065e2cc41c084991682053c30d864108fa1744905c41d087d482638d814f0c3605fc223847ca40f41a41e25205874210227a5c21b1e95480e1ce83bca40337940f78daaa3ff1dbc3bd51fda0c605bc36d8724a39f473c1bf51fb82a605d28fcc1df04b600b28fbc5c70bfd1a9e086810b04961c2435351f582a6055401651f38f3e168a883c157220d47c60da90f502e947be2fa8680a3db171c34051eb8b0e08a28f4c54f23cf1a9437651e58e4a1e0426851e38c660c328d0c32f2341478633b8238a3bf1a2426751c5865e47128eec14d0c3a0bd23abc4c70ead476e34591d9a0c6475e32191d58f3a1c7a8e9c381078d461e0d991868f4b1e942d151d189a2458c09d51bf8d2a46fa8e7c6f30e69473683784d0a3970d748e4d179027547160d291c4a18f18d424840d7834e104c05390e7218e1dfc0be86c101ad471e2148490a38b104c8c351c382320ad28e0d0632316035a8dfd19122fe168a36bc76d0dad1f3636e87cca37b3d64718c2231c6146ee0a8862305e946e671a82231ec146de1c083bea36b054423f51b389620d228d8c38107d946be0c28193028146b608c82b6a35714cc8d4c05903cd469e2c785aaa34b14cc0f351a3822204ea8d0c68b20c5467e29e83b0a33b0634070519b8c3611fa3e5c71b0f95437604090dca18f069c863519987aa028a8cbc3d1000d46561ce84090cee119a8c9c1a7099d46460d2918f8d2a418a8c6c1bd2101462e3618724a3131a5c83150c7a1ce431c0b751878d2e460c8315185828a04641735183a176133a8c0c51b0ab516963d085a4a2ff1c9c3d3517d80a645ee350872a8f4b1e9426851798daa1c928bbd11b010d45d626787a58f021e928b9c587045545c629991188d8b036436285a4a2df1aa4398516d8c3611f28b5c59d048545a60c98146a277133432191358f3a1dea898d06f01b1449e0dd9080a23f04640a1511b80aa015c0ce46ab8d561b9a886c17f0f15442606b85a30d8b1b143d350e98b1a1022870c01b0105434e28a914ea18b06d40a050c3836a458285fc58d0b5542f61ce8466a173186c3d650af815e0362854c0f30b9a099a844c1c1224d420e0e2911aa0b312ec84449df86aa443245ac1c1223d201623790828ff300cc870408d859a02323eac34b21791f4e16690c48583068c16047d1898a44ea3e7c35722691f2631390ae8f8f1fe445a47c3838244c21a8c35122111f0640289de8f730d2c87447b386ca434a3d6c4bd217d1e8e34b90b88f070dc48614777808242a21b0c34b06c108a61a88228899f12ec267439586ce0e521cdc36707350a6e1a7829a84570d4411543cf86d20f3a3b9c34b20b10d761a5835c86b70d2c1ad435986960d62394c04106f110961b58424872f0d9c1cb439986ce0e62210c36b0841108e1b5842288f712f423d447f897a11fa23cc4bd08f11b8e39486e28e4f1ca439347198e521c62362c7290d8905fe3c1817e8db71e0c36d471b8f061dca361c7830d851b563c186d4801f1c6c00746f38e361bca35dc71b0d751ae638d86b88e1b1c6c38646ab8eee1aaa3a7c7770e9d1d663bb87588f431e8c3d047018f461c023afc7b90ebd1e763e487c68edf1f243b747158f921c523c4c7d10f111ab63e886ac8edb1f443b647138fa21c4a387c7d10e1d1e363ce87ac8ed31e743b4474b8f661d2a3b3c7c30ecd1d263e187488f0f1f043c346a18f821a823a9c7c10ea5198e3e986628f171f5433147898f9e198a271c78909c51e1e3c384e28dd31e3427146e78f16138a0bfc6e702fd1b96372817e8dc71ba40bf46df8dc605fa356c6df02fd003e356800e8d571aac00746a78d4e003a350c6a1001d0bc61a682f085e70d3417942f5869a0bd2240c4bd090111f625e847c88a712fc2294457897e115a228c4bf08a1115625f8454879b0da41e6442786d6109a266c4bb099945260e19148a27f06cc89f513786a644da269c4c309a544660e09118a1ef131c87b51238386448a889c3532225433e29e90cea1cf06c487351678d2e42da86bc5cd21ad42461b29090a11f071484750b3869a42ca851c367214541d61a9907484730d5c11c440b8992102a106c1c3041908460e18210841f070c107438f86da0e3a1f4c37107d10f8e1b883e287c30dc41f0440589921012201c4c90805102626484088567)) (q (ReplayFast.packedGroup 6 0x1e1a9a5c1b30d2e0d8485d913ea6930fb425b5347898e132429485271936441465353458c0e352a8e6c40f015e06c48e680d8a687131c26485290a4e348e66291051a454d0626384c9199e441469d533f80b2022299ec4c7099233748828d449aef131c5ee8381180d32de1118cb6991b32341118d76a23b005488e4bdb97b210345ed51dd80a614ac1cc477188e2306a38ccc0f09662a322dcc5b30d9e14541b282770eee03942ec85d70342053c2dc824d049611f4191810f0ee21dd438887190dc6497c02791dca56f130c26384c508de4ada99dc2e110094ce602d90e2a66f131c264805b076e0eb299ac4c7098a13241f183e100464cce27b8434991f323c39a533180820dfc39a86cf04e6040a997c4c509924cb6050857107d14cae2e18266a2ab13948aa5329a4c62faa059c40d142d02c605880b30d414c9e17b8342a64b0a5c175531b898e1314985531985ee0d028f5c1ed24f1451e07285b30a2e00fc08191470bb1260605a91ea92ff131c264897f2632306498d840f13014c8e23a93218ece1cb298fc4c30992131c4b28bd9081e2f3285bc697216e08a605a858704514c762068bf4a637131c0cd818901c202045ed45a58b4a0d8298cc19b098e0624264840d08262f3498c897c92ff066c26184c70312132460b8c2708222f644bf93198102038298bc69506b516962d28722a62b475432052558986131c2389254a6271e343c942e5853a0b92988c46f167d4c3e26384c501c6039c0728c8318d2173421a530d990631a4985c37321ad4c2614b824aa60f0a140e64c6198f24414630530580b60eb2322c6890c894c0e0408242a60318d40b1830ca5ff0cbc19189e0a3b31a2c30d91d88b7316e430e824c908b185442284cca33f01948cf52618676444a8ced26114f5426e34c909a96772cec2a64989830246724c1c98913051d663668759020611bc21252fd80a6076a97dc53320e54be611681e69b7308646dc4d9d84ea0a146ce52f78b6e16ec17952f58a620eba979c4f704254bc617b8b52a5df1d6438552ed8cee16aa975c60708e54ba611692e7842213bc0f352e58ae20f9a970c22d04214b6617b8266a4a3024c2b183cea44f15dc27151cf809a0e62839c29d03d1362e29492269a57149c2a74c95853a0992647c6cf020531ee2f1865498e717f49284c6787560ecc02d83c698c700ec01a8d8a98b741cc37641d383a64b846374ab9864617620e9cc731a56074c28c804318be319c62d8c6b01ca09cc0f581cd0de21b3496c41d398e634ac6338c5b03a64b9464a41d384e6039428c804306ca317c1a983570b66323c8e781cd0436318c63d820d0ac6023c1bf81d315714b9614692dd86aa0b9a37bc5170b66073412587030dd51aae35586eb039a136426a824b0dee0762355d0710e064b720e9c1d303aa1aaa971c6ad0e3947f60d291fc884f03a42dd8426a5c3088464752df8e4e1efa374c24d0e1a1ba204ac69106c1013e04a804f001d4b760ec84dd04954b6e2f28346a5231a843634d2ba52214642898d2aa58b0dfc8b78424a523316c9488c7318be010c0f5827b25894b66081813319094a46635835306aa0d5c6478221043631bc6318287041a008c1304c5f8cfe19b462f92908f23149c2cf854c8e8b01bc888854c80070fc400187450f2131ee63192c318f54b5e293854ca5ab1d141e752d381ce040a968c03706fe435403752cf86ae08f2966c59d0a994b2e0268070a59313dc2f452c780864b168e781cca5870d4c1ab92c18ae2028410a52b1a3ce1532924d061180649245084c5fa562317a95fc011071d4af62b383cea577286495cd2b916c94186220906108d611bc50a52b9858a0b345d152b788e2308a954c50904ee4aa295ac42525671aa439e51e98a1a47a4852498988de11c44bf498393062494236898892332464163891aa55316cc95452b186aa0d5c88552af826a01c2956c52707294aae02d83b0a553181c2eb529186ae4a42953c35306aa4a9607985cd04d14a8e1dd92a1808a0e3a94fc5b301ca4a7c125870b0e061b343d490f1a1e2040a94fc2c905964a7608191470bad4a6e5248a470632294a94cc527009a0e6a843c03f0206421c0e651038a4e440a94bc04306f14a5629883b0a52716ec074842499ab04cc0814c5f99aa088c62f52918b5608fa0c3c195030e0502947c35506ae4a3602c81e2a5170ca43dc5289869a18743c452878d2a47060d791c0a3db172c8f652858c3a190a941cec5050a3f1a12cc25901ea170414852818bb61784880527f8316124293ec11b028149ee01a81f50a2e09f437ac0710dea073293cc04b006e01c493bd0d506f144d63449134816f02dc05c802c82a705540a9927580f601d40165273858249c68c58360a4df053430e82f2a4db17ec15c45f38be6044c14d4717829a0c8c38b91dca4d711c42368c2ea4d341b401682510569499e2f782cd0c2549966e481311d8d498e5f7840d17a549862068a80940711c423584611405497e166810f0bde0a6a86fd0df1815497621c8490a4b715247ea5259a4b23f543059056a4b3181c3078fd6a4af281c92ad0f917b1494e12891c2a4a3049423451d1835a4742927c1ad027549369268bdd08e2280a926c46b08da282a925c5ed0c294926238906081db03c4076819ca48f10c425b524588521182921c68f035a) (ReplayFast.packedGroup 6 0x9cc1428f889db73b9413a8eb89d6f3adc13a82731db53ade75b82851f053af67778f93050a3af2777c27504e63bba998c191031e4c468f682669023132405e819c901f203c4088502922706940d781ab122528468308c0308e2284261cc46b187123d647a846d12094c262c88502a55319c437d4b41834e1a5c5a047d58d2e1f5290ac57b0d0e168a8a8c09f09160f9a881c1b90fa249d487cc4c5242935de0db90da9a3b053c68e4d2f834e05b268ec1a702dd33b616382c5146130e6347924a97af1e14393916694070fc45fd461f9aa24cbc6764051887a0142306cc830446358a028c05118b902c6221929280a331dc2858c610b6a0e442a0804106fe1cd436786f31a3a43e41de80512636170c05880e301ce35dc07c90a503ee342c14e860585120992058c50b00820dfc39686a50b6a31841c8837d04d602c40e3910281634c6c0cb84c3031219e4501405198c20e442a090f9077a347463b850b00820dfc39887690e6a1b3c39580b106fa02c4630827300a102c60718d2f21c5014661c87530e6e0d9c04884c70972131421c8cf9088643fc1ca839b08ea2f5c21286050162014430f860ca1f3347463b850b21f2435c67d50f99a3a16d463b850b2636357c073837d04d609ec9af8d0e94074d7c0a18a03140d438e07380e519f1435e07293309aef041c07f826b01c603946978cf90b86099413d829d1a1534be26384c50b8210d268ecc770a1601041bf872d0d4a34bc6bb81290122152c2a682e11a1e3314644821f1a3935de6978d550b3e35ba697cc610722130c2a08d2f077a43e2697cc610722130c26385411a5e0ef45ec4d2f898e15042388bdd07220ef2691c3bd010d31de63b82231a5d33662e185e898cb086c6324cd5845a0bdc8d484ef041d332e13d81cc998b0a3417645b58b6a333a61bca87070229ea2daccd50b6a348c66245b598ba010c2858cd518c230dc1b380910986131c25c84c906fe1cac39a87310e5a1cdc3a986cf0f1a1da43528d7719b23334221842508462f345ec839b0b6a187c05880511996183607f90ff0c1a053c0d3817f0d5a1e2c3bc83f7099d336626384c506e6435c21c8cd89aef131c26280e701ca33349858cbe9997335404884c3098e132492a854b1aee2f345ec840d199535de26190f899ab31841c8854119aa0ef266cccbf2552337266acc61087a335421b8cd91aed348e63084c7087a33545ee843719b3110c666470581ca16cc38292a899ab33743038cce9987131c2648d22997b26bc23589b698c3318465e82231a8132f626484c7220a31841118cd88a87039c66a40918a4614a4293809126c24ce462e85290a4e02449b085430a46331c139827b26124c44660409183f20242350c435087d0246294852701224c242a184df84e63172048d35700d2150c13585270a52148c0cb84c7031213242a080911982051c09a91510c1e282c99e85c309be44141e183811431137e0cb8679198e0adc871801d04c902469ab80690a4e14a40cb818918ba04c40a08091267a181c4db409198ba150c2e182810a52149c98d936518ba039c9ab81310066150c13584df0a46131c2649341220a438c9b18cc3009200743588c610d42099c04882f719794d06663829d04ca00748395309898e13249b4515184fa150e29385290a864d028a7c045267d1ebe0fc81cc8a87149c2948543267a1ebc8a793428f5f317421b91510a4e14a42a1933d0c0e135426e85d70f5e1b349b280e726e145462a193670a4e14a4291930918ba04c48a8843f26c24cdc663931180b241ca8a7c60709aa13748a75309898e13141b990d718ba454629385290a864cf430384d509ba175c3d487030a4604c49b0915126864cdc6638cf32232039498451518c0e135426e91508a87149c29484d509ba148c26384c50a864d941b990d7087617049a39343086a0104071801d06fe0df4871872b0262331c6258cf30e064dba2a1d36d0a8604a49888a508a87150c9ba85290a4e4d8426a803503f2073437886cd0d6e01c40059372a6eb4d9c293852909ba148c99b8cc722320164839829719e603a4125870b0d9a4dce62e9371807e040a9b6c54326ce149c29484d509ba148c144828d268e00fc073936d02061b1c36587030dde07340fc9361266e331c679936fa61244629b6c13126c24cdc68c821f18c1150e9b385270a52135426e84c3098e13249a1934701ce01041be837f0e561cd43a986cf084a0414236846f0a860a342f28c33066e34648828cc28a8719f433584c30a824dbc2a1936ca6df130c556536d8b562d0a9b5c72f0f3215f29b3d36718b9453e021914ea6cf14a42938cc12682183c0cb84c7031213142648133028620649b380e701ca4d9486b936999e6441465f5367832e06240a185270a524d0466081330c1e130c2638a27141613541be9343070241829b2c4c7099233348828d38a6c7438c0248070a6c3131c2648c4b220a31029afc29d05cd330626384c91a0a44146604c61898e1324630535da0e21ac29adc1ef03f231028a6c5d90086453237ac04b0de94c4626184c71393272498889cc939311ac23889c8996f0a741314c5d996e31729acccaf2616327a9abc5290a4e4d029aac5b10bad33ae111821919d54d4e1f891dc95730c6c55c53518a52012c0f981daa69f142c1bf534d869e17bc3c445678ace))) (q (q (ReplayFast.packedGroup 6 0x6ac0d2899a953f2a7c18c832f14c52a7e5c48317153d525e079843ea92b186c0a7847c94b32964162899ca78f4f1c1345493835606944ce5229a45212daa48cced16d951c6a388c10a91f19a484053cb8a6a4f2aa07d3f9281d519e0c58193014641aa10ac67f0cfa15ac10a946701320672a46c40f1719077602981dc8bbb1a1423884cc863b1774149431b86360c7453b543b8d2250eaa45d3fb249924a618c832f12514a2e2ea8685035e0b4c945924ba5be492aa44c2811dc924ae0d581a11255521e7e186071f8d41067e090410c1240f2a42c1b309a1520e9e3802c81a7034c2675449849e512418553bba7764202a40c5ef058e4e8aa3fc41317412466a3f891905be0b344a8547f92be24941628956a8fb126435054138cee504c98449838252260a3e6c6710cee1f324c6c991058e2632a1dc6851771281ea1d8a06a78f19fc33e80eb278d51ee99590a9087d519e04e9466a8f3250489f8812a8ef1a441ae4c2d94e22dd41918bb8984f309c549831914bd309e9ec8317170128be18c8a5c944b30b46138a25145d309e238846f184d28962358a24a8eb14d41d95473817a10125dac68f0d222ed275fc2751d7d51c62068bfca7471a449d153a58d224e92a37c04d00963c62a36c1b3034e06b44c8546b896e51a621b8490a8cf15ac10a5465a436493292bc5350755166e272859aa49b493492b53fba8124fea189c313064e0ca4534546393ee068453854478b86511aa30c8cb118a11ac460545f88d62c42a2ec46b1781516e2358b8ea8b32e845cf840d1731166e273859aa8af17bc5b454558ad20f929f0d3e11271514e00880130191514607782f904c1513e02f83aea89b15ac1085391a7064e42a25c09d0339498612792612893062c15a5447a80e10faa22c125280e0ae2a11c589041e084419d809d2845510e0c6830ea883006c1d7543f8ad6083aa1ec7610e4950ee2068a00a87317742e754378bca1952a1ac5930b2e19dc1b994072202070415c543398ce0ef2a18c253285150be2968558a8030b8ca00542d8362103c268542b85a22942844c67f0ce219f433b89d32112070c0e2941ea8530ad4159812103cd509e0af8210a83f507c15c542588561192a11c5890ce20c2c18681c504ae084401389d2a84310dc87b541f83160c3aa0ec1570672093c185541b8382071415954198ce219a432a54178ede198aa0ac52d0aad487e9378323029a487aa09c39d27ed4c262ca9308a823174421f540fa812140aa06c163068d502e33886770856177c2e7540986e60dbc2305407838a0dcc2e68502a80b0b1c9c45403a1160baaa00c25323854ffe311815108f94ff62e6843ea7f7048c23353f9885643da9fbc42b08c14fd6215908aa7e706ec26953f1834e24aa9f7c11b24514fb604c82108f9b12440c5846882db186c0a786410f9a05b29f5c11123951b8638a86e0968f2d1c94253e985ee083a589cb15081e2c4a9f3c68f09a14f961279096a7c7049415c53e189964d9a322c1a10d0a11c45a38644a7bf11b457e53dd84d20a429edc05b08094e7e9cf8be8a7b30cbc89f53d7849e49828c1c24f24c2062c15c47738d2e460c3b953d58bda11529e9c52723d14446026911125ad09561488255068d4f462f782cd0c2d4f3e1c293cd8bce14829e5c39d0b354f262f383890a414f1e077819ca78b039c21253c388e21a3c09d87b50c294f06021803b1cf14efe09282b6a77b010c0e6506f806a00ec6cc40d3a0de034a97ec52b25f94eee0c18466a743060c8404dbf81de4e823dcc1a5065e1ee26d1c76f0e3d36766ce8da304e636fa9dcc2f7052131ee338866918f54ede21c908a98634e9c03285991f2530b66188a3508da30b29dac2f7068d250634891ca9277250449d93b3881a24fa9d8c2e113f14ebe03081e8a5b30a2c96c51cb8356472a9d6d0a905714eae2bd8bcaa753058c18753a780ca079a203c52926a2101c2a653a583564e8e1ae92df0c2d4e8617c8266a73f11c45f7539d84224e6e009801b01114e662f7810f22194e5e02c805705714e5634781ad08e2134237cc6f90e7e428a9c9c46f23454e4609e8466a3cb06cc8f2538f85fa084a89fd13f21761dca8f2c69723ca1dca888d11100dd4e363049054a71703b421a53898bde185a9c3c3b900b64bd2948d29102094d769ae806ea70b06dc0ba538380b60eba9c0c5b301ca09329bfcb3b06fd076614b81d8a6fb2b4c19b8a3aa6f7039483d5379803608429bbc09d042149ce0d79272a53f09fc94f51f9838a47e237bc2750ded4a3e171911e916b4a3c45a50e584ee4392998c0ef26614dd60d384cc8f5f14343d74ccb807e332a382c2770e09426e1a9909aa6e700f41bf47918a0e1e4206bc33701ad1f4e34787d2a6e30cac8c84d8b83e6362a631c04318c549be191926ea34306948d051df834e477a3e7c6330f9d1dce34b877299a702f487445b58b6a334a9b7d36f26e2229418b883aa6e30c641978824a6df227445b8323104d4db61a193698692055c187536795ca103c574536589060f9a9b1c3d50182101290dc5fd24354d5e296852f0d014be629992f8a547147495142998bde0a625e7cbe112ce103c5e753478cee19c42e789d2a687018c1d653418ad20fa27c9c535075d3e2602f819c9f070a041388eba817306dc05c819c9ddf14a40ed4edb9db6) (ReplayFast.packedGroup 6 0x509c618807701024b1c2c6867f0ce219f433486770caa0a1c87994e528ea0ef47b0836d0b1616243388677279e10dc2e7934729c3203c47a8816901f203c409846f11e1203e238846b101d33b6aa18f4e8b2f53ec6188ced2a7219dc2cb94e12432129425795252a7e3d82a70cced18620114044805900ae54422cbc23f0cd230c467686770b2e5494a709391231a3d84257953fa9ce46f2a70c66919da5494a7085970b2619dc8c6855d2a7d46f671891bd04323a5aa9fd4c92a7e3d82a79c48702c950e6252924c99db53ec2f28ceca48741440f78f2e99db19dc6188ced07765384334918d01020aec03486710caa0c44a72951105d6042411f836d095e4f3c21b9439220249249214e2b8446086c7154ced8ce219a4676852d2182195461894e1010219dca0a94e52a220bac274811d0d4133b6676867729c230c403b808129ca53caaa7c1fb2a9b1bf4390554b83de4982aa1c2212a8555262b483e0aa8f088c10d8e36aa8b237c46e91009ecb3d9475155438446086c714554183de3a52a98c59f297951e678681ef1ff5490ea9894791006516492188aeaa7f0baca22924caa7b17941495445a88a422aa2ed45d1789005e00b801f011154ee7ec94d924c154e602d8f92aa6f04f40ce4afb960a2bec23789b2aa6b0e7490d543984a650e2a98c905269622caa79d475077953667fa81ef1e1150de78381ef1fd545e609d917906b14b1e02c94fca4c314649634f0f9ffa07bc7874dc79c2a07bc73b4c31a9e65274a98910f164219dc2d3858f0b1609ac0658dc718620adc3e08da729c63bfc7e894d91b8930c633b8c310a6e486c930924d287e3d868dc8f609b8f53cc2d3858b0b1e0f149d3949d2a62443c06586710cd250dc33b82b70f82163c135833b0ca650fc6e35531a93a42d4a7982eb2a620aec590858b293a5444618921b249a12bca99cb8b26962f12a98d4f30b4e163c2c5949d078a4e9ca88d51105d554be16e8a30aa275374a8a55118ce219a433b951105720a1c32a550d837a436a5b6d50d05860b745b65511aa220baa29bc53703c952d6a8994b69b9f3c240f68dcea2eb52d45db45a38d2645d42d1552d95862b841638ab0a7bf2b0c57082df135132f665e847127bd54ae10d8f42aa5344945824e31843638c2a6ed4dd1b05549e10f8e38aa431434026909eaa230a2415c550f95da2b141638ab2a9e75484a8780cb0cee5384a92951104d653cc1118d86a9e75364a795521aa425496118823eaa47548c0fa81eb1b65548e6e481ed1e055486a8794e11e8a19dca884f459cb608647a254dd84465372a67cded03de36baa13c6710cd215aca1f833b299e509a6c1c2231b0553760f694dcaa3f3ca40f68de6aa3b086477a551b9bde07b47975519958a1f54574551795d62ba42068ae49ec33d8410c8e9eaa1f538433b950f19d95456a8a8f3303da37c2a8ac1f903de36caa87d49d050e08fc15c80bb2a1e0baa5bacad715ba103456f4a6394c62dd2a89d17f29455446a4e823f056e02ec3e0950f83720382a56cac3065628f28c7d4ad231d54365db82cb16a1542e5668ab7058e2c12503ca07141152cea598bc6a95b45fca5652bd812e4af27a6ce6904323d32a84c1ed1c414d761758da69ecf012c9ae4dc79b8e3d9ca6d94f4aa0f36040f78d969ecf143428b8ea504323d9a780cf0105d5541628a837caa072b9c23689aaaa0326ac57682df1589532e14a8f01853a0a4a6e3d4cb1b9136c628690569b4f3c046d381f703d636c26d3cda71b8d3c060fa81f903da3c02a7fc50d0a26146480a54fd8a6e079aa7dc599047d53e629b823503cd369e0f78da6a9ef07bc8f4546385d6518aa7acf0329e7086c77954db83da536aa78c5b30bb11a8624d86a0a9df0adc3e04dd18b6217626d4d4ef1ba207bc6d454ef83da07e478554ed8e860f3aa6cc1ed29b153ae6e281ed1dfd33b63388ceca98b0c5ca6254e995c22b742358ad8a9cf2f14a2e93289b57539c0fa8daaa9cf3bf40f68dc2a9cb0bac14393e2a403537c9004dab83d636aaa4dd49b1791538e5708add08e226a2a70c235047d537e0fc81ed1e4d360e10d8d8293b30b1c4ec54dd843638327b2c2191ec936e66dc8d98a9b7012c84f54ab8ad6083ca558502a373086c8dc54d98096535e289909f806a427c0e654d59ea6085c7ed5483838a520aa69c04d0096385aa68c04121a5533e1448654a99b144c0e64073806a01ca5bacb7514e1532e10d8db69e7b086c79e54c98bc61482a31d3c70521297652e8a6b063e2dba5c4cb8928c5531e4f7811117352dd618f8b7494bb0cac18a8a5ca98b05348fe54c3859a2d3aa60cff7297f088c7344a5984463f524c6c98d14b11e9634981ad0f4951b60d582df296d518ea369462a97b088c7354f4f9cda08647a754bb8cd24632a48c31f16e12996195831514c9263616f898c99db19a4a1b49dd99da524416f89dc971b2e445c68b92a9730fc445f54398ce219dca1c54b78d2a0d82a5acbad08de27daa2bc5ed28ad52ce2068bbea9630b1c16f89d6a95f039437b54ad8d2a168a5c6c40d171952ae19d8257284d52a634987a4a94f06cc34b84d1217648baa52c7a10b41298e195831514c5528e34a85a0a94304c4761549f8d2a16848bf918ea84f44dca139112a93b060c0c980e0a93711c44ff549986de0db41df4b89a8da)) (q (ReplayFast.packedGroup 6 0x12f425f842098af016497c47bb897e12ec09884752b0a1d4c3b2465f8cbe34c465c87bb1aca1d323ddc7bb2af635e23a8c06f0d721d423ddc65f1a62147465c87bb18ae00cc26084bb1af61d0439d86b90e9610542ce855d22660ed466d8d711a8604c40f692ca9af71eec62b865f1a62130425f95810cbe34c428e84bf155e156c66d85312146350a3ddc65f1a6212fc25d80450f761d1c3a687370ed255f49568d79077635ea956c7bb0e8e1cdcabe874d0ed2197c6988045097e12ec64b8d43076e35eeabf8088992f130425f92ac8f77197c69884c1097610542ce957b1af219861dd855c8cbf32e426084bf09764c8c6b887290e621cb43b4874908e610546bd86610cbe195c2a086130f761e8464b82230b414c8e65c8d71097e12ec39481332645561e0fb8cca9af735ec6bc43cd81260f326b2c6a92b0a10dc6b25585897a12fc0738422ab030ed4ac0557b898212ecabd55838d3a42faac0cd43009a0e5aabfc12908ea35c2abec4c1097e012402d83971a85558e26084bb2ac555ee20a8d7b8b3e35eaabcc5bb049555de03a910eaaeb0ed41f59472aae71a4c267477383661dcaab8c961178a103c5df52c1a87e4b0437d533b835201ac99d52e581424b92ab7c0650a7a0ebaab6c5f908cd55ae1b9842d0185489617f9224aad313bc273855aaacf47b413155658b9217143405563a52e556c20a55618a6607a2832d06505e9557e4ff896100d62b52aaec41b2ab71d2c39745bf8b7e16f4340524b835e1a449258360aab3068c19b80a702dd4bbe2d980e920f64bbc21255578c560c3aaaac1af2aa30cb48315109834644228b9c1af062a418a687c0b522e534366878d0d033955162c381d106a154fe16f934a81b306bc06c552d8bda11bc30b552b873a42f4a92c1930811036693880d8a7ab044423793d489a31a4c2685181873a48da268c1b1082613427e9c2df22cd117e25a845e9eeb14c4673c51d0ab5117e2c686990b5602f46698d771fa6163437d84c90d3214c49558ce72302117a313c02507cd117e0db845f270a19543138f7488bf192c0b8868108be0672673d2a32586074ca92822319cd549610c81d2aa2306dc0704fd3817a334c2c68699036e16ac1dc80e09ee33dc413a8fd2aa1f116c03183b0aa030ce491e54e78a721a02a55c1c10471518e5a98238a3c3478415c546180be0eb2a1dd31520c5096627e84ff04b200b2a1cd439163a0cb45995439864a0ccc5cb5435810e015402d8408a86310449435425842608e2a11c3b100be1beaa00c05b010d4fe62b683e0a7ef19c433285aaa78f15442a98624a75b049490d908b0eb24eb29dfc01b07cd08a608c82ec820f08a4917405180a23232080c1b9028500160838005020128e618c8a38985b28ec569832315752a7e54f8c2ca74f06e40a98174a683046c0a1520980660dfa8f9c68f287524ae0d4892aa25f17d4a124bb58d1a2ed284ac5f527ed1ebe01a87ae9e7b17dca004c318bea4fe23cdc5fd277d1d6629e93a6867b0cf48f946a7897a4822350c0e70eb1178e08786a68b2f1a8433f86710cfa19dc2cb90f30ab9165e3cd8c310b2e3cf40dc911f0d42037425785e325411e6e334918d095e30c479e807500f6165c350867729f2277c77f9539169619dc90c909329d2425401294610c7209aca648efd29ce162c2c794ab0f35425633b921929d218e41358efd29ce163ca26879b8f363d1279ec5970d4230c433b939b002e3cf4022808900b2016c4ef93fb0f8250e48494f3d98621a8479e939b07da127c77f93409e7b19a48c68c310d42005c2cb86771dfe54e4a139093249a5024230842b2992274caa24eff8b32163411f4b5faa1e3bfc5af8ba29dff0b0c16e8b6496bf0b2c5a64b4baa5a2d7c16582dd169531ee7e781ef1dfd2d7e5af82c31729178e27485e3052a0a4419d93c698cf07dc0f58f2c8d4330c435083bb06da165c03b80810cee319c3e0941b29f20acc1298c7b279e274a63dc23f279e54fa633c6a11862165c334918d010212bc1db83bb0cee319c2c793cf086e1184a1192492129319e1db83bb0cee549421b8461212a554451246a18cee165c618808118f61f04a0d87c700ee19fc33e8c670a5a3cf46188597010231ec3e080770f8e319c1dc921b00fa19dca0d9269004613a42f186a0a0c307ac7894c678cee532463393bf212e422c09294fd04a650d279ed415225e163ca184c678cee506c1de94c90a6a319c2cc9431261131ee2578c7a9de754446084c7b8b2e30c4334918d00ee020431c826b01ba037ca7c906118f60ef4a64836f0a6a1e6c0e1823129551e6e3cd952a98f719dc2d3941509d2178c8499249277e31ec19d94628f37141caaa859f0f3615f471585652a963bca3cdc79b0e664a5c79e50619fa23ecc781906124c24a5c0f7872b1faa1cdc1dc90a31f71509ea809557284e2e8aaabc2dd05c227ba77ecfc303de3bf2aaace53043a3cfaaa2c23f2a4a5544aa255538d1e1332aa8d1bd1e8a167caa3553f8cee1f043e3941b0566094c8805095a12a395aa88cc0b08e2285aa7dce5304323cfaa13c2db1431165e2f28596a68f005400e80888b2f12bc61886710cd21954a7d85970cee2c842c693470b164e442c794271ec25176a2e8bc8a9f7165c2c79427268e30c4963867729ca2c849268f60a68f17942cb8b210b1e) (q (ReplayFast.packedGroup 6 0x62c1854d438d1634fe0a791fc9a7b02bca184d318bee0adc15c825305d911fe26791ff08fd34b60f281e309de4de2693c20d0132512a66dc2dd22cd335e338867d0cd24d5c860462188fa11ec31083ce9017202c404802c99a33344a158a1899a30b4c16f89c4996703a4abc4cad842e38e25c0c32d062a2e0264bc5110a16145482b4c8185ba4ec251aca3505b62eea63ac2db146d314e27784e70aad31461f88468984313cc2758556983b13d427685568aab13bc2738554982b070ca554c01a11641a25d4d21b0eb21e6a54ac3570d3a163c34048f984a20ac2461c51d0a620ed42ad47cda3ea05d23a6ce2b1ea6086473c46ab8a5215320ebc6ab0dd6002c83881d68e7306ac0d789228caf04641aa86810cae46b232dc11906aa17f43cd86810caf0ae417183052661190626384c9076a05ea2e0c41315e513461f88443179912ee221929888d353b494b442189a242eca5b41998516425a0bdc531075505860bd8199098212f4656849302f505760b0815c879b046c862417b879a066426084bd097630742e8865b02f6195c5fc84a1093e2a546108ba9065e50ea0ccc4690332170429184bb0c6210822e0c421093212fc25d8c0308d3124c210c199097a12fc25d84211846148c5f044219802128c0cc84bd0a462f0a1ffc64123aa51da0ccc3cd0f9a10840cc85c10b7a0ffc234839d18a632042324199982a10843e683cd0976066428f851b240618c624c8bc487ff305421087cd09060f4439c88f88333108460a83ff0f9a12e425d8199085223e41ce88c287ff0dcc1b8836f0c61066698483ff19ae18b428183db0df606643a68680982b10843e683cd097a12ec21c88f9073a2f82210c7cd097612fc25e842118451f363e6849318011f368408183030a465424987cc91e3058c31a830a8f7714c495547ab8a3616aa3aad2df0c251d36337845918291ce61ce8c968cbf16541d384088a4719a4333952a87ff13c427a83a719ad0f361e684930f550f361ff83cd087d0ffe3a687ab18ea12fc25d837307fe10a4478842f2612120c20143ff8e9a0ffc3d584bf09760e74210c49918050f3621b84bf09761d341ff83cd0cbe10843dd83b511f20e046014421898212fc1db83bb246e34f46b084210eaa1ce41ca90a30a4646a4668474d99b61d3426084bb11da23ac25f8c1707fe1eac1e68c7508520e1c1ef83b50f7735a46288d610f7632ca0aec15d0059336e3d584bb098212fc66d8c168e9b130425d84bf182e0ffc3d58c750e9a336e214843e8e9b130425d88ed11d612fc60b83b7008a0f7e2149095248a118c33785f90316048c28183df09210ffe26084bb17a21eac1ff84290e99335e984840308120f6c0c9956d0a0532d62c6942e87ff12fc25d83ff17b132060c58193255212421ffc7ab11f2320433b867107fe49fc2324c8199021eac0c986fb07a2325e25d8bc4990323e41d3836f0f5631d425d84650cde17d460a86fb07b6230c2814c15831a100424848f988c611840c9867708111eae25d84bd182a23e42608c1d097e308c47d87ab18ea325c64094132a4a118a64bcc1518a712f425d8be0982b300426084bd094630545fb435da3ae0d7260acc1509461eac23084bd18a530563d586672102060c23184bd09463054629c39d1785305626084bd17ed189e31385028f5730543d58c01897a12fc2518c00982b13046298c750f56305464b839d097a32b62518bf6992f325c26984370aae0ef264bc4c1097a060c0c284670cee128c6564c15992e420433484c1097a128c60a912d0746064c656c40917ed305627884ef098212f425f8c15086a0e7c01183e70805325e26084bd097e060c0c2912d182a32461cf85950811314e3d587cd894612f45e147ab897a12ec5f084bb097a23e42608c1d097e308c1b98c751902504c2048193181255b485e86770bea100c1e9850288d3100c2028677032611a23c9c163218d18c63e684028c5b18b431885028ecf163437d4765817a10223a6c4bf09762f62239c52f0bea140a20ac22d0eb10f3623983cd0b3e197c26084bb0e9a357421087550e9210523a6c65f0c0e0f342cf85091a621d943b487670ea61e4c3d584210a9613742eb8285195911ce32f83cd0b3e130425d874d0cbe0f3423984371a4d11ce2848cda879b197c1e6850919ae34b21e6cd6d08e6197c698876520ee32441e683eb1a991dae3a5873a88e735b46a18c750cbe12fc25d860708e61d9439b8c971a7e1dac62983b725411dae32f84bf0976181c239876b0de635c465a4d439a5a197c2848cd7996a01046b28d6c9903130425e84bf0976308c1ce8c1c98eb35d432f8c8118e91d3620a874d0ed234c2643c05b076e0222640ccd7097a12fc1c28389190e1d4c2108c81178210a45e14c87897e12ec3b292eb190d335e11184c10976335c37586f10e6e1d3c64b84171a7e032c0678c5319d301141db940099af088c26084bb19ae1d1c6a1841699af139c83b83cd1a9a335c1428cb499af00ec852821903de33a466b80a125c135d663a851d1917322c1118d749a6312fc25d92ea98eb34c463a82231a59336e66d84c10976167c20a4d65897e12ec3038d6506fd35c614287ae9acb4c8423943cd898212f41e64d43882a032c8b54d319a6245acab14d318196141426084bb082e336eaad837699730a14a6644218b62) (ReplayFast.packedGroup 6 0x3bae23884b11069234e25888388f630dbca04837106e6118c0c5866f0922059c46993492b1e00ac010802700321ec473ac4a310151ec63d884a303420dbca04867706e20dcc23181930816062c3378491069e060c33388e311aa234447284bd029e1a1430d84d3231a237c3f395a5015e4e62469c4a52b1e00ac01080270032234c6f1c4af1015234e257889791b611c4471488b8946238a443c081293121761a586a710b921ee89083be90bb1c948d048018962238a3e3c4a3094e20b23d8c36f06e6563c6398801112e11c444984a3110d159e195947689fb1a2c1ad44f386da0dc41f688d289d748c493741d7814e47f20e5c13306f903a68778378812f072c0748097004e13e41b68f610422089c454822d09d6088c7e8901103ae3cba275ce571cea387c0ebc2c705ba075a1b1c1910d01072e12284fd09d609ac2f486531f065302074c24509fa13ac074826b1f0617a432982731d9d03a627e84eb01d20a340e58de306da146480841cb8a26378a074c5e9095e21ea04bc37303962174445844f004e13e41b1836d09e60dbc1b8809720024014806901301d2145c2eb87a90e0632cc126829705de44641098f131ea214ac2b340978a32010c1b9885d1116113c01384f906c60db4279836f06e21f1c8009005201a404c07485d70f521ec43818cb3049a0a5c177911904263c4c04b8f508f8f0dcc42e837f0e561cd438187c690bb16ec2d9904c8f8f222c227802709f20d8c279836f06e20dcc8699035209a409c0748cb3049a0a5c177911904263cc47b1809780a6025c00741cb83961f1c84941cb9dd6072c42e4eeb9116378c1468a509bc737ac1b88fe506da3f6401384f91cd23d349708de29bd70884691c21f1d3d222e27e84eb04d609c413982751d9e569c77547c784da1f1c01384f904223d823e3c85d1a460914ac588a905861f1c44581eb06de0dc478f8f1907e23c923e3c2bb13461f1a691c85d048a37ac8a0958b004213cc0f482bb089e0db400c836f0f8e470c3338d230372020411d90812652480a6f5c02109e607a414b8f2d0a8237ac659870b0e664a5a7aec5192779075e28c804303ae4ef2796c85d1e130db401081f720c2403c97c8f51043640426f5c02106e6412497c8f5d0436412a6f1c093007a0d8c1b783731fe23f7c7678f0922be039c8be474387e24dcc3a1925090f3055c183484985060a04775480789fa13ac1b683730bd210fa280c24f05660ac43378d4c889f52642278501100e2124275949909e6156a424c8791092232e0f68f2c90f307e44244807a932212440394ce889f5264424909d089e201c0fb8dec900f0dc46ef836f1bb6526427584f30ab25684a5c8de2889f0dbc6ed949906e631cc4608deb089e21e46e282e31152201c46591c983561a448e4509da9320dbc1b98c73118221e41b695a9213a0b8c4548807119606ac34885ed06c21c843db94110c294276a4c95a910920dbc1b88fbd1f6a53ac8a0958b213a22faad4c1f51091569e32985e890f3526443c81c7109156962c2858310d721acac588d0ab4717ac2f6940911a5077629581dca20f19bc32a489b913631cc47b5085804e13e41089106889b0dbc1b89472888b1e2c222844d210a11f2ad0c36f06e25622acfcfe11fce0fc47f6559d85aa0b6442e4e2b881a168a0b4ce2b02d11b1634680af0822160c2a486c4ab370a940f4534986da0dc49a4550983f25422accc36f06e6043c08895979126565663988f2a50b15ec942490dab2a241c349890cab2b1a343478902ab271a342a4933aa953160ca5448a9915256461b6837107d9563e1b783732b1b046c2314c2186da0dbc61083bcab1716641b78371018e102aac4c58d080555eeabd8ae8a7734ee414a5585836a48faac0c2e105ba27f27e3cfc704f23fbaabfcb2d08e2270aaadd55b083155f69ec8a3caaf728fc9ec8aeeaaf3093c17655738a7217f49555563881a2b5aa95c3192509549624f83e8a9db027c1f454ab8b1a54e2a25c471021e0b349274927a7b2249aa22c2d9154d50ee2fe9444a8633bac13a8ebaa82719942e752c989ce4b2257acaf5081e2c0a9fcc0f321154f9e13d9260a7c7026404d8572a71b4e3482853b186ae02fc04f819c8ebb0444236813b0eba11429b2d0470e0a3e1a65ec42d087d2bee65e8afaa6472ba44d5847115d94bae08f8464a5830ecc27783e8a55f12dc956c483087d0e8e1b783a327ea140a954cb9f08d62e6a94ec47113694a6e285852926fd24ce49a82c712654576020915ca5331634a3a527f817a1d9a6b5c14f1ad5491688283bea40707dc81e4b1785962c5a8ffc1b127cd47be08c93aea2b7456c00251d78bfa4f8a8eac39d0ec944b6319830ea18f04d496541f1809607c2600cc01220907c60f892aea17715b424483e69eff02842b882109ea7006c1f14ec189124fe275ac00f0eb61092715c27505060a1475a416982d209cc1408f7e82d33b4c1388ec0826f02bc26087210e4a1b4c361817f026e05a40684d7b862e46426bcc58d075210226b5c1a72ae647fc23e431b841a03049604313a5360c4c18d8a5a990b35ac1118c849aeb0d4c1a34d7189e213a42ad4d6d898e47ba6b4d1ed04d135969b2843e9ac316c4073929c82f308cc0f340db817a52748ca40d581aa05e406d46e3869e043c3714d5d942a02ce0598a0e9a9b))))) (q (q (q (ReplayFast.packedGroup 6 0x20c42d18837034a214c47e91d9095e243a429c1a50fd602ec60a857f1042527c2a489050afe46fc3f5881f081a23ba41bc8210fd6207c4178833106e10348c345a390421fac40f88ab1162209c457840d034e168a427c7eb004a13ec40f83e91042070c1f684af09620e0441891bd171a088c4278837121e350c47e484f8d2a15ec41d8d3f120120c61888831109e209c18f889c909f0c5419588249097070c27c4845838620c49b78cec907b06bca5b4839838a07040e1818b031a478241ac8b706422272410c4a3104120c60e281c3060e0c240c68671182920b6a849506905738440f68d86905307ac7a248218fd6208405d94bb182920863f287eb0382070c253882111ba163c11c818509a520864108695114d208641587eb103e233c2088583015e029c8848221250e229a40fc0c70b3230523f5c7eb10d120560e191bc900f070c7b047eb895e12c44108873100e0d1c222886d10ce1fac40f88150446476240fc8670366069443784ab1041206e0f78e6a903306cc8c748158fd6219c3458d4310da1114a6288649017070c6764807838633b43f5c867062a0cb4192886510e61fac43148018d0e15ec31f47fd8d0e4a123f7c1c5052111160b184448fd707140e1833b226d1f9e2c9823881b31a4406c42998a920a623f1c25b061d1f6634793888f8f00649d347bda8e230323c9c943127a11ac49f470f8a32536a36ac0410a2a4a7a14cc1b3081a160c14c46d1845a08fa353c9cf0af62742308d19f0b4b55cc8d645878a5214340f7854e8acf011404344f38d164c541ad444f86522a4a226c1a7034a068c4ae4445838a070c31a830e86e7031c05e823c86e3148c85f436f92260d6214cc6950b49025e34b8566805702bc20791312859009e0bb9064804306aca5b40198032025c25788e280331114308837105320064ac78021110e225c3f591ff109e1e143938cdb1151008630880192b1e230200cc097095e006422284f3089e0dbc1b98463021250242f5806906e20a6404b81ad222a17442f2844d278500660158021004e0064405456797ae5212279c61109e50dc625280968533184404b844506de0dcc3e388f318e6563c4498815059a0a641b8890d120612cc41a85670daa1ef430b854910ad159eac7881503420dbc1b98c731126043c22286a686e3161c1b8927f11da0b34087849b11f612f443d8567047621c405a86ad029e054441a90851145159e38e84b3106a159c4544299ab1e20541b7837318e6224c166810f093623ec22287ef03520a6436886a7913604ea14cc7ef0d4e12f443d870f0d5a1f6414c8151048a0cf44514611812e129430884af11b5184630887930c22025c2578445089e01a422287e710d606c489891fe8f27025c3c98c212b4212bc3f3840f11a11e4e3f1840f082622fcad088c88c23025c3088887095e22ea308c0970f2618423f9c68f26e91f6641a887b0fde053c35386ac8f273aec73a88a9022211148e44615a2c6554a308c02b0042009c00c8de289f3360c6dc444d889a567441e444d86da206416b87fc86db0b541708a50812f201c1b68373012e10fc24984a70946174447288e311aa20b4342861b066e22a498a91a0812f025c226958f088a0db41b984f9122223dc430868f0bda2334227843f010217443f981b1099a1df43db861503ee184227cc09709f21e4c258884a8f2720043ec8793036622a23ecc2dd11511e4e34487930962568a3c9c44506da0dcc21f85d1108913e604b8689089a563c094826b088a0db41b984f9106220e440f8829089e10fc04085d111d21f6401f800503621b2c26687310efa0de43db8f09187113e619b8097034e111401384f906da0dc41b9843f0ba244d430d8eeb04261e4c45488ff10a60b749ec4097889a11141b683731216237c41a844f087e0cdc04b80811189025e2228097106a1fbc0538e690516390a2c3c1ab1151113640d8587089a20d446fc4b111b51f1e1b783730bda17bcacb4587889a161c6108f188b0f161c59084a70fb1161e3e380cb088a008400c8085089d113640d844d1216128c472444d9036237c40a890711b63d443f78f2d10e2113447680b50b0e3c7a796cf510fde1a14454832f1e621c7c3ce823b120648e47964f51ab3211141b6836f0d4e3c7c32e88a9065e0b7c9d289410a8201a41e088c49e630b7c3dc4f1f9e3e3cb624c88fa9e3f1a140d0959910f60dbc1b984bd0c36053c0bf93990f16224c2f695948d4f02bc05686a691bf237c78cc445089e008400c80889d77111444dc069089d206e88a8ebb12221a3c40d81ad0ba21114266877d0f6e185417088608c2b1a3c222836f06e6185461c85ef11353aee2228eba9dd711147b04ebb91520cb48924e7585be22a2474c445012e3aec1458ecf065a22a244bc36d06de0efc61080812b42225a46fcc210f8f4fcc3e348d3865e350a44bc7eb081e23a2445c18b02851fd699083788f63152483c46a791da562c4384445ab2211143d888db08d6238a222c87b094a1ec43fa888b2b224fcc47288870fce237cad286870926235430d886b097e129c41681a3029e1a9c222486b815e02b4435488b894622ea3fac7f5111521ee1a588a88feb00ac0108027003211bc73a47c786da0dbc590887a8f6313ccac787b10f8e00ac010802700321fd444b880a8feb234c77584b10fe9) (ReplayFast.packedGroup 6 0x53c0d3847e90ff10449d945f588c2486c2fa826480030004005810290fb0afc420465b8322196a43dc49b02c91be637c81dc8a6b14d4a7346278866170c07a40198032189a316c0190c590f7e00c83de88e70064239415d803205723e6c0190f9921e600c91f490ef00649e348758032520a439c01928cd21c600c930890df0064881486d80324a02435c01924e9054e00c8152816f006405b4869803249a2433c0192201219600c91f890c700644e948598032420a312c0190c49215e00c906c90ab006483541238032048a016c0190059140e00c85029097071c422c9c914a120a62e48485086909fe13f878d0d9643c2411c4ff09da13ec27a94e0900f152440547ff86ca4dcc01e917a867b07bc82142bf8156201c3f0833d057e208c0e881c10386168c3ff482385c60aec3f283110156208c44a88830d220d6c38e86ff1302222486e8884900f02ac41481d1100d208e3f28311015607fc440885906721114411888f10aa220a414c2bf038a07044d1833d0fca02ac41481ff0432220442c8339088a215a414c807038607ac41482231c4d201e0e081c31052168e10d82231c190cf60e382bf038a070419e89a310ea211443b433d838607143f280ab044e08f411f833d06820d24aab818b057e06e427684f50b46156c04081408d83218c38545a380321f940558227047a08fc19e834106921a6427f84ed0b56422417342bf8fc2201c2d182ed0156089c0e284f51096037c15f94290d82199c84042bf815607040e182bf038e53d40e888749097168c176884a90c71d3c20c48598fca220419d889890af220c41188d3111d1ba607285b30dd1168e05582270b4608f2425c1c10386548c10d884b03da07d4a7a484b8382070c6db81eb1b49168e05582271096168c590823e909707040e1884b1052086c1118e2703d63832414c1c310521ffe0e081c30ff73bd410c8e228b47070c7b087a30b46215c175884485930e0425b42bf857e1ffc16a8874857f0b2415f87fa90af1ffc446846d112121560d288d3043a4762426c1ab22f1212e0e081c51011211605581c10386074416194f48fa707443e9483b87de556a22fc74908310cf6258833d094e117a404d1d705d5117e0e1880911c2117c46b48359c2207bc72c433d867a020425888b886c7063c1b1433d8fd220d419e81b721b607046d381c505d6475c00f84f507660f1241ac1c103861faca89480f834e203a406c4e910191ff619087fc85330b7414c44fd865a13f23a1c5110e8520ce33f8cd6904f00fc65c4421836610823f1c15b0fc520960628d7890431434ac34117822e55da39cc1b30e71207e2618a94902f047447c416182c231f240ac1611aad030e00c82270156030a2dcc4bd0b71204e1a7939881a706c4069480f8d122d1a406c4f1288d202e16f93a490070b7c4a047f183f254822eec1a10bb91fae27684f50ab50cf619e87e9836e1f6ea4e8140867b0cf43f283110fb648bc38e86ff099602ac0e281c1038635dc7b087e911de205c47a8d0f23ae074444a47e9899602ac27f81c509da13ec0e084f508e2203c40691d71a1e07443ff47db838622cc401845f88e23d8219ec4a7036e0cf43f280ab121222bc22f871d0dfe1f6c475898103fe228419c81c710fd1f6e27684f519a61fac86d445f8fca0c4434587da867b02ac22f81ff038a0cf425a889e88bf02ac113823d0fca12b422f833f038e1f9418880ab10fe21dc083887c8fcb1f9425987e88fdb02f437d422ba45e432c11547e98fd2070c67681c503861f9489b80ab03fe2094195889c8fd70ee42ad47e98386550c40581c32a4d009e30e868b2a56009c8ed47e590161f940e281c3065a0cdc41a8879104d1f960e281c3116e202c18a832b114a21e441d47e18156089c11e47db838a0704831835b245e06ac15d88550fb6204a3efc4d3096d1f760d291da8fb70b0c4d188908faf319c63d47a389fe071427684fb038213d48eb86c105c65382360c1c50382475c27f84ed09f613d44d194e081571fac05586c1102a1f5c3d1840f0fb51f5e40f823b109a103442c47a3903e2132360c0ab10422152250d5411c3502ae40a87eb094208ec41080ab0fda070411d881f0fc21f940e1858f0472064c0c286c10962207c01284fb108a0d1c22283e923611b063ef87f105ba459c39087b70fc21f9442785410d821f5c0a083bb004a13eca9283ec8d831a5c0e281c12a5a11c43f4940523ae1f72055c7eb103e12840e0858f038608e4055818503261e8c41088d70d8220cc409806b109520ce3f5881f094207042c781c3047202ac0c281930f46208446b86c1028120c6aab83408d83128403484b10fd607040e18821115e06bc2c78239015620c441982c10d821c8c8318691120920be34595548f47103c46788ab117a1e8c47780690d2e0b7493984b1105d213e34c85aa8f4722ac34b81c503821e8c8eb82b10572239c15d85eb22ce23bc390846b0f6e185c2a091d28f4722ac44487a3028220323d1c7a30e421b4c035944b11dd1286250881510421fac40f88d7119e103446e45a3915e200c23688ac8943090c3f585a3088a213c42b84a1068e070caa1485790c6215c250883090c71114250834690c33c0c0f78fd490af070c7a74853a94645fc98b484f893e168e42784b10b4520de0d98e2a8b471fac05d8c150afe)) (q (ReplayFast.packedGroup 6 0x6441be84390bca0a341448a2906162794190873f8066345c68d8ca30a3245621bec0331a6632ec21f851906fa4c6c476473d8066065c26184c7031229440a089c889b3066c26c890a8deb0efc298855689b3130c26381970312050457d82eb09b21cf40cb81890282174421f873f006607e40f68c8d0dea19043c980e70ff21b1c3a984250886238414e8cc68f27327c14e88fe8e7f1cfc0988c5c8e7f00d417582450066065c263867909920a5c15c90e5220a32bc653844325dd1cf621b873d0066145c0f685b524c204c4652473d8e7a131c21b84c90e7e04c43c9473f9346131c0cb81890282132439f8793a48a326a39fd32521c91cf62638437263613249228cbe8d5313a42ab44d98066065c2638189098a13642d685b30b62050435481310b6a1bd421a843701c60df445f46f599f2333414e82ea8d53131c26293588b6f2ca4596846b14a1066e0c48197194231140cd81910b6e23a468645b7806a00cc2db8d030d521ad4365843725a6342a354c035152a3304026806d1a12033c63645b7806614648ac8d0b08724c6c68a84df19dd16d601a81ed0de914ae2bd8a2489bf14544e944bb87024922211c13511d50f2e2078ac6872f44cc15c42e581ca03a2131c959125225b2100c0331892434c62c41dba636337a07fc4c7098a310c9858c4c806700cc500890101fe076c320843e83b7240465382851a8903fe2da81db006a243c3c98a011202130c2638c8d18ba024428681f9118a49340988071087e1ae41c0879705ca4b344644033920223442da8793006603fc10041db9202076a100c901191a12ec0edcc59050a30fa07fc0330f2623ec50085b50402110c4808263119e0f2c17280ff07e20e5c024804d03b503fe13184c5099203fc1428c9b1952108c97d40ff9202131426480ff1aa2108e00d83eb07c50f2e4808d33050a3292172c8cd195508064808375087d076e97d88fc81ff240413184df19fe316466e84bb25f63232019c73d0ed21aa43a086b90d9e1e4c2218367121e16d448084c3098e132446781db197631640738131006603fc026800f084a108c5118a1d00da43fc1e585b7081e1a3c23f41db97a6098c13582850a2e16c461f81db05ca326a0edc04d0e821abc39f83670a5607b437381db0ac2089c10093e91939243e2da89088f27243c65845b598ba280448085b5087e2f4c13592a3095e46ca2dac90f14022404131826b0986131c26485b505da53a4040843f07021e4c9b388cd92022332487c901050a35ca466c2851ab516d648088cd04c609ac487935f0b69243e0f78c8c920310f4480890f00a2323462e850d18ee2f5c61e8c890262482486a8a9497af07bc1118c551ade04c493c4901920228be21e8c7692032f4c32984df04d6240467d8c8904324c9c6724901921e0144646850d18ba00fc5e98653087209ac1bf872b0e6e28bc66c84e5267224041118c8311f631e2517c4df18d2088c67e490f98ba00fc5e986530872137c13584c90a36227421e85e919f233ec48790e30b5a1464517938711c24b12517cbd3145e098a5e9cbd31a42088c6384bd3850231725a3c05925f52a5601a804b03da01c2500c41d08722342491d31b19fd098e5008263124634524c7c0230425248e1428ca084c7280426f8cef04d6065c33c85c3124601440e782b704c6263c17b8ce10436344a491ca0109be33bc135819b032e130c26381890322146c0a18d0d114a336248fc923123e11ac4924a2f832e06240a08cc4940309ec62e49d384ee452a4d1c9a3008200dc61f49a3994a00cc624498f931e328413c8ca2931f09ec1408d00928301046478728922314c41d942d5888623ec959929285a30b4416a82cf13d90b464d482d1158523ae0cd819703120644475490f99e209cc652490da6660fa2485c1970986131c0c48141249924260cb81890281241e6a3932f237924168dc8d6e920701048ad49019ac623ec6a048ff993607b461f40e9808203a408248fd989e310462688fb8886428a47cc4c3098e212e4258afa91a3131426388cf2616234465748f78a2e09d4a7848f588d62f7a479c4c7098a33d49858d4891df131c2628cfd2616358a45dc8bb150923b60728cfe91d73434627812f196123a609881331889239e0e7935a91cb00fca7b48e3869602bc41781af25c5112622183f108920fdca0b848091c333e42218cf28f6317b434687b085b333445d189ef05b22c7a46fc1ef29d1236e00d808691af0b7451f47a588da1e9246ad0b316fd23461428d66919f233465d8275193d2336142827319fd23260cb84c30312132409881411ab92316025804d18c1230658385d5160922fe2d885b31a4a4c6c67848bd8716508404448bb945e29aa45cd2ff131e0c644c84199851a066245bc2851d7d22ce75388b184323da2457c01300360274041813f2a6d22b6a1d88ab8eb2486a454cbd308e228023b8c771143e11ac50e477188da1dc2453cbcd08da2802452c4af2491228e1c08bec914314648a6489f84d2099414393008beb17d408f8462913b146c66c422984520ae244dc2851d6513ce30d84f2913311bc9f54897830a420237cc10f02221be244ac8550281224e0318f889123029c8e0488fa30a4312446c7850e4e3f4a444c2a50bfd221e062802c910b0cac8c34883829e45b46d187b891031d64003956e88ff) (q (ReplayFast.packedGroup 6 0x137c0728777049a17640d08716812304ac082851500820dfc398878d0e5641dc39b84c9000201449c380d30066024499788f30ac6076c2ec84dd05920fc4004c3cf00120e620edc12b0446041401981db02ce4c3c07441db8c72024426184c5096e04141ba932f07d904ae082851500820dfc398878d0e6a1b3c395875300a215040a3800100d200cc07385b1211a37448ac827f278a53440d0863b100902460ed8ce280a3051c64681ef02560f2402880911afa107e64c821d0c3d0246646805102564cbc0c880910c0e2412048c0d3020a0104646934f0e5a1a9428580910066152ca68859f0b6623ba095c0d3020a0104646934f0e5a1a942858091083e353c2cf854b02560144211412b82563232211d3451aa1107e6468147083e07bc630441f883e034c0828041191a4d3c39686a50e561cdc04881470066167c2a4858718c201441f88d7d0732534400484e108d1107e33e866b01a616ac082837509920fc41f68bfa87fb0a341a443fb9ae610e46af42c9987604142e887310f1a1cd43958703008200cc69d81911a724c6c67985b309be16e495b94d0832f170c96c4147828e04120c8c10506ea482a07fc41f0be2114a069cd5501fe034c2218d5301fe034c082803308724c6c6ad8cf7195616cc26f846f29a103fe07f8c8d18c204ae08280332a9503fe00084c9270e34da069c0ff01a6241a07fc4c709922f3426384c90986305c0008c1b01fe1a3c040897d15e206c42678785174e1c9c66d40d38986131c25c84c507fa0fec069819124922294258812b09b21a2430182c923be1de43c287130c1a289c510861b0846065c2638679056a0914127926f13c918360d38197098e12e433c84c508e230940a786e316d60ad4122824f24de2e12301ca9908e2265a26ccc2f08e228a2164c2bb098e477c3c287270f720b244f94423a69a276a164c4c7033711c45d7412b832e130c26384b90cf213146148a23184630ac54b861b0d0a053c0d0881316d204ac15a82bb175a0d2c798832f07fe1c7430187888257068426384c50986308c0a784b9048a093c5c1834d243e49bc09586e0832304140948cab0a32066a069c00100d200cc26184c714a22ca459b8b3f0d1e2724040894d0962034c0538a4e81ff130c26384c901fe305a0c4cbfd12f2103c606410583220b2463b84d9000200cc0cb84c3098e0624264860d0c820eec2588661249a53a40a186b3263e08ec3398bdd16522f345ec8a7d16222e3c21183f907ee0cac082822a8ce7000499b86728cc3000463b86610c811ace0009337088619ce6a0822318f1190632082c909b231dc33e866b0986132464685ab0c0e0e0499446418c1a0b2463b84d907d6000499b8a2f0cfa19ac26384c91a8a35f46a8844307e22f341dd8c8d0b56167c60c460d98ee10dc30644258446320a164cc77145e356c6ac8d550a1e0b2421b8d52859328bc63b8d5b0b6231fc00093371a6e110c65580e700720b2421244d998ee000499b8a2f098e4a8c64684d90c82356c69b86731aa6181c2218c068ce710dc63b464189b231dc00092a30cd628bc33e85ab191a130c26486410b3e35f430387bc8c83136463b8001254619ac517867d0b56323499b84c3098e13245128c110c0e35145018d51266a25fc2218d6689b331dc00092a3191a19f433585ab266e132469d8d6f1aaa167c5018d4b265e339410e8c888847130c26382e3249907c6596846b16510416235945f03a22d6207fc4c709921dc2000c00101fe07c462440ff8002313c08280ff18b104160218001020a313c0198439189a0de439a86cf0a8630fa0f8c43d0002313c26c8c58828f00cc93040018002190408282bb03e2065c0c4814703ea00cc26184c7026a49349308423070234ca320c1050576065c0c481470986131c924800088470414462927a800307c408281f5006a0aec0198d730a2e073437886cd084632c4000927a840316c445041f1887a04140fa803324c234a421c810503ea00d4019843d24c200cc69281f1194a1ad4365854283e307c48638cc2833700cc8ac8d5308724c6c6ad84df19ed041608281919ade088c64441058336064408280ff8ba21364624804306f21cc43c6872b0e061cd461a8c3f087e107407f85b309be08042dc92b689b3145c0198437187e313401f85b101ce0b24212844318964d843208c8d0122181c47391e88593039c2d88033098613143ad87530d9e1ea4081908d0bae37440b392550c720b22082cc59087a30fc62489a318b210e462680e700660de439587350e061b3c082873d08723134019828d0512311c621837d863e16ec126419183361364364873d121219cc263819106fa289c0988cbb0bca0a341448c2f19460c2c1908b8486fb1cf448486b30ce6130c0c8837d026211b465d85e5051a0a246198ca306160c845c3437d8ce606441be84390bca0a341448a370e7e0c2c19089e88d6700cc21b843d1ace32ec0738443006a04c435946c99216066c26c80330f2611bc45f8437087a359c65d80e7088600d4359c103267a1b243598a94917f066c26c890b0e7a1e4c237890908d619cc261819106fa10e42f2828d051228cc39f830b0642279a3c9c73d1212130c2638793144604c433984c3098e064465d85e5051a0a246158ca306160c845c147939212130c263847109761cf44848673098e) (ReplayFast.packedGroup 6 0x16fe76f8f21207216fc80d47b58f6a408410f87cb05fa1ea23dac09306d613442218ee3208e00ec07385b11d691d6e9c383bb205e40ec8118e9b07e230dc5e880a7114e01d44b1467d8cfa1ed410d822104461d6c71947b584463a4233ec67d0f6a088c74347b584360884111875b1c5d19f633e822309a21ea4110875b85fa1ed233ed1bd0442088c17e8e648c7b19f431e88490e7e0be476782851ff118f67b0830105fa0a4c31e8b328cfb3a7c10f8f6105fa3fda0f8c7b901f64a8c25884a30ce610f428e83bb0f26016402a801d028e037c045813f0f9207c4121823d0b5208e43ad8349100a3dac55488130cfa18f47e881eb1e5d18f631e94be90273a4c407c223207d07c628e83bb01f601643dc814701be022c09f87c9270e015c33c92a30962128c339843d0f26015400e8243047a16a411c875b03e220160ce826483e30d243e48f6b03e11f2e7f984d11fc11ed63da8e6083e307c4528475b85220a540ce82f704d107c60f8855b1ae21d6c14847c9a35a14bc2ad47b9a70e03ec02b86792546128c1dd92cf190a01d492647b59cc639a42688e668f531ea474182191ea91ea610d82231c591e4e2d3942e8ef715b41f443cf8c3e156c29783ce8ecb0a34173475b84ca09a414a835305f6093213fd2cf04fd1cf6aa783608d93254c2078b5688fb0b0c0e8847c8d0352344ac467d92da2f5420788a28b7f110c07385b1256a23ea07dd2a3077616fc258867d0a5e03ec5288673094622f40f8834909eb37aca6043d782ba0f5c05140fb808a4a8c1dd8567011216fc27a84b10d0219f429785330a5a13c40dc80cb270e19cc25186c913be050c08a885504ca1cf407d8eda8d931574044813d0d920b9a3a8c0dd012103ee0e380fa8e7f50c414282731f1d1b261aa86c88e7b008c1328f6b0e2f0d040ed83488d0319f42df83bb0ace4a8c28e84b10d021572386c70d04f609b475c470d9d8a09cc7b746e39c3607ac72946e1965e2c9c2068b2c8d0314bc29684f109de08ec2f481db0682083c52e8cec8cfb10f41dd855d0776159c02280890d0216fc09e92a3096219f433986c88c7b18f41118ea08d9f03b401646c98a5e13d40dc80dd0496024443790ed0d6b057c359c15b005919f61dd867306a60d1c33e46818776159c02285bf011214bc29984f10372277c0a18195022a092c148829505f609a233eca5d18de088c68f43698a3a0eec65a804506d119e6ab685be8ce712bc951466b813e0f9a330c2c505be2d9232bc11d01e9190686887588c7706148b4461f86aa0464048460da6d20c222f8c88d2729178e0dc80bb012111f60fd954d22cd0da63b2943481f72b7c49b8add0eca558a07bc47327f5013e31181a708e2554c3bc876d0f5a0da40a7847d0ef61b64389877d0e220d343478d1d1a5e0bd417992f72446024c07d80f70bc64a4c82c875b009e1c3492f8cb28bb3448c1f645d7829e1a1c19b92210f9645b22dfc51d0776156a2dcc2f72151159606182388a9f08b47bf406180c20174048454b81e6173464a45438a32435a29ac27726f5145606390e88a1311c434793d10f6a512a270c09d012113769d58bc689b3057c04844c98cee14e43f683ae898f0af45528a51058e2a9a000c00111251316000920c8987000429a44b9800222ba234c0012acd109600093b088470004ac2441f8002349a1fdc0011ad10f3e000865687330004988437d80025592164c0010b7d09fe00091768173000405c424d80024d5a125c00121e5076e000909a833b00048f64191800248fa076c00101d9051e000911a825700043e441058002445a081c001116903a600090b081a70004340409180020672046c0012aca4e2a028c007166101061f8804d0ea21062019c00111260eba006c5090bae4c4c2a7400198ba00049978ceb18ca324a000c08d099200040289387001a35446a280d31ae50036082800d099200040289387008200cc1bc872b0e6a1cdc3a986cf0122352c69a854311f602c46838cc9168e33d2048c033020a010400680e706f21cd4367810302521cac38180e90992000402893870122150c0698d0511f20a341448d1906fa33ca069c105001a01041bc872b0ea641dc39b80d308860fc400493c48123041402083790e5641dc39b8051099200049c380d31a760fc49a992bd199e315c672400d811a13240008051270e041402080d30066051c288837b0e561cdc83b8191012210e469c8d4907e24d4c2b18009079e3334095800d22e233e414e83fb0396342a048c191020a01040a3837b0e5602346a88d670122248a0c8c147011a0f2420f8147087210920a3c08d1afa10e46b1409181ca034c04684c9000201449c38d4507e200cc39b870320ee4d4c0048cdd0122092a004c4e109ba0022095c0e50992000402893871a72034c01987370e064d4c1258ccd01230a5c8b8408d811a17440c8408d811a23bc082851500820dfc398878d0e6a1b3c395870300a215040a3800100d200cc26184c7098a16cc26f80e50daa41ec3bb824d29a217641a78ab903421a142dc8805256e203c611408d898e1314111812b0122159498681050a2a01041bf87310f1a1cac381873500a215040a38365006616cc26f80e520f653442ec8787069e1a140ea85b9256e0232048c223020a1454020837f0e621e3439a86cf0e561c0c01980910b66)))) (q (q (ReplayFast.packedGroup 6 0x8ec06f80dd0416020430f956926ed082e11d8f7f24fe03ec1f691ab01ba037c0ed85a90b4e509c17285510aa601dc03e820b0f36424c59092488417070c59882ed1652093c5b4866f123e0c2c10586b285cb55a49ce41db8b52076c172857d231a0de22bed0c90aa615440e185a90b4e08ec0dc8c3f01c22da48a484f724fa30e21bcc2e503b6154c2a8823b1efe16a42d3859d0f8246c4175910b0afa230c849898921925274924932308ce118ca91866f0f321cbc1bc4799838e1172397cf7f18361cbc19d92a508760a42397d1c7096d15f6849850913124324a4e8f7f03860efc9248c0726464364a9185110f661cbc3cc837903862c44069847308b215842be8639096e306c964843e8a13361c1118dc885cb076c2a9823b1efe49fc2d485a70a82032c03480df01ba03ec9c3808100fa0fb43e082eb164214241728c6d86f23e9410f8e5a86f308841118e4a85cb3dfc1f69093038e117492482e506f1117652889c508e22ce21bcc4670cf623f2172c26b16223dfc1f690932492070c0c581950246047c069808f08ba11cc248820b07f60a442f284b702ce0b9401d80a90d761cd41bc8ab384463eca284cab315d226ac2848aec98d3394c3e9c2231f89076e11d8f7f0a8255a49f681db293a03840de81b90f820bac3e9851d0ab62dac632d24d21251f4e1f687d283b708ecab4820f0422057c1a993ed1ae23dfc93f85a90b4e037c07d939b01220fb43ab813d16be2c848498c3901a6076c5888303051e2e1c7b585b6820f2aa45618add15ae2a84192810698c302740164c5d95d2529c5624c59813a21aa62ac0892736051c17e820c989f3d845d4924c96632ca41aa8b1105fa2cc2626d56f07564d0c9364c4ba3ae55bc90d4c49a49a5194ab791d696530d54107841f0ade2ca2623c9a1134e0b4c4db4c458446365258bd4272125131e2638a5105ba2c5a621cf450446086c7134c3f841e13bc2b78c3f01a531065e29187171530fe107841f09ee046c2ff4c3d93562ba457685f115890c4e5bd83128fa72d5456a8bc517922c3c3e989fe987720a421f4c398a5e17fa0efc1df005929a618a832d14d1267e45c899e986f2e045b8832117492dee1958337063e2dea61ad38514b930be107820d09de5102611cc23172e0c845b74c258d321952611c32d062a2df2610c50d22210cce164819d05250cc61928331066629da502c459087d264e50689ed1326234c5024661a5761984a5889ee8cc3198495c4c1b836e0ce420f4c1984f609f4772497d832606140a1494d92fa25320a0d07f0281305e04e938e980f18b4248845901a515ce2b9850296a30d245a8834697bf0f4c2b94bdd836e0d1a5ecc09d04252f5e2168462885f10bc25b4bd3870210fa5d6d1a5005a2a9655287e2974f2abc9364b8f8d1a185a4cbc30f0c5e265a5c3c51b059217a25c2c2c906fa10fa5c1c24f068d175e2bd85d696ef4fe484b4b6b8a6255b25b4c35301a6276e07489da96cb19ec0ca846696b315cc2394b3f8cde2cfa47ec8fd083d2d46143830e962315bc5884b3f8ae6247a504d39f14112cee31a93a896630244594c2a701a52c4617f820e95e30f5437d4ab99d3a18247504aa780020ec2030c06103c52a9633782fb0571254e3258952952b247c0694a738cde0bec15a460d868609743064a4f868e165c1a0498386ae034c2fe8982945f0adc15c8a23850e0bb2510d4e915862b8cabe8adc943b2b0c8f28adc920f241c76343cb879624d2501c2e32385280608281e893cf0a9406949e5837e0bac15180908beb42ac2fa49db8c5e140a4e9cd6d0bf2140a12cc85504b127262078b9891f32d4447c8bb6934706b448d49978c66140a4c1c35709864342097c12f1b4204cc6f7497fa4b24e324becf411afe04cc6ca496389064cb24a9c65101a525367a08d869253395c3038e588cc319841668b4c924748dc99643af89860eba48fc5fb0bee140a487c22701560d5c10282fd10aa0242485c983123d24262b680d2920f09cc7b949059ada448a480c5ff01a523fe11380ab06ae084c09188fd85fa02422e5c5cb0c6d23e616689f691e7026406448ef94e60c7c5bb48eb91d623bc7fe860b1fe923be304860f1ff123b60da817491d73e9c7d186071f4123a67a386071e85239e3f2869910ee1952172cdfb1c7a0b9472648e18a76566a097c135025e3ba2468cdc129423e82457c15b01211d1e0f4887910ae0242037c06f115e29aa037c32d06562a12025c037009601ba394c1310e524354039400988321d1c39b907700121e1a467cf0105d91ac6540832b17251a8e9be832b065a2912037c06f25a21ac426a86a28ed71dac20c48cd84f6421a464c127012123160da8756917f3e9c1428ec288bf1cb41f8845e8e0f1d2c38348bd8bbe0a520f8c1f11fdd22d669882ea915f0cdc5cb48a78a164dfa451c13f114304f404848938a162cec9b94745809614a43a2488d9cc639841f88e64909321e404847cb80aa4f6a3e4c50d0a263a8a3dcc62d0ef51ed642a90988eb7096c374c20b005919f61a493b5052119e6abf8a50858b2eac1628b668ce7145c01f93068c7b144c28b8ef08b7f0f6401644d18ac61ba20f8c2851d9903ee1dd938701f6012402c843d0ce610dc95184a307d6015c33c81f10932007400d84b102ca18f433e875b0b7e1ed474184d11d2d) (ReplayFast.packedGroup 6 0x1a6434e845f1662199c1118c790f8e0204175883b10351f1e3e3921b10365194a7482e318f7071c2db481b9bd639a23e3c7e505760bac03a87c72432078c0378a211036384a63cc0cb0b3a074c11d866d0d3a334c34c845f01be03745988223008a0fdc143828d186a024447e8c77130302044c0857c98ef1a64333865b18e615f4411d33f104531ce03a815318e31ad41a34c35808a015c09e82eb01120a5c1518125186a12ec744876b1c3d30d674a8e031c823a6438288129663037406f86670ac600243d48b310446393a598c04501be0f0411182211cc21d24040921b097639fa579c381284d158e0228f7f18860f042b18081130320ec7b045638cce506c33689df267e46a408c861f10de13bca76400986ce032c4c08c690446394472c87c90ac60fc4293800893032bcc11082231cd6260444681f715ad2c3e1108e6495e70f0402283111302277c8d4933f09e2470c30f928f1b7d26061e080812436088c4c084bb1d123a741f881f7158e449457949819d2a224e409884783ee2bea3a4c66d0cce277c62a8cd52385122e7e28fbf0ed63c0a22fc59d03a608ec669866d0d3a08aa211c2bb078246b4a1343f786860d24176813d08450d7e4c090cb06bd0fce710876b1d150f065a580810f8108ae0658a7704560f041f987a920523dfc1fb43f3a9fe4f041f983c108be0fdc7bf8ae51b710fde1f68b3103f22b521f9d0211bce2b94821422b94ee53fc06580df01ba2c3c1fb87a920523a0c8018f7f043e4dcc1f6901b0e5a1d2420c841b205a0fcc1de822a87ef2c3c9e094ff0196117c29383f71efe1d34423937f03ee07bc72d848b1c45211e7bf874d0432224c0fb81ef1886122c77a43f7819653fc587845f07da0fdc73c88471d190fde10f83bd07ed117e7b28ea3202a3dfc9b9845f206d2c3e8de8e97204240248218527112607dc0f78c691e5201640f192e70546138253bd4ff0196086c1118a770782318c0ed8b0f1ce23a046c681f918692c3e63182230442086ca7f8b0f1efe13e45728e36961f0fb41fb8c7283b7088c0ed8d911d2a2b960fc911094ef088c10d80df01ba29dc7bf87a90e9a38dc0218527114e07dc0f78c431c1a122e8d4805903c60a8c2778091013e122c1f44a7781be037463882230436032c1f68b0f14ee1d345728e2e961f088c110821b019639ec7388e611d02010c94b8c3f0e561cb41fa83f30e061d2420d822b0102509c7278aa305d6331417681c7052e3a3c1438e0126f638fa115cb0f171608ac56a4a778446088410d80cb18e60fdc040807700fa509c55181c903de31dc8d481e3214202441518e4d14ee394263bce1514ee38621fbcbbf161e2e2c5e28ad507f20fdc115c1ef045531ce73b8ae51d1531c61118221237a076c7398e651d2a149c02188a703ee07bc6348e1b235201640f184ef0546305c0484c6f813e05741f44c4fa9ca0bb261fd55b06f530d60838c0784d649825d6cf59042e3fb25bdc6731dc52d561c08aec9663379c6ee8dd5108e3782594cdb31bba1dac6f04b1785c20b6c53a4b11874a00b23b5d35307e21daa572c04314ef117c1bd4a6985c20b6c5ca4a5b86920d1c1438b3a915b0a441a4484787e2556c94b4823a736215c51747a380da33b232dc2bf108d0f3e42a814283b7088c73e406d96f629a452d832114ed00de01b927700d9074e0e9949d216a076c0e983cf1ec22c844c490c9293a16a42d3823b0cb615442a988230f46230c41dd21b09751e8e7b082ed0f460efc3ac8d310a0620ec33785fd05420c3c92484af09622c4241dc0e9145e04ac0698ced0ada0fb461b48238476076c0e98b211ec20f3c5d48afb0fd7310c3d5c1f509f1196e7b0924d189e51942fe82ed0eb228bc15c824f186a33b21e7d49d216a15f20e9c765104602043f5823b2356037406f85a90b4e074c1aa8119079e187c43787ab0cb6023421f41d383a61d9607d88c306d1074e11d81db237a208c0408b21115a55a46b8874d07da2d2c62181d30f76334c25784b1093201bc1f48ced00461d94a3e41d3827a02043f580dd01be16a42d3859d01962dac2ad85050f562b9433d81d3272220ec9b94ae58eae027c43580f1087d22b6034854115aa2c3c5c58bc508fa2d52411c1db0afa08ec8d580dd01be16a42d38b211ec222b42a8855300ee01f41dc83bb2436492441183ed095e12c457282ed16222da4127866f054e247c18483d917592c461a38ced14c62dec533860388d6180a572c35515ca0f642b6802d10ae205c3f1921d26620242572c3550a06247c0ce9428915b3d841aa91ab2ad24e6c9a3924d28ca17f4092908b23ae483c29880d301220c14a038165096643aa2bec7c105d6310a105cb3926962c7a0edc20b03b60b960dc87da83b708ec7bf927f03b6082c17285530aa207f42d485a7164215f43d988ad23620aec9248aa32a36311411181ed1c3d2a8e5628ae915ca42dc55148ad8aa615440e185a90b4e4be4152801b16d20832405cd9103da386a3d9c3550bfa22b42b780d28afb2c8411d8f7f24fe076c10582e5236215f2397cd231fed15f65d49249162d0de6a9789f685cb2624a4e8f7f038655a4107821127da006c07092f925ea06f4a3295690a820b94176824f057217ac337891f0616147418883ed17922e2c40589fe85cb424c15b9427123e14741f6420b83b6)) (q (ReplayFast.packedGroup 6 0x41a1c1c67705da0b9c03a813d0c3e0ae404f8874820f074c7b291bd04761674065850d0432260401d8ef525ae1e3c3ca879720e21d3c37981dd0836429414b84cb04d615f4040810684bb074c11d80030b5600241158f7f287e070c12e81d30476000c2d58f7f0cfe0024115859d1642208a12ec045258e162c33b859d0196122c21183c12852277c12e838310c51346aae9372845716740e9823b000616ac33f8cd3164208aa004c1d301ba000c2d5867f01be00242b187a90476513404e8091287e1624022858b0ce219dc37684d10d660bac2cb829f19060c2a376c2231c9e08841e08e6127d250a2306c0430a521b022b1c1d30476000c2d58cd30b3a2c8433f8a7680132c8400444199886277c1e043f387e63a52004c56303a608ec00185ab258e162c2c486710cee334c2ce86ed001246f4aa1841909a20a34aa38223043638346fc8e3b03de1e448f388268833011462183c1083250a44ef83850a06094c3064009808a037406f867f0ce219dc0658f7f289a50fc004809d09a21acc111809105d60a7c185828d18691bb62ce81d30476334c00185ab0cfe08aa2b1c4a503a608ec00185ab19a616742b146c183de229a2b1c67f0b2e4b1c06e80df0cee134453b804500123dfc62183c1235a1e6c4ef84bb1ec1134696380dd01be19fc33b82ed05ce01ec040813d0c3e1acc32d82b92a86054c17c8a4e88bf086c7ab441990fa0afc42d941b058e20fa01ac03515c90d7e42b885505d5013601a81c880832b5c5508ac315ba0d7c57140038d32074c11d859d0196117c0208003009a3d943d4806198aa13e2026c989293a19b4065841920523a0c6ee81f90a1a41bc10f81c91fc23c6c3a4804d1f020a5c2b182ed198a09ac8158061213d106606584191d4631546cc44199efe262433680cb043e1b04026829d052e158c176826b09a21fc482190371ff63e441f8828d08323bb4376905689a309ac6f38dd31bc236f414683f11b4213446fa46ed8e0e4dea360d51500e6308482181dba06e1dac79940739652379a001c04108be074c11d8cd30d321a742ce80cb00061ea427c821b0a26088c71b81f917b9000e4c4949d000601ca0e4c1f30e8901ce33680cb0a2608841118e611b1a3a043a4803503f238fc3a28e17009a0a5c2b182ed198a09ac74294d700c3002c37b404d85d606e403040038cda01cc14b8f7f1312527433686670196144c11180030392071c0ed87c70e920ae402685638372187c82e809925cd01363a485131efe032c1768cc518360d1c177804d03f23a2c7528e071c8a0fc4268c6c126f501361b38d971b1e366c6bf8d850a4e1342001c22304420a5c0fe800305c60f14083400381960bb41358003009a535a001cf7f293a36246c88d971b1e33143a480031b363614a578d7e80e7262406582eb05ce04a40dc826b00c2088c82d882d0a26533437886ed0d6e1a9403992d71b2d010622f81d30476199c33686990b3a032c2b18c7700823d943d484f903ea308263fc28b19b130868378c208083032c63b949d1efe31fc15a874911260104741821f1fc1010602081f503ee37c2020d06f00823a8c6cc87c92221010610f8fe70082374a63bcc771f7131fe1e28b4a98ef37247ea8c558a1a41bc572456388be074c11d86670cda1a642ce80cb0ac61ea427c8c4303ea088c3e48bdc9847141c8884bdd843600d48888e368ac752740658f7f0ac62f743a482b5169644e43e04bdd84462c3c64287c7844239ac7318d8903f2000c020474985ee2f7420f45638a1231a41118e511c9e39643e4800315c9117e22f81d3047601143e385630e923dfc7b288df010215f41768f61052e1c163828b3199da087c6564705998a0a1c59882191d4e38243828e4696633cec7b487051d6126060f7951c8e93158c3e3845f008a074c06e80df047619b434e859d13021acc41182eb0e9220ec81249818ac6117c022869d1302237e34c866518f233b4611923d00dd208e02280dd01be032c35982ed05d61d2490d882309761cba449ce97043e3fb2411c29711fa331414382a3104612ec819876b1e5d208e821881326ca3b8a3a4c0450e92519439746b3838601d409e8091083e0274359474991fa04f462a45638f8e117c02280dd01be08ec669866d0d3a158c4118e830f523ee410f83c11fc21d2447e8081024a12ec81248238f8e074c06e80df08be08ec66986670cca19b434c869d0b3a208c44988df188633b41e094392892308a449c0cb010201dc598921b11252cc63e081e30915237e3f2804501961cbc46f83cf013a187c5a58b3091bf4e6ca4548238f8e117c02281d30476334c333869d0b3a237c8de8c430782506c411808124363232411c0dd01be199c63b861f1045237e06e80df0cda032c47e818b11be020463f81251127224c646c4bb20663f4482883f103ee32264d68af705be2b1a449d043112631a263fc7c11663018424548df8cda23f40c580450cce1d2462a8b4b00c248647e88fd511be3c0a3e3c1d301ba037c22f869d0d3219b4669823b0b3a2cc463f8f7f0f8e320c1118c8584423982641c3f711fa0a1c146813d05d60a5c1118e811c0238fc74287051cfd31fe2ce81d30476334c34e845f16620114aa1898118f131f671b8df91c4a1c1471d4c7981ba037c3368c77028e024409e80888f8f16740e9823b19a6) (q (ReplayFast.packedGroup 6 0x280e8e58a331336220c51549ed8bc2218a4efc3030525274e27b856f1872034a4e0c12308c9260618b8b7c8ae7218c2b948df835a27ba465cb7114da0c8c5d248c994962c741978b32890b121421f48ab8bfa4862453c9d301a521d619d88749143027c1f1487d8aa6140a17dc2fb050e0e6243ac62b0bca3092167c2cf05ba2942432c62b1849211e0db80dd00ee01f4424483fa99e07e44654831a7ee1952336c66d03ee07ac78548278d220d6a411c66f16b11fc60ad886a8fb720c41a447c783de3c0a3cac61f013e21aa3c8c11f212a00b41ec85028e9f3f3c0fc8dc48e9321e4638474583ea07ac6d7410598be0412074c4ef09ee17fc07447078372037403d8c73114113ce2ea84f28e0b22ac8eb46f7987218b412546ed94d227b416e8a0a8d830c2c10288648d6706f4070466d9df207bc7d1466b923e01322c4c18b0146215a2bec33114920cb45294563863e29222a6c3150656297a283c24f060d131e5e28b8b17964f6453c448b85be0cb44dc442385be54a220fcae3065a2b0a20dc3150656291a20cc35510ae00b404880ef0571085e7a6821f042e38d21fbc15d0cd50fce344913a87832bfc4dc846d160d0eb621f8171090e12da1c1c14711910b1e1a48347057b093c50141db86920d1c53981da841f0db410782cf05ae27ea107c20f14a109760228c86823f047c5eb423b9df607bc7d8420f85c20b744e0420d814621e40af834683a7044442641c995de2b1457689ab15ce1a1444c40b997822f244ff8b8b0222200a031cab5058e2b1a01ad57b158900c61288656805f0af426340098cda19fc2d5400380120b940e98009005e041c11d80030eb201ec040841903a6000c04094ab0b5601ec46f802f83721f6c11d8f7f24fe000c040803106a630ba004c02f03a6002417582ed052e00d47b287051ec100d60e9800905da09ac175802f020e08ec001875900c65274517803480c7074c11d8f7f24fe07f4031800905d60d5415d802f00061d6401883b716420fb492492431545018e0e9800905da09ac175802f020e08ec0018759024a5394598803583a608ec0018759020e01341aa80cb0172083c06f81b7025601b47fd8f0d1ba61434a6d4009805e074c083823b00061d6401a879b056e018c94c85ab0d3a00247b28c43108e3d82004c1d3020e08ec0018759006a0adca4e8355005e3dfc01883b707da509c0044035805e074c11d80030eb21674065857d0f823c0c72d8fd50a1a00ec00481c9006900260e98fd50476000c3ac8f030a5234442ce8031076e00247d941078cce4bb2020c02d006703b421f402f805e00cc0209543293a19dc12e40418066074c11d802f0b124fb407081b9037a1634001944d00363e4ca1f8f7f03fa527433b8759009a0bac8d88040806700bc2c6867703a608ec001875901be0374a55805b01020edca3a8b210066550c2be8125041900ce33f81fd1efe51341f6809d012204945af82eb020e2a8a017c1d30b56199c017949d0066550c12ed0b5041b08ec0018759145e15f2019c02f293a074c2d5869d0d3219b4333823b00063dfc93f8033078e09741c190b50eb20134106820f003613bc1d9843721150e0ea4e90b505d509760e9823b000616ac333866d0d321a740178f7f24fe00cca4e87591b4e0adc88787c1212607fe8e9932280c313bc1d940419b4e0adc5af8aa2806707f4a4e8759006630bc02081b9009a4d72017c1d30b56199c11d80030eb20184aa1802f076e01140ff402f80c2550c0e985ab0d3a1a6433286670476000c3ac874d005e02042be8f61145e062c0929249096208ae1a3834903b7093c187402f80c2550c8de81d30b56199c11d80030eb2167406581db260a0fbc61f802f03ff31e420c41db8476000c3ac81db18861e6c1e041db81ba1a64333823b00061d6446f83f700f65392030c00303a6037c2d5869d0cda199c11d875903fa3dfc018927f01020edc1f684231546018408382ed0442088c0f78e131c3e53949244107844620d2030c06105d601cc92481250173013420f407384463a72030c2231cb1013615b9579057100ce4c480e1006613bc8a440358f820bac28440318006016c06e80df04763dfc93f9383075a13bc108809d0eae4e6a004c0430d81000e0e98009006a000c2d5823b0b3a032c02690291d0637743d480310a1a51340e4801b29fa3c6a026c1d3001200d400185ab04761674065804d29fa006ca2684f918aa3d92026c04d00c201347bf8c5500e501368218f651efe076a01ac00903a6000c2d5823b0b3a032c01a87a9289a006ca7e80b90a0e088c70b804d1b1902e61118e80806b16740e9823b000616ac0048989293a19fc33880cb006a14dca7e801b0172513427c95432a8e293c187829d1886416c0fa8c22806b16740e9823b0012032c01a8f7f09f2551ca6e905b184500d611187c907e6041c0ff876b006a363a0ffc0351b21041e01a8d808013074c00185ab0b1208ec2ce92c70012041c8148e831e361ea429481ef0a1a087c01d854d1fc21e5c9f486f31f0242941398ed8820f074c004822b04ba3d948de823b000616ac02292c701ba037c338859d020e1f247118e3900a607bc96b878f0e6e41c49a990a303ba3bbc7468441052e07fc2be83c10102396c55e83832a02165c5908a20820f074c11d80030b564b1c004825d19a6) (ReplayFast.packedGroup 6 0x1c01540518772041c1768287198a000c11e858f033e016c5d382eb04ba0ce44c3805105460eb24c3c23d130b475c490c22d23791df600186d6833f067c3aec69d00060ee436bd1a7047911ee4f9846b13f509260a7847a833f067c17682eb049209740018ba700b64edc3f085e70bbe0fb424c92c10d130e7c228c3d30a050dbe207877084930ee40cf8003047a163c427911d05da0bac12e843f096209241498c87049e0e744b187a28493067c17684b11712000c12e843f083a12641dc823d0b1e213c88e859d04d60bac14b8391057601a41888287068e0bbc36b947d09e216b42e28b8521a250cc341800729fe0f241b7804d0212180c2288a0312ba2b3453880a7049111469a584cd0efa1b4c3af924f08a227ca301cafb12160924053875d0c061a22124cdc706ee1cac38182491c1e1834722436f847a0bb413582eb052e0aec03489e5045a052c1b78f6129fe242c3a683770e561c0c1248603014e31f410d8e468c07180c3ae46d785da0a1c188841d000608f42c7884f05d60aec1ce91d712c608cc4f283ed0b56052c1e4868306de24847b0436f86de25745dc8a711762556436b919a86df0dbc392871b08f626140eb8a9a924324844c38471183d261e48d840f13e124861b787250e3611ec4c384711242075c4cc4061a49201820cfc05b00062e9c17682eb077208f40cf8289051a306c5238c23a3ae163c2f284b711e2041c028c2b90326014260dc2ed033e0a3414482eb0772291c0838b8185722a7e0c58c22948f000c0cf8983847a08b4176828d05d610e484588d5a492085a030ca472a75014611c8b5300a2018410942f182e605c4048419f800608f42c7805b223a2e9c17682eb0772097415d8069033e0bc44658193053e0a9c092823905262bd4028831112a600ae924802a9197000c0df825d087e08f42c7911d174e0ee40348d3111aa2bd461d8435090e001c24d8091045e260c60d93010d06492454f88cb0055235622c884f24510bc617682eb04662794a6588e112a629a20cfc23d05da0bac0cf818303260a8c092924104724bcc594419f893a12cc21f823d05da0bac1d6819f1a622ca20cfc2eb05760e7422c91d7189e013412282f102ea067c54b899b17020d64a6c871d18261c4c46a8c0885e3052c0c6823903fa2a5c4cd873917020d64a6c871d18261c4c1788b7e875b12cc11994cb075a05cc0484487890e10fa59fc1c510f120ee41d82ea94cb19dc59f48af915e00b2077c02d01d703ac077485b88b60ef23fbc85b0fee0b7c42048ef94ca23ba64dcc111742285c62a8c049933162c29f4bfb85f205c41a24b2f8ad20f8257ac43f1aca120c9994a7394a22aa42a48b2e890f121c21a49f9942e30142378c10921327c44fc840d13ed15a62b4890892ef2bd48668977081e2fea4e1c25d06d10b4653982d113862c72623d305255616543f6420f841e311c64c82df28553266a228ad096470cdc1958b22842b10142019237030a064c10a4c93885e10fa647d50315d1323648e8a1708262852640c43708c5302e6058f7e96df010c5b74b6596ca229a54ac355152931ce27784e709ee176251aca35136a31cc5674a35990228d2643d3fd28f931d663a8bbc981748dc83e4b83852a2e0c14849df8ade48944ef821296df00ec01f8dfe95eb25d45fc8411181505ae7708e9302d63fa244cc68511312a76a598bc492c7258c1f646a989e21aa254cd19d14fd24ee1978b6e8ebb2a6454e875d133921fe21c8c008b8324ec57a893b10fe1702642c8710811320e575893908262ba263ccad5179215245e34c77951e2a1c2068a8c98e70b7c58446ed8dda4f7a638ca8f0a922a4262fc24f061619bc0264c558d22226261acaed135611bc5734c2f923a25e42378970985b10fc2498434984f0e8c90d489f887e0a4c079889f0869308e0c181748eb7070c3ad48e38982238a448c32b1121226616f8898901b1f943e6441b864a106a320c53d0c8118be27b880c84af18bc12b436986d203ea302c5c30c09178e1ab85e2913b0a2444e47bb87721eea0e7c0030fc104160e78104826f06a409b48378b0620da013c319004d075e19581d68ebb06b43ae4c218bfa4eb2203c1f3080d21a6a0d8868983750341154c19800e1d62609cc13081e2ff42388a0e9827247423889789417282c5bf4a9792b627245cf499ba7c22ba2472c52911c91a2654b846f133500ae01591f318261a24606402b971229dc89f8b990056256a5eec2e112bd2f5e14082831d912e9e00990e096fb47bc84c82c696e32bfc27b947c8ae7000c3f0857296b34aa45d144b9813212e2599c2e323592ca621f849d08692c8660c928295ff0fb424c83e89547498480348db8026236a51cd0a71471270e16d89c286f30de45514a9f953e29da577cba70ab52b965728aef05a60b3c5764aef958a0b5c5d14ae595560b3c58f4ac185be28ea55ac2dd05b6287a1bcc37905b60b845db4aa3959a2c1416f89b294ef30346018b9f11322852539c2d1155129a625b8487087d27768f289dc87ff1a141ff4a5f981248b45bf4a5386fa11924eed1d113dd23e64ee88f894932ba48f28ac481df03bc0484a4791962a7a12bc257061129163a18fbc947327bc16189d69197309c4654a2f945e30b41978317158128be5228a39147528aea058862941718741aec68b06b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4a0e9c19f005648dc40f85a70b52154c2a883bb05d6014488e87e100d223943f385530aa2150415d8c3b049617ac2fb82a105260c444a388a5067e2e240e98f611026176454b41d3a7464d2c61481d31461251e59483468fcf093c5b4866f123e081ca2187e691cb1f8415282330546532c5b48953109b0bc41a3481f80a2207c11e48478b5642fca2a481f833e469c34c868327ee041c40f858f005648dc1758051223a2e9c3f082bb109a0114041885701860164026823916a646c49248846909b00ac1de484780d223941888847109a529ca6389dc91cb0a4c184824f10b330dc423484d981a47cc53b4847952e06248f98a77108e473450781d317e9211e48e81d312e120ee58989468d372394783419f8486014602882ec823b07bc79b405180560bac90d82eb00a20474188807d00ee037c06e800300560aec034823f044e48dc055869b107641f40cf809102120a8c11c86710b2e55245a884970b9e46f234dc003047e089c05582eb050e01f403b80df01ba1a6c83e819f01220a8c11c86710b2e552424e8b508d37000c11f82eb00fa01dc06f80dd09621a6c25288a49077047406f80dd000600ac1f583bd0d520a9e019947c833f0574450411d85da0374015805100fa000c15d82eb033e08fc19c833f044e486c0558847023a0a9c2c482311076204c423810901ba10140b38311000601a425384b1109920ee175921b0006129c34f80d3107630ea0cfc2eb00a20a1c03e807701be0374001802b033e08fc34d88591025232e74a82232085216690d84a51119201e4658b9a833f0bac028828701ba01f403b80df000608fc0cf869a900751646ae88030f79067e00180dd00560bac252807700fa01442cb819f050e037c4038091054e254a403c40524362234188806910b217ac8d894591aba545c64d88070f79067e001823f044e02ac17580df01ba162411c809111c2067a4c1d2491ec11a6e11380ab0d360d1c3a4820506be0242465c9ef08de2e8a446d1b124912136a2c8d5d109a22340d5871921be282a457ca5f0e39224e5bf91bb18112236236931d1809014602882ec90b3062c15c822d214246a2184c89304462c3a028c0df01ba0c2403e80770fca0bac02882928f47180c61b888d0446567a184c07d00ee037c40683088ebb550c598430985da000c11f80dd05d60c242cb87a28613037406f830900fa01dc3f2802d0006037c06e875c8f47532c11c475d85d608fc3ae8425053e0a4a3aec0a302be1e8a36bc4ef22321f9a34dc22701560d1c3a4830f012219c415182388c072ff45fa846f141d16b636b824280c3018458f8a4d065e2cf200cc56900320e7c597444f800608fa184c0eb05250726075885880c301845d2833514d90186193844e8057018401582eb04ba016c11f8243044e037406f807d231a02ac33381c907da0c2411680a108310c26121805b05d608fc06e80df094e463433386650cd21a6c2d68239053a0c220e4c05b05d600ac11f824301ba037c03e8061094e463433386650cd21a6c2d683b9044e02ac15d80690c06106411c8051040a475c0368c9b039250dca9894788c07016c175802b047e090c06e80df00fa0184253918d0cce1994334869b0b5a0a74368830986121e8a2d6c2270156067c1a38b510122081442b431da1da130a030c02b05d6097402d823f0486089c06e80df00fa02ac030831d07da16b411c80a116a6215c45745ad844e02ac33b875d08320494212431d80c200ac11f82270156090c03e80df01ba0bb417583b904ba016c11a88e105460a7429e809107da027c01680ed18020f4c0cf94cb0b5a532418e85028b5b1a7c19985e70a05018630185ad005608fc121807d01be037417682eb0772097402d8061044e02ac2cb823900a254f2030c80d047e089c05582ed04d60bac15d88cb0eba08e4028898310ae08140304983844e02ac048926d02ba50cc46ad2e5000d232e09285fd2451180e2d6802b047e089c055824301be037417682eb0546024442394cb0bca01f402d82270156057425b45ad8056090c03e80dd047e0bb4175825d00b60aec0348311050e16b48eb875d0472180c19d8b530fda0ecc924926d102604242e746038486037411f82eb05da0a1c8eb8cc5044e02ac06f869f0e92024408e82a70c051d7677f94748c0730ec06945cfa8b221346ae45ad805608fc11380ab048601f406f80dd05d6016c11a88e1054602440cfc9530e91014614f80eb18c20242015c02b094600ac0cf82ed05d60ee412e805107da041c9fb85ad0b9e093c6a6804c8b9f2d4c8de45ad84ba000c1dc83ed0fc20bb417594cb0a7a4edca1983d30bce177c2814051877200ac001823d0b1e213c0cf911d0b3a0bb413582eb052e09741c882bb00d2331414384b10efa0d1c333866505de53fc02891d7102651f42d685cf083a180a028c921047900ae3ae819f00b6000c5d382ed05d60ee411e802b00a2232c1448985184608f411688d491970bac176802b00a20aeca658293053e232a028c02b033e000c88e82ed05d60ee412e810727ee50744c18051130e0a245c049878526094c5944983800608f42c785ab0d320bb4175908b075a30f461b9436875b10e4a65405185da0bac4c194ca8057000c11e858f033e44745d382ed05d60ee412e82bb00d20c4466282870b561a64028898515ea) (ReplayFast.packedGroup 6 0x24a219bc7ab0d5215743b182670f821e6c40b833709762ca24ccc91f05650cde3cd8b8309760cda3d5c0d70f561d8a4c2d2f9045a4de23d5c6d10f551fd63fa8476925324a4a91494f801625024a6c22f0121251e05c8243017608e2494c1eb03ea088c6c04917a46e0902460c50b0a223f52425c6f50ab920be7268f97044a3eca3b1c0d718861b4432fc65f2a451cbe07582688d4f05940004685845a1a1219bc43f0522126c98541ff986611bc61541a7865a206a0b6c0b90176544209ac57b17d904be60c910481af035c0ff94e281af04bc09a86a713ca26dc30589dd15f6538c4dc816d01ae4c8a0b6cc1d18a6146c61387c081af0e042bd86931bea12c424c9019131626c40d380d7066e1ca40b646a793ca04d409789dd29c6099c13589b90af64c8c1c092611f6504d609789dd08e21cbc09a813313ca1a9c585472f825e11c44ee89e5130904be4d99323095e2c0c583857b025e4992353c57b1b411a165d4910a84cf1cbc10782668b9f24a472e436d9f8607e46e142678d4e099c1b685cf0ec620bc34281c713891a163b1884b1182103c0e388450d0a271a460cdab1f8a0e0410d83bf082a3cfa425c003038e245a417c1c713991d8e0018afb122a26cc342868f135a103c0578fc50442088c8e089a68d4f099c52881c7136d099e10785cf06da099c353882f1b8a3f3c0fc80031f820f1c1e2884b11821d8c1ce838127c123067e080cf1cad1d8e1c88003127a4f543b187271fa624d2425c38115d120be6e28fcf03f22d541e346a7841e1a9c13385cf078a369c20a8ead04322532353c267140514261c0932285070a0c7ce4267841e424c107836d0006099c3538471038e253c03585088d4f099c0e38a5084cf0db435380031096173c4d0894708e22ba425788c104cd1a1600187e1240a16341ce8409023e0efc06083870059099e00185530a821f841c083bf0d0a0d542fe8b77212e4fd41d182670c66092a342cb070d0a000c49f8ab724ce1efc393882f1599251e4a18b05081e2bdc991839d236d1a9e6e181311d890db6107836c8c8b07d46f6436d93320db42e7864523a62712322d09313320db432288450d4e12bc4e246a7939e455c35389d11fae548c28b87a322661074214851d13963ecc2eb89031d8d0db6322836d212619144cc8a5108e2251c2578b38928f2944238836d128e49924ccc1c70c891dfe3688c428c8b083c4cc45dd8af606b434785dd066e19141f9877f0c121964a5249999332424a505c38115d526164c28b0a93332664501c1ff0b9d26664d0820f133126865288aad08e226824ccc99913cb12bc99149dda53a2c224ccd15713ba26645848b0b0af63f5c1428ec6933311c44da89b90baa26624eecb0311822c1c4ccc57b1fad09b6136827d1f1d261e118944c930b15ec9324947968615ec5a2485b817602e242cc7a3233d21360018948903752d432c835c8b9f0b4484985cf29c51e8e845906908c2118c29d93ae8e5f083c8494679844e02e232fc2231055173e0e386788ab314c42ac444f81d6099a1d6c87108050cfe1ab8033087e51f4016885b08490cd6278947c863b0c745cb833514d508fe07280e71f15005e00b823d86ae02e6227823c809b09cc7bb402b9e2607bc80740178056022c00b800301ba08fc2ae82eb05da01342fe812524361194897825d0e5e1e8c003865f279a448c281823907a615a41d686510116000c26e855d18f23d92026c2ed05d600ac0458003047e037c06e93472736005c034804d0622331414385cf094a206c19f833b249a48dc05c8045005a21ec0a345cf8622022c001823f268e4e6c42685cf2556311c27888988b9f01a491b8b710172493425385ce909b022c001823f01be03749a3939b002e0114016933f10ae051c8f082fd109902e65b880b8809b00ac02684a5128d013617682eb0056022c001823f01ba4e6c026872f2556311c8cf823909de2d4c12788f107ce128c4a3404d8116000c11f80df268e4e6c00b806910b20114016933f10ae051c4a384a7231a124c333804d02c9251e92684f490b3000c42c84a70946173a472cb53000d229610f8ea2913351f457a4859a46e0c243ae8a9d18e62bfa40dc5972ae6311c8cf918328c51e8e39795730116000c11f80dd27364e0cab784ef009a50923bdd4bd1ff512261f684890ef51cbe77f95388b9f2f2c5e489ff17162f0444c8bcb17160cbc53c4419972a15245c9431d86520c9c5424051863a0ec2015c0510832000c17582ed0512173c01580510832000c11e82eb198a0bb4144921b0b1e48dc5d387e1077a15442a985a90592140c3e787a30946179424983e30e5d1e8e1768289000608f466282bb05d60ef42a885530fc2140c3e7921b246e1e8c2f280692492216440947a3998a0ef42a885530bb21d722e7c765008a041c9cb8082883301440158243114a10f417582ed05121b448eb823f246e33143f2807d00ee037c06e82bb00d20ef4629851b2182247c93684190212028410283ed0b9e1294397c7a309e9173e92488130e5e206c11285ce80e701cc82848a580a233143ae481f9ef209cc766433d867a3ca2028c05105d9074e141948880a300ac028819fa4360baa028c051047a067c40f85a70b52154c2a882eb00a21f840e99081094e060c0c288e51a621f9c11c85030ade092c15084a5068e)) (q (ReplayFast.packedGroup 6 0x2f760d893f084f309ec13c827d1da5254616e82cb12a12f569e58460977310445fe4bb183e20baa59bcb3908d62cda2cac6fb080a16541d84ba980b2159a5c3cfe91fd6181c7f74b83831a0fdc20240c5800e1d640624b8181822dde43886fa96e310dc231c46108c6199c9d04b61807e00ec7014b55a11649325a2d497190d22ee45d82e691e7325427890728d9f1f8425c88f30d9d2d0e0c6840918dd17262e48460967b03042044af186a6098253ec02d01822bc2518c53923ed24ee5e28bc717922e2c56a8299177d247e76581311b9511ce2399218903f28c40164271903e0a041388eb89177247c11440c5880a100c06294fc82eb06340c281748c7729fc2358a7c860b0c141b18090864722ec31d893b05de0c8c45d4b319be607b479a48898f46222258fcbf117da10345ea4adf926e2b7c2098adc9627074c53985b72079221e1d3921a818303044434af3a0be2f1a573c46b15cd2b5e926883e956f492441f4ab581d60fea114c22905cd2ab645384649537028c091430581220c142274a7790ae0ae2517cc970a2e143480b4981a87a4f5231dc981172d0e5e48f839684c718ec517806b04c529d684582e6914f19bc33b867b114d29ae91b90690e9d07c6171801683a7074c0f84a5fa2e241a41de4a5585ba2672215cab517560b84215498f8ade0c0c4c783fa892318b424848318d3220c2529d1510ecd15362a6949114d91a9e53f840f14f50146028801b003a1a9a031c06315ed29364ba80a71519291e305860f1d4925565b18b61081e2552519c6990ef9189631286549463215403344e1923e46b204cc09909c128ae10d8eae94530be4158492584a62662417c925105d26360d79480912328644de89ef132a1a440568890928b2f544b6840f17d924fe18185bc927328fc0538938924f000c3f08a2a919324d449f892712890c7618e88c8859b029c4c68a5513220b3453a449f893e4cb2340c681172116260c985889407030c04849eb9cbe3d2410e8fda920b4b0c48249e58a224dac1bd49dd945228cc2358a3693a32e8c5cf847113dd116e2ed85e10a050f0e21f845b0785273613492a525d5032604d80c8933f2dac281847314a5249649282db17b9249648d82dd124910ae55a89f0859f10ac21f417b859e2b0c55482d315c1017e1d8817b00be22e61e986fa8d67508c0bd463b9172267c4fe831713d5066634e85ac81af035c0cc863b27e61acc121482b926e029c51e45bd8ade18da115ca591cb1066606b80b903321ebc115419981ae02e40cc822b939a090a0ccc19904561bb4621422b93a2509c06b80b9045a27440cc84a700062b5487e882a8333035c25285510aa6035c34e90810302129c2d380b9044e02ac0cc834716d219bc115855301ae1a742d380b9044e02ac2a884a703320d1c5b48349040e140c2de93b893a3128c06b422b845623420ccc1450331099eab782668333066406b89cf8172273605d86b28333035c2538199094a035a0ccc19901ae090c4e5c0b90f5f1a748d341999396035c3d786a3047a090c34e85a7170e09ac21e84a3087206624e5c295138f083c6364199a84e06623d7c7af13671a143ae49338236486cab681e8925324dc56b840f15b92236499894281af051406b47af925231b2167c2cf172a0b5c58e4745841208e2387d2370171170620480c523490f2e12685028757147489942678f360eac9a18539056d035e1e580d704ce09ac7b08685111a02e411385c1019626ca2e0d0511bde3cbc3d78c5b26a10f2e1e5870f0a3a155c2979133118630743548c5301ae3d844099149190a424c3a285c1293a53ba387c3cb01ae099c1358f610d0a090c065870f1367088c28989a19b2a536c70f470f9bde3cbc3879010911b0f2c121474f8b3222321e5c0d707961a147b046458e9e07dc32243cb81ae0f2c3769092911b031c11c482f922a250c16f89348797035c8498af3078e035c8498745000620bc461881309ea0c4405c83790a2a44941e5482f8aa2154c2d385a904ce035c84980030fc20efc05c87c10f361f9c868823916a614261f69426878710fc22c922881af035c1e18afb1b4e1a143f543c3878620bc44687eb0a1122361168ba9066d20be06b8da70786142628494e28787035c44683c3175208b43f5882e8787035c44690690786538c19b87ea91a31f04621488d9b4e20be1e394e28f57526c5e24199905e3e947cf88d11d8614448ac40d78f56146c06b823d0b52169c1648199249a154457d87eb22462232342c22d0171197e00380b8833306643d5851b29c61bb4557865e8333035c2d487ab047a169c164851b00061f8413385510a0626844d986850eba06643e049b38f56146c06b80030fc216a411e85a70592154428189b31341271603589748f870dbc1bc47ab8f561f0c37649b38f361f023e1c0d70b4e16a411e80030fc2099c2a9855113661eac3e1856d2362509a3e1c0d7047a1eac12587c30bfa1f023e1cafb0fd615c444647ab81ae31b462185a70b5208f413389a1138a538c3d580d305fe1f0c32f47aba49a538c3d58c42938b169c2d4823d00061f842a985511367140c0ce82909343035c621823d2ad215c42b791b10496492499187ab8bfa197c19bc22d1a59035e3d583371b4e035a261c0d3098617fa3b1c01b003a53cc000433781ae1d8c19b851b2266) (q (ReplayFast.packedGroup 6 0x163c173835505da4fcc15d87e1085215442d48b850a06082c2ec875c88530b9c1aa82ed087e041c1e383bd025e08a403f813f220a19040198598874743141abc1b500fe2032105c00904150c6e2a98520830f21dc9fb408d843638ea015d0ad054223c200cc5390765002659b8a5080031f8400c82e3087e0e8c0da849d001215442a9800114be01e403f9241254a00ac65e8745124e0c6a015c019074606d424e800900021f8403c807f10f204f401580b906ae2532015c01905c610fc1d181b5096212740048001248201fc1dc8a5f0aa615449f980b906ae163c25c85150aca0f8c21985730c321ea47b091bd16b206241a5869112e21adc6018c0917f22dfc0a88448800306d421f91af21ea061c1df83cd00024a64046400980320e8c24e81b5096612c40b3843f083a0b8c9f9812904d6167415d87e1078e002405c8a5f027a01e403f858f234e12e446a88bf24821a0c016831105e2038c2168a2f045e00ac5ac835b0e4a1c6c8de818912e21adc6048c0f16fe05448b643a3803210fc17187e1074612bc24c84290aa2154c2618287068e189403c807f0e92265c5c091b08c4b12bc1a385530aa210fc3f090f5132e46c44b180470ec5130e00c82e3087e0e8c24c84290aa615443f084c30c4a0ee403c807f0f220fb2312c01905c610fc1d184990852154c2a887e109861d1487a8187077e116414992a523c60c0c12545bf8b5215a2261c3a3168a0a4a214c7e1078e0ef400480b914be04fc03c807f0b1e12e401691b1085a03b420092c08747006421f82e327e61f841d1828709b2154c2618cbd0852249c25b8877047a02e41258459077e297c5b244c3803210fc1d184d90aa6154417193f30fc2130c03c807f0b7e1a6405c83570b1e254c5c28c388b7f324c4ec9247068e1ba428144c3803210fc1d184d90aa6154417193f30fc2061c1df85bf0d3221dc2d384c28b7f1f8464986f7096d13669f98107078e002405c813f027a01fc2c7895314050e8e00c843f27e61f8409785510aa60e8c21484b70d3218921d1c019087e04bc17193f30fc20e8c09f813d00f201fc14984d90c5e4a9c4f8889f14061b3a1d1c019087e0b8c0c383bf0526525c5188829049504be9f993f7078e002405c8c25185500663f08bb10aa6005c17583bf06aa006421f812f024a4fd41d18cbd10c616fc1438c288b7f005c1df83a505d60a4c14e87e1008e0c6e01680bf017104be24e843f05d60d543f0930b05260ce40b881730002244494c812f080202362d4808c825f04bc6138007063500665d88017077e0bac2a987e10b7e00641d283a3197a10ba00cc0190b7e12bc1a384a3037e126421f82871762005c17583550fc2154c2a880472362308c3824763a40a2e02382c997031a16a42d3808c8b7f00641438bb105d60d5400b83bf0aa615443f080470b7e17f438283a5074632f4095802d068e1d2410489968b7f006421f828717620bac1aa8017077e154c2a887e10b7e4ab49728763094a134c1a38181132d1d8e0df92af0d3221d43b189112532100404645bf850e005c1df82eb0aa615443f0812f183216fc252869d18660d1a2dfc12f06aa1f840df80b90b52001c3f38763122100665d882eb002e0efc2a985510fc210fca6582930c5e525c150824f280e00645a283a5085f011c2df91b080330d5409587e10aa6218c1df8551008e10bc90783a507861f7c016869d0302061405f80190f66028a217c43f086a30b4956842e97632ec41e349f78e7206c44fb4b2f86aa2cbc1f183e1054a02fa623c95b269625d261ec21b1e9130ce05c8b69054a1f9a5b2c07900fe2d92615c13f027a01fc501ca69248e280a614c2f10e0a011cab54c2794ca0ae40c981210ece24425c0d1230142309a217c43f0fc206fc217924707861d8c5c04c27886600b2611d12301424cb42199205005922fe8f881b5117d2706011842d138117d690d85f49647525c402457d964615f24d1ce99050a380a0d8c1b113450d76196835c95e30cb48ed480595e2201260cc67723ae0ae40909298805700ac4818eab0c1a3b9a015c02b210e3b525b2c02d0973008c25c856493e310fc24d862f292e10d2261c37d0985276652d84b69227244c4c848a793b227c22e4c8a70b922d924b8c97508d625c259ac1af24e20342141cbf10506294246ecb35081e2ce2463c911077d1ade207846b17e90db61b681f503ee3792038d0a50a1a4ac2005c6b7001601c22ecc4f70bb10b1660c82c48e8b229ca0742fb8cca0bea2b5c68b2aa102fe05f8744846f15ac11b47478fc2000c46e44ff8fc2000c463420d80360832211c2db0845096627f8258898307043a344498982112247fc8ff04211ec625f87b0904719dc41149d38c5a51a2360c56b13a50c36360830c89170b74245479583721e522ecc4ef0bb121760d2885c85f719c417d44bb8976493260fcb6d2a1525fe15d897e8b33166460dcc0514f92e065c0891098330b7ca614c0587422cf254dc18b03262a6a5ebcd9103f23a524c3c98701a5136621f9497254e4a9406084d900592c662c482b491ab23543a74563a8fe256a182c599018e0c1220dc41b0ac62c6211bc23727d922fe03c880c84f309e45eb88be97fb01fc03c802c914f199c4534283850609f47e34bf1a0822fc4a43428385063f1a5f8c60b0c1e411237ac6f5078d) (ReplayFast.packedGroup 6 0x196c0198051096206e40a182e5094e037403a807b268202040018855023202e4185893a80a30b9409e80330372037411e8091017201440a94117a0ea095a05bc3310af900ce01980b70326037488740b7806606e488f803303724d040ef808100f600cc08b80b70fca06e4001823d01720f3c011830b032a22f41478269039208143329081059d065601980b7005e31b205bc1df01ba02dc0dc861f006606540ef84a5068e050c25184a500f606e400180b9231a089c4878669092602ac535820d128d0b3e2ae836918863d848de860f265106560ef808100ea02dc01981950372000c06e823d0172187c3ab8091044e0454055886b06160b3c49d430b8b2a028453542cf87da02845a58c4284cb000c13241df8066035a081c31b15b904060f58f14816f00cc0c5810080a3089c055403385ca0204001855d047a0b9401980510372128c3f28081027a0374048833f000631e42a6877a80a30b94252807b00ea04f415d819506920a3421f8493061500ce1728033000602042ae403380661f94172813d016e0b8c08182e306aa0b94040813d032a06e400180dd01720244437833f087229d40ef869f096e4b2402883ed246e53b20efc3550bb61784436864d095e191c0699573190a2a7452e8c4082070d543f28081032a000c21f842d085205a453985b71fea087c74e40b7847a0b9c1728033016e1f9400185e50d3e179c2ef82e5010201ec03a813d032a06e406e80b9012221bc433833f087212dc167805107da2d4c36b8b42816f1f9403d813d032a06e4149843f0c5e525c1348449254e02dc19f875680670b9403d813d037200cc171835501ba02e4048883903bd00ce172813d032a0d14173828d087e00cc25b834706a60e92019c28d0b2e19443258103047a04f40ca81b90006037405c89470066024460a8c58868b0b9403d8075027a0aec0ca82e7051a10fc257849906171074222843485f32bb462e8ae715d10a0e001855c84db467c11c874f24ad099686d8a9c84c30f7425b425b9fb6374c8f58f0c81e303c412d41df86820bf40ad815f05f2077c8f0425b813e12344864195800606e412d8261028a02041a2807b00ea203421e81430962129c08a81192542139427484ed0f6a065419c93dc832b06e40a181950326020403a800304d909861fb808104c2099412d843d05224a8427484e5000606e494781432232045413493b90172251c5358669231a2a748de426587ee03740408261254213b42748003068a01ec12d843d037208f41e780230506129484083490cca09e40a18a5103160464475826506150a0e12d81b907ee01d403d808104c24a8427683cf09d213940018345087a09b601181430316046c08c8aa704ca09b42ca8c0b0866517439f426180060fdc040834500f601d412d843d0372128c1f584af0286064c08d859504c20a543f78291276a21ca130c1190236045413681c504c221cc17b82790dc20a0a136c26d18f653a2136c26d14e61b8481e426d84da3dc2219ca7306d10fde06b825b87ee01ec03a813d04b6117c59f843288bf0fdc03d81b904b6020409e84b1254213b40a9843701ea02dc217c23d0121106e33c80aa87ef1fa412d420d90aa47bc36884ef07c2083212bc2570a050ebe42d80e0861705a4185841a86d3551c7b2425b84b60b92189c45f2085096e12d8313087a0a4c3f2813d0372037405c823d0bc603ac435809d0eb90c4e12d87e5000602041a2843700f601d421e81b914ea0c4c25284af2542139427383b105ce037430f8b83153a2c4a189c43d000602041a292dd086e29d412d87e503720b9c06e861f067e0c4c1d792a109d20da21d7c43d0006128c34f80b909ea1d742db8231266205a21b4c44f02d229cc3bd425b810210dc03d8075027a06e412d90f72b1a199c337867b075e20441b492a109ce13b41fb84c886d30fac264425b84b60b8c04083690ca2165c32584af25421394274823d12010da625c8d750e0d096e0018081068a10dc53a825a868b14741b4425b810210f4094800304b60b9c25c84c3068a18e425284af085e16dc63c8ebc898706e406e833f0c3d12e6040865a84b7020403d813d0372000c25c83550542096c2578953254213a46df85e31022166a12dc1c503720d145fd825b016e187a25cc13d28a206e496e875088934a9c2144445857e207442088511106217a21ac7490867178c05c442d810201ec0dc842d016e21ac3ab879502be42a46108007189510be39f8a7320a63b9c8a38f8c874b11141d24429838a4c2c1d2c1b908621f4443543698ab20da219fc15f0fe10b3e87b958d059e2ab218dcbe90a922faa167c5f92706016c1e984c883631ce40d842098e7227dc0d4895c825f064c07a80c0800300043f0843f025e1a64257849b030e12cc32a82ed05ce0d5418d8341017213642c7824b170a2a542fe8435040e1f8a097c00105da10fc3f082e706aa0464097921b063602e41048349218a0bc403f956a84131f8489e8745074a32f49f983a3078608241dc842e841344f43a282cf197a10fc9fb83c700fe04fcab5802d067e08242b9412f80020bb4173811906aa10fc3f0831b017204bc1a4834302e21274178930b045e08cc89688ba825f000417682e702320d5421f83a30852525c9858b45211e0a84125812e8747431403c83a28853000418d81690172)))) (q (q (ReplayFast.packedGroup 6 0xc51a815f0da24f5c051830716760f2418883390642114c16e9493146e28b42bd91d888a727ec4fe899113ea009e346802686430b6c1708b17177a2ecc34380278af6484a006c0330a12083c3e082bb00ee01f440b802d0632003401382ad855a0b6c1708b78855b27a416e89e0804f003403e82bb00661f04107881700ee142401682ad0f36000c51a8041069a009c346854905c20b74ac08c8b13e618742f683210f121e7c2bd85a086430b74170857f0b06161421589bb000e306c1ee88d4804f0034156803318ea00cca13800d08a600cc05c8321000628d42bd807d05761f0410788170a12166421580270b06103440c4453800600cc51a80b90af6003415d87c10f36083c40b850900fa27ec5d785550b3210ac2c1845306f202743d2445389461552013c4a306f1003601987c1041e01f415d881700ee14240168319055a009c585800d157d0c6630480b8801b00cc4db8ad103560aec3e0879b15fa12fc0018a350d0e083c135861d0632418c390871d0e3e1d7c3ce857b1002114c006949f0afe160c4a3848b15ed0036343800d0b021494944445395fa00cc4db81110b6216cc2d7845309d62bec2538a42804f01f415d80330f82083c40b80770a1200b4156802715a60aec01987c10f362b242f684bf041e000c51a80b90af614fc3048abb064205da304c625040a093c33b8671283d14fe001857f0b06251c563848b81421fb20bbc61d0d1a4a243cf87c50b42182431f4027800600cc51a868d00fa0aec3e0820f102e01dc284802d055a1e6c16f89b9135e17b405c848b0af605dc4a3862503fa009c4d241778f3626bc25f834b0cee15fc1598245049e269430e92890cc61c7438a856b02ee0bca284c2bf0fed0ab6019820f0006165c15681c3128d0ab6019820f0f820aec15684f709d22492156c033041e165c0018947017200cc107859700fa0aec3e0881700ee00b402080bf055a4f3c4cc42ad806601f415d87c1041e205c03b802d0142165c06f83e9013201041568509279e097429f86508cab00cc00189088ca3140c43380be8c9b128c57d41e58cde199c08281e48c8f199c15088048c87062454b82dd133519064b5896508d625a2312c023002608142b2461580660bb2301c2bb01ad17e60f891188bc709cc65942e9852e0ba2042c05b076e02122f0c26b05cd17667ca82231c9117160208242811307ac6654087810e00cc0444037929e00da114c667045116ee9fd89c11621166e33391068b2b0bb49eb82ea8797193432382c9079511463488612851f0e042c6839d077a100c84a85530aa211420bec17d019a05ba0abc18d02ae0a3a291c0b711d5017e00187e10b5214741da853106fa140c2b484590762017c95f44ed89da148a000c00300010cc60c883308afb00cc121457585b60d82291c39d0a46225c20444ed873a13b22abc3c9236113b633486772775123e276877887bf0884a98413988e206b430a81388507231c1e342118422034a020c04107720a0a07bcab31c9901062ca80330082005c849404181ee146c001855d00fa314c35485950082037c06e8033002e02e46368c4306ca4924991921b023e23fc1028269038e0a4422e4365894e129433e40f78082000c899941501ba16542ae807d0b76251c05c8033002e155c29786a9183a321411e80771386037c2a0806918da0c4407b918d094e12943418349068e09ac10282f7005a4fec07689f9186a201c301857d06b6160c1b28519252e1c84429872b0e661bf411185750e0607ec72a848f1c7903de636831103fa000c60e8c53006613649248ef313a252dc07b83df0e3a08143898c690b36224a2ddc003226650542ca80410066270c0018017128e3f447e08e571f5e3ed46058a448b3700cc00187bd08e235722cac0410aab00cca1344fba8360acc2e1850287d30d543e04127a44a261a020c03313860fb40208499024e4cb43ae4127808212642aa807709f608f401989c301be0374001859518a653b41f480910046049c0018c530d5200cc257947d0a3633148ab828b2266266227dc4fb004a0fa22aac033000615522cad21b008212649968033002e23422becfaf1eda3bec7d482d51f5915569cd855507d1010606e800308124d8c1418833008115be6fc821b1c11010606e840900fa037c03b867f0066270c0018c1d00811566019801689d713ac8d044ed8eda46d226cc4d9173e06ac50a44d98366237a264c68b0c85130e04580d688d3034c1508468897325ac0538a82891f16ec65981d50dcd09de13b9380891b005400e808688bf2e14616412f831a04ba224c3a70e89079615281e4888b1a1441f4435870e011a219c667282510b65ed8bcc867f23bc19f8a62842315bc1084429965a44fc58e43f79e52536c6f343cf865651621d2cb91065629fa1c6ca83172a2f944698bf286c7411c1118e9886a70a7c0288090868b0e34023433f881a0cfc530831514dd0cfe18f832b16e50cc622782b88637067449f80d286174ab497242e588b214e42e285fe859f088c794428f97b208e204ec09d176d095e5f2854917c5020604f808106c5083651e8a830a922a020efc8e514d5072645b8f9504e63bc20dcc519201506560e080650059054e10d8f5a813b2eac2068bba8103123c1f3407b808e21ca03ac23513cd014604e830125e6113a019c2e50102) (ReplayFast.packedGroup 6 0x1f1c94d4019801a037c06e807700fa00640778c42804f3eac7d9859f1f610066013800d009e01dc03e80a90cbe071401980dd01be08f4075802d04ba0fb4034800300320ecc084818b09e2028c048844f18d231b4188828b06ca492440140a980fa071403b803301ba037c006823d004e0974027879b073a006454d80a905ee31b2054c23d01be0374317872e8123081405c4019838a024435a80a90f36006415b40a98e5e4a9427885c708ca0eca013c027009e003406f80dd00ee01f402080cb0152053472940a98082296401980dd01be03bca3980410196088c7dc8fc51e063efc1b3805301264d4c1f880ff0e821cec39b89ad00761aec379800f0e961e3c37c80a9214a03e420b81390b0d03be0e292c3014203ba0a6c1c51cb2393c6358e5b1c22167c075876b005a028472840ff906a088c43040b584f2294204ec59f0f8d013e00186d1004f310c006c04f01fe0b8405a803300fa01dc06e80df001a009c1078003146a1f041f482bb02b62c5c04e8177211617f4092841d10d21f445d986230bae35ac5de84a506f1027602780ff05c2053405a80030aaa128c04e4177816a013c07f82e1175e02d402780ff05c200cc284807700fa037c06e83e902ee02440ae8bb3001a009c0ad8b17000628d41018379042b128ca1342038c461a4c23f8557284d05de07f804f02b62c5c0d0803300fa01dc06e80df001a009c17782e114ce000c368814d085602d42848a350f8216241e4817706f211b4a5494270af612bc5de4177894a124c190415b806603b20a6c04f01fe0b8405a803300fa01dc06e80df001a009ca7c850907d210248ea80c5082a14f45d7814d10f213048cc9426829b00cc1e482e105de083c0018a350f820aec58b8a67029a0de48c684a50cce056c190414d83421a4c236942720ce2ecc24784cc81ff02d4027803300fa01dc06e80df001a009c1078003146a1f0415d804113f6152407f899101721b4418f814d2302001c4f9817706f211ac7af8e9d043a41420bbc3c900664634252866708a6056e1ee8868829b003401980030da201040278a35016a27ec0a69427094619520a6c549062503fe01980df001a142403b807d10f21f0406e83e901221a1442b8203006601f403b80dd01be003401380b50082000c51a8509009e27ec3e083e910f2024442b8685024a27cc2f6817713ea188c2a48c8b0d1a0d3421585830f621e2432a879f095a16842bd9580816b00cc02782dd05b602d44ce80ed8962509a05ac04f05ba00cc16d807d00ee037406f82bb07d21f040018a35041e1424006802701da289c25f8695069a35ec392871d0e3602d4016885710d243e42f585fb145a46a431187890b06287c0ad8006816b000c0198a3500fa01dc06e80df001a009c6bd87250e361c7418b81a5029a013c16e82db05760fa43e0820f0a1203b451384bf0d2a0bbc1a680ff145a1f44084817f055e08b420a80a1042a26fc05a842a855f00cc0bbc3d7284d03fe38984bf069a1f0431190b3237609140fe80ff0b12056e1e487ac81ff1f041f482bb01220ad404f85eb018a1e242c1842a81db00cc2fe9097024a21a412280910fa2052c43c8a2d01fe2672027c03300fa01dc06e80df001a009c284820f000628d43e083e90576013c4d380ed135e17f484b812510d2091404887d1029621e44d8898b01ff188c18b8d7b24620bca076c003006628d402789b7134e01f403b80dd01be003401385090f820fa422084bf0bda02e411681e1062a03b40168857098243e44c589b11af6188c392815b284e1e0432684a90fe60de2076c9a7062a26dc076898b01fe26e42bd81770b0626b4101d235284d03fe256837915f64492076c023134e35ec38e80ed135a1664a1340ed936e1a341a685830f12509c31183d71361013e076803300fa01dc06e80df001a009c284804f06220c7c3e68a3a809f00cc076804f035a06841bc84a71475013e006803300061b4451a80ed15a21a34421807d00ee037406f8027069a1424107826b0f820a5c027810910ae04942c48ac9079212fc23785ed284e0f5c1ea8acb158e05443118583221a198c3c587150ede1d8417a82f309024f5407f820319660e4c1fc87090abe15e4271404f8066509c07680330a1201dc03e80df01ba0fa40488879147605745658ad1001a009c15784410946013c1bc42af806601f403b80dd01be03b428483e9012221e451d8ad1000628d432684a306f217742578ad281db00cc03e807701ba037c0068027069a14240018a350f820aec16f869501da052c0c5815d10f22c0452184bd0c460c5c6bd87210e3a1d7c38982f3048a425c15a8afd0bd617ec08887892352160c57b923715da0e44326845481db0b7c0198003146a03b42bd8b0b02bf12bc57640ed80fa01dc00680330f82037c06e83e90122049415482af0a1206ac0018a350d2a0b7c01382bb062a1b448318b190e4a0f2438d80ed16160b7c01991b51602125457d842281db06ac18a861d23b5009e01980ed004e2afc55d82df1349009e0198509041e000c51a87c107d20aec12786b501224f5c15786d116762c64187830707921864188833902b6057c5688ad31596009c51d415f85be524c585857b23b5056e4d389b9131615ec3ee40ed8066142410787c107d20ab4127815f005a03b40ad865682bf00cc10787c1049e)) (q (ReplayFast.packedGroup 6 0x1e9c393946d14d9191e019899486bb0d744ca8033125e06bc31fc57b15e10d760d582df0af60d72208c4ed150e1044547800327e624bc04e899514da124c057868b065a2a2c8ec8a9105be28fc03582231669104653680d9132a15ec0d5832d09264764545428f851e29b206cca6d006624bc20880690c8e28fc52b9535150e036416e8a9088232a4453688d70d2200cc49781af06c21c943c08411151a18fc8738a8e8c8f00cc49787e100d201fc51f82c301b22a1c908839d0cee047c59e463fa7e62a340a291af057629b43ea8033125e046c2079195150d10469f9857c81b302bc20880d9152110461f780cb0822103c317d3f31519188e0c0888a8c3b00cc3f087450a6211ca304d0f7280518166cc82211b1117ee14388088817015420545c989ee17222eec4af094a55c2266d1bd0cfa0c2213dc27b099903f607e832708a9175e3b280d68b8f4a8c06b41e78d4e24b2082c10503cd11ee00187e110c508c6118943e88db194c0ba419ba2ea11ec236819a82c3058436f45c182c21b920bfc16102fd16fe0b086ac8b6705843c445b1a8b62e420a0d171028116be08c84a884ab09541a4459f8cca1a649b645998a360b2428145938252005a0b0c16104462052005c13100150c4e28b83128b0f01fc3da4585806627520c8c191089d0d5e8d7840882ab01e41ab40a391da0554051458182364262201c6910eaa100a1c9c3930eb911a617b8468859b0b3448c457f844615ba2bccee90446381213ac27502b609cc2ec427584ea226a2b4c099244908ee2bc8efc820315a441a407d847601f4080457983d607dc793457583d607dc799456983d607dc7104411925e2a1c2088a8e847b08f445140a9847a02a20e6c23d03990a9e11e82a680bf08f402f4099847a02621e5c23d07950cc611e8330824f08f40934469847a11a21a9c23d06a5117e11e845e80a308f4028431b847a0c6a03ac23d00e90c1611e83048abf08f455a4557847a267a136c23d04d9113e11e844e85e308f41784555847a15a22a4c23d0d810e0e11e8382866708f4199453f847a254a29dc23d1709149611e8a008a1708f446244c5847a13121fdc23d07f50e6611e8398859308f41644509847a43e2275c23d0ead093611e824c849708f4125419d847a06720a3c23d028d04ae11e812a81a708f406944e3845e514a11ac235258d104e20994a689a3053c5a044cd84fa056a264d42716662d7a20cc4191585130633789da897f27bc0358ac4897b2a740019570897331146f741ad835a068454641a5834606944f7803312b512a611e81b51091123e08c9098871b01141c6448b8d122dda240c1b51019024691b8f7f012111fe2c692370b8108464e28ae880cb019497c41e5847a4be4116801b03ca084222aced1044637f2229c453043e088c7ff44539d4e0884737442d8b1a0abcac442c58c361c7c3ce857b0991062e0c58a2884bb0b144538a1e8277144c2da409d84ba24ac489403d808208ec77e8835085a142c01e80410196218404e8c3f09a20fbc265813a885b0104115437d86fa53521b5c36b01ce4a42211c003006626d220bc1df017110161c080008807069404a43f9801a020a1f4c55904850f5e00b813f21010ece461800087272d4c7bf88f112450e3602d83b7010d0df61108c3c86cf28ac77142e185c2496a12bc25715b50d96ab982b886ab0d542fe812a831f01140c74321850e23ca18fc29d0c090c5e2a78368862b0a2c995400b807e19cc843800b0de10c4e377878d0de200fc14285b10d424d52012c0250ca1013e0c6804e851f06ac2ba41cf839e0a3a15ac0151381007e00f82b484db19941364307801a474a06dc00d01b5082633b8646810b0114042417980ba05e20d8c209099606c217dc67505f50bd6020808a817f164c05f41b38366132c5c4803317b90bce2c787e685b714ec44442b580223012157c5310d6509b6338898e84cf2cb459386e1081e213212ec1a10346069448d42478066005c09d423789de2bfa09dc237001a04ec133921a82770034020806900064ca40198a07171a1f045da81ab06c21c843698247021e04ec9cf94e30a9208aa123cab116ba2d6c14c8b56846f00340018b8d0006003411b8033140e0b6c5ba4237801a00cc0018b8d00d2281c0d5842d249a468c36987210042459c5f4415382a6411a101c2030d1e1a445c8420397d61a5c5ca41dd9292029c525415b82b63bc20e6c5bf18a5071613582ec831f01640434177808a021a0adc2231c1505364b1907c80e314a4038413989720e32090d19f0e9e518413640ff82420ac207ccac1148503be53291c281d7090c05c858f047102a609e82f0814706d401987e111da47ec5fe90f4812708bc05c4091880608dc202407d83ee08ea027c18b031e23f2013c23d06f9006606b800d8ab20032007c00f04460884709400f9e1a087c711400d8032013c00680330082009c12e807d1ee63ee41b38f0300a63f1472d8fd518862184286803b01223efc04993530e821abc379800f03ba091c0e6409187d6302a03ec027009e003402080030446396472988350b3e282a013c04f001a01040138e591ca6396c7088e4d0b3e183203bd23715fd009e0068019009e010403b8027118200f41bf87350de6088c0208fd51e0607bc4838f5c80ef0034027804101ee00f41118fd51e06) (q (ReplayFast.packedGroup 6 0x528c0b18541078e0f14a3483a1073e545405c854f03d20e1c52d830c817b0db40db839d058a27bc50a8199142e20dc50780bd01c10e760cc8a17035a15ec50d438f828e0fe2070c0e1001a27fa1b6c19904850b1625380d9035a286c4f7832f2342066450b82c50926284a11ac4a701b106b64ff84a50332285c4f78a15035a247464684b31122036419580a7082619448c09248835b28540cc8a1713de1a540d680d926e21c943c0836d249208d46ae919286db06b406c8a1513de0a661959124846b00348ea9181073a19dc2c88bd5086e0efa0d6c9ef095a28640d681b7001a436a0d6ca150332285c507829913550666a138199142a27bc9a58199142a27bc8b387250f0227fc34b81ad000624740d79249099e0dc460941ad833227bc50a8003123a509c4ff81ad141e103c3ea41ad93de2854a13934b143228544d5854113de49240d6918105d6275c4de80d700d211f20ccc003123a27bc50c86910926284c25381d701b1020e0cc8083071e4fcc5b89427186a424a0ccc0d70eca020c34e81990b56469c963823a8107171c0cc808315da10f45f84083871e041c0cc836d000608ec5d4804500b2020c90c8385046a213c2c58ae5212600243868cd91641162e0cc836d008a000c11d8059010625f42ce8747046a213c2c586850c8a16bc5af94fa8c8b000c02c8083020e0d1c15e8b5f18d1162e21e8294846b06642d3823506da08d40cc85a70b1e162c8d4823a846b06642d38aed17e20ab4334870d155506662e380030332041c34f8003046a1a6c0a287ab0c891a7e1c7869f0d362b5234fc69d27e64204a1381832126119c61a469b871e1a6a264c4c915c91a6e00185d7046a0f121c7c0030d3508d66748045046a320c4cd838f21d108d667480450d3e041c3509219046a1a3c35381890d6e300c3218437087a1aa42218fc90c0e3f32354cfb70c0e3eea353c97d21d108d60228ce9020e1a843f090930fae08d43218b5f15ca494c59e46a18fc22e9c1fc93fb00ae016492482b71472424a34fc97719d2245a0ddc2ed05ce06ec8b0469b99d2035a347c97112f1193e02283f88c0b1814111821f1ba519265d682211e95149628b8513208d0416324864f0a4a01d408243fb8aa221f2148c3fb05211a362d385988d13010c01d8e7286f70304016837b0df519a628f85c308f514de5f6934b172d13162f581070a82100a1bdc09f085d074e57995892ae103ee3ac8537081102d621e80b50ab202d41bd80fb0d1a2ea40e984c512523c3ca6c86692455074e22a81d3170e1a22346c381016a0dec07d84c5061213d422981890cd3181c3bd44c587ae1a741f440b586f603ec21e80b4871f06340c2897d09890dee1bd83b70e1d0dee1c784e70a3e0e24346866906f63fb41118e6486f701141bd8af28cd30e3c28f80450a3a02d400b8033224e19a4a1a468d808a1a2e0018602871f01141c783eb008a1f2c04340b5852a23ac05a46898d363faa343c3d307590dee3ae80df0066021c9cd814704260c041498017138d022634383bb1cbe010c28c8e6d06f61cd4379821b1c52315c7258e1301121152343c68702f6392a343c26b0eca397c725926103d602e4709822d0eb919fe2e882948cf71dec11088a48817016c2054679826623321fcc3f9010d02c6058916f252d19d603c807f0d69198e3a7944e8cbb48cc5f7465b83661134538465791aa08b4535465585ea035a0ebc14f03ad19464f78a17123a34f450743e38f0622841f1954927c610ba326c1bb24f9191e876824c8aff09342ad456f8afe15bc10c8eb08c5f0a7414390aa8c071634a1a45f193365624641452384f20a542918a508b4704c470142f3911a2544179435f80660baa055c0b9044e02ac1af4035991e00d2235c52f0495108628e8aae8823150c0ad434d869e0d2c1a68b4886bb07ac77b8f111d521b5479543518b461fea179c94312be0b0c4ab42df87da036214dcec7044637ea0e8c1d106a2197414d425d881e0972156c0030fc2177c2f38862851f0aec14782df0b52083c3e0879b000620bc13587e1094e06c41bc80b90986035c2a8806907721d94179923706ba066c57d877106de1a5c15690af231645ca1aec37906ba10ac20781eb1e490d761bc8aa3081e322216fc0030aa6130a147c2bb0006130c3e080b90d0a000c41786030772129c90d8f610a2a1f0c8de41ad942254d43d540d9952206b41478003125e0b7c4ca81a901b22a242378a3f00d6468c3698721012a29b216fc2df14da0d7454681ad26950d769f9828e85bf0a3c06c8a89152211ac317428f81b22a245488a8f051e11ac54684a5152629b4249835d0c362a2a147ca91147e31c454781ad01b22a242f68b8f0f7e1c9c53681ad107a0084323892e835b29b446b8a9081b329e454881ad125e10445468a6d01b2265416f84711fa617c42108721081e2a3c3db8a87051e295c3ec85410c990a3e1ce90e903260a3a326c1ad125e10445468a6d152203644ca85f1081e2a1c1ce8fd30e421b4ca25806907890a3e2fe90bc835b000c14781ad0cd2475463b8411894a104454941ada31a2a440198995151a11c40d695530066265454887850e4e3f4c536428f9522000c547868d006626543268a8d272a1e14393828f147d19363268003151e13b42528a871526160c90a464d806626540018a8f1522) (ReplayFast.packedGroup 6 0x25f401980ea82af01342e28144809b0734026857c81c700cc3f0881f10aa03d2026c0e3009a126428d855b0a5a14c421e8aaf2ad2068c05c85a9246e191c3128afe809b068c21c815701c6073402682e305120a3413580330fc2177c21e83fb017216a43e7806d02d60db48d8416b88aa04a43d1958d0772096c0b584611fb105ae288894122b203947bd40e3839a00cc3f080e3009a068c0ab93f30bbe12dc2a8851b0c5a0ab421c82e30b52092c2ff82db2b1a0ee487a91af0922241407540e382ae146c21c804d051a07342ad843d0a5e14c405c824b246e4fcc25e8ec105be038c0b54157839a0134146851b0146156c296956905c606d40a080b902ae23b20d1c5e5009904be22892df012901360e680330fc2146c173804d0b862274150847b0256068a026c1cd05ce046401987e10a362bbc2a8804d25920822026c653039a146c173811915de4fcc2a8859d00661f8415d85d10a8212142d482090b4e21dc06993b7096612bc24d85eb054a10f421c804d077204fc03f812f07c60b7c10582710312100c54b412f825e43a2026c5610c7204a487a91130a9a115401f825b13ca013410541cd998a073427a42e585ca034a243cde103da3c82230c91f1b9604ec78241cd85da121c2308cc50fca146c270913305d60a942ef83fb039a46c2270c4e1090e11841c084ef05da121c860801709de0a242308003077e02e417591d721a231cc07544e185da121c2308cc50fca146c00b83810bbe0fec37a4485a5924554242448788c2121c29883b90166331427090c1186a000c617806b0c0913869db82ea890f10f42308017077d118628d855b0a5e14c421c8461090e493425190fa890f331427a44858fca0822155c56d0b52092c155836c884721148494411939a0a4a205c531000602e433180ea87df0cec4324399890a29a495791c680e33a740388e1e864301bc6d482fb947a2b6c5618ae31056234a14cc66b05d509ee33a823c843f1b245ad42098b521a320f1c399196e008c91280ea814b02943ff40fb820e119a02ec1e300ba03ea0ccc199109d07ae32e896a83bb0a242a541cb932229544c541c99046299461c414d84862b3c0e48a4103962c0c0a682988397128c57541c989622baa0a6c42308e202f2093c1ab1302025208ec127188503c65f684712a7e2e5a071d45d21ee1eaa046c223011903267bf944d0815005607890190372038c82a80c902b600fc00a905705ea0104094848d023a016c02a805920563cdc1bf841103d61cac2ec8fd70e6e08f485188fb0882413c2e68486823b0324071801520ae010424682f5025203c40ad90191d4e10442ec811d1e6e07ac7eb814d04d60a041048fff05f6092c2ae414d82b606e4481845302ce0a1c0ee411d802a138482b401581e2406407180c903de07dc79b8fd700b2005c75380870252087c00a84111ffe0c842ec40f181c603240228765010e415c02c811c81c7038c3b2850701922b5407180450192005c823803309462b7c301892881c740640718ea724c2114c10c8f6916a60bdc0e440e381920fb456a40c981c63f5c00b90470192159479b40e385760fbc0788079025209ec0ad82bb001a0ee41dd904720aa06e480c93e70396150c8ac81eb01c617648278f370b9a46ac29991ef126648dc895947d0c8503c60ad80f12032053482b93e703d63cdc02c84e1a5f222ca1f7d05706aa07dc05e414d802e3f5c0fb80f120324f9c0ad40f1802e3f5c006808507760d54815905709c207dc69587970de620840ad40c9827a04fc03c80c903724064078814d20ad03c694b872d0d4a07bc355859d2605032682a800d076e1d94815905709c207bc064878f22d61aaa064c73720e24774851935311f64bf41f784412072413c11380f1019210ba2b2cea704321a147b4414d8eca0ee480c902b20aa053479b8b470bb2164c208414da0324a5c3958737208e3a9c8ee935311f60fbc81c904f029a22c2283c355017913862898db089b301b428380b6879f0f3c63b448b8066000c504427589163212066c0cd01b1038613a827d01c113162e884c4899f44745d3804500b200b2260d1a11b4642e2256c30f25b61f6a23ec2e310d1116e20e90f6886b1f041759092872f314c1cb44139252071c13343cbaad22abc5a584e10dd90e8630780bc873b01fc21a436d89ee30e42aa4355a4b225fc849432f8cfe39ba162c58f0ac90ad689e83550e8a116c1c2800083331f940cc41a58cca13020d0c1f727cd02062aa8080831b194c63f405183420692027c181009d00a60c68050803f00a415a401d803a007a03dc13d00f509beaa48b2e84bb15d443041a38a360f2a0bec1a302f9045e3f2811680a3060402841e99232097447c41cf849e0ac20d6d42d17e901f603e8101014e240a0afc3d1018903860ad85d904de09d206dd2ab01ad0336053894a817b02f406d8b04817b03840af8ad1017a2bb4070815f1616290c066849916010666a0c85db13d903862588aec819b000c4a188d3065e461c892840f019a2b8457b885d039e2bf205ec0bd01b7128c57640bd96122c2c5688a43065e2c148e28943006644948c394e315f6103406d8af68167066450b81ad14360b1450a89ef09b202f406c91c523420cbc48e871f0e46461c3ce87a1016627fc006857b0ffa18fc91d89ab01ae278c30c86591426))))) (q (q (q (ReplayFast.packedGroup 6 0x2aa4920821280ef0784001804900ee12d44154077838a1d9400188db2ad201dc00181c50116072c00c853101b6046c84c84cc83c3000c0e281e111b607341ba81cb2ad2006402491bd06121f4c116821305ee0d720f0c1cb124236aa0e5c1cb009246f40b5822d039f01a4111951e8397000c02481cb105612ac56a41cb838a0aecab480190b1e000c02485a9237a0c2412a8685045e078c1888edb05b620ac554850b0bf507163d7818d06122b7418891871585063602491bd0d0a08eca6f816a81f3000c147882f014e02160e58b1701f101260428e990266006474a91bd0d0a386c2ce860d0091021674b8b0f0ba201240c68e53134602147208287038a18e41008e910b7246f20e2c18d03c23a5a042c0491c06021426f418d84fa0aec0e78048826702e402483750d1202140c68e7d252e1cd435c813303d636440e292ca83d707ac1f48e5283d704cc701804927ce07dc10141338092380c94b87350de63a64339813307d224843714133826636420e2c06903ea2f5c0268e52831b063406b818d1ca601242e28e950342380a0c6c3e9009214640428d91237a105470d82430b6a00cc0e241338092268c93091bd03da1a1470d40859d26021472981331c05021609485a3002e3642024ce0300923a640e686731d260c4c74884371ce5012670180491c0609cc1408e411cca06347394049809207ac73940499ce62d840e6820b025209dc6c88e930266394c02680851d2e3a543e48e7d299a4f4c375846f0e6e012213bc1cd041604c4749420ba10e1434101c0191d29012674a81cd1ce6011474986791ca6021473e8527073601241fc40858ab202120f5c0e708763a420f0c0b91c620c2472986851c36078413582871c06390407281eb24c207b41058017025254120f5c0e5044e39cc0e686730dd61bc483886cd25fa39f41c68d910ff23a4a0f0c34306924c9c17781671c82380c13b870b0e121b343778777039a19ca0e7d2610dc61a148de417b8dda00cc00882428053031c3a780290c3d057e19c8500802305ec376859d09fe2d2c15d815f0022073c1e580b927e613940018681246e2e2c06d879b0bfa080a0e7c00302be00443768b4b02f63cf42ce84ff0576041c8d680b90f5e0784340800717160f4c9e4850282bf2d2c376817b057646f408c80030d0a46b40e781072ad2084c46d80d680232d2c15d837d0dda00cc0bd81eb02be48ac2c68bc9052a0044a1a80d6852b00cc915858d052a068c8cf83b10a7246b214acf3d00661f843cd85fd018a0f4c45583a70a06080e2f38295095e0db20afc37d0dda00cc0f58b4b02f60dbc10182bb05ba2b744948ad5057a0e3c3cd80c50792057c56d8abd236a1dd43939172871f0e3c30880d6871f0af455e92372b122a841e8918915b50af608c82bd27ca073c083919f08fd07ae0f582dd15bd0df61be82dd09462b521bec4a317910dbe49b82dd12d50db606b853d16fa446219ece4f07e2394218dc92d12b225b4260896680bb48dc02e42ff87121d1216dd4e914390b26022838e858700cc00b950c8563083c21142ad8af62c1a155c63706360bfc149427b83f23a8a0ffc9dd24d607fa138c22309f21a14a83425b88aa13d40988604837306e400c94fe8187030c43c842e84ab305c8de420b82d636420e6c0b9039207344908765067a088c250418d8a3e0632104c58704aa00b20e6c0b9124207320f1c19d050e0bdc0f18468839b547c111880a8387070c8a4821304f6005a0e4d009044639ca0b5d1bd061204b41f48017027e04f40498003047a15a417e8c1709ce05ac2d68765009a00042bf416b827a1a64097c2f1068d04b61118de6823b30c42248871117101b621c84648027006c00983f880330064036804d0a36000c2d485a70fc20b240b583fb0392035c1dc811d09461a1c1f6857118861f04417837924363d841b791bc823b082c2d485a70592000c3f0851b02d6013406b83b9075a01b41fd854104b604741048549039904763308003174e04b42f5811d18d904b62e890930166000c634829b0312304c096812f173d096e0b5804d01ae0ee4036851b24360734a139093249231b4269818d0d0a060c158420b80061f842d485a7059205ac1fd8571039b013403681cd1885082621c8462839b3d842b781330165072602685d682d7000c036804d09850066026816b0032090a0b5c06d009a19520abcb6705862eaa036c51b02ae01b4298855a82af013406b804d00da146c3c981a30066236c3b281570fc255a42ae847327e605aa0d1c97d081105ae28d855b0a5e092c244945d1025055e019804d0a36055c3b2879311b625f4204855b0aba14bc9f9824b091212f20abc04d01ad03be6de82231b0902262f7812e80db01340a2807f07720eec03c862312fa00cc3f081290a36055c2d485a70aa243a416485990ac202248f7956125f224cc254816b005a023c0d180ef039215cc0c6812b16d218b48b2806d261609ac22a837d0c9225040738fe318a23f720d1d2f90ada068a0b5c5a700661f842d4859905920134311851b004605ac3dc81a3855612b41c9416b80661f84026851b01de0724128812b0bd102262d380330fc216a42cc82c9009a051428d816b2246068c3da802d023e0fb42a4921d0eb6205c0c6854d15ca02247cc8f9d1f363e5c3a18fa48347009405c416b809a) (ReplayFast.packedGroup 6 0x16341ab91af023a1d9c1c48122825b000c2b383ed02470f24124841d21ee131421f40ff979612ac0eb8a8481f738641118f2081e32fcc0788a0c81f3090c5c980f917d203ec358848b224903ee005800d01f212c40db826481f3128c5e340df807a03761af89b3001a52744c4938500660a5c62f80dd001a0ebc0de800b0006032c3ae823116a61fb419f867b0c0a36a40a683df1e1a41bc0a440dd801a0ebc0de8033293a26cc45a898918be4e1400580030eba08c45a987ed01ba0fb46ae83cf04b5037662987e50a3a140c5b584bb09e9015e20a875c807709ec6cc400b801a000c099803d025a46f434282cf0016232c28681f9044600ec01980cb0246052413582e8801700f4006800300ae04cc1ba81cd009a1494407812d06c6088c77182850015032600689ce80af0724021803d001a0134292800306fe1cd437981330432088c7ac868501f1010630a803d81ae00362ac800d094600f2006c00d15aa00cc006804100062f1c0598bc905c21374252803d801a05ec849803300ae003400194e30efe00f202bc057001a05ea02bc37500d2015c06480fa80af02e401984a501be01141fc814701ba00348a7804100d2000c02b80ff04ba12ac26e40ff80de02d41a382fd291e08e2064c38d019248dc12340fb839a03ea064c033008a0fe400982470192310a02bc033001a03fc0a9805700b626a405e8ac318aa320456c41538066193a07fc00d295a12cc20f40fb82d603ec006855901be01140208033268e453c1fc82c9061206342c280ff031602f418a8bf081f7035c6cf803302a6373407d8cc51bd103ee0a98dcd1bce03ec01986730dde1e342bd88f7144636ea0cbc2970bc5063600187d3026505ae0e48c0702d600cc10782ed1b8505ae0068559061200cc554934705a22c84386819729f5054e1108de682933d9c6c5412381960fda07dc123000600cc0a68a35039a00cc0a494fb05da192414680fa829302e41168149039a0dd401e8daa829302e411681cd06ea000c1f4884b2401048e001803309ce053451a8133237a06343e98985039e05aa07dc0330c9253ec0a982ed06be0a1c1b3829702924242044c13f047a0c04227402f8112048c017848f01f5048e07d81b5017202240278c6d188601fc117890f09660d0a07dc0fb212612c404481e10f324c8a07dc4b101120b62076cc0f17fe50b44bd4089809e03b4044879b00061f842c080fb0aa60ee414780b9223a16a400c85a7188617241fd8207052103ee00187e1011216045d3911d01da1e6c3e081d507f2048c02d80fa83ab0a6c1358167008a53fc07b8c4318da0ce48ae821301ca13dc1348f73044638f2044c4b10111018e031815782ae0b2c16e8b4e82bf23048af408982be02240da928f16be424a044c089009e057c0da80ed00061f844be8587251e12cc24e81e1000601dc3be80b901d61a0c32b820503fa062454b8643186e25c41ad86b7115d0226027815f036a04a4135816703c2000c0348541077225f403b928f21d212c4259849d03122a5c321899b23e6424c14d868f0d6e00140d788d916c6303c60486cb0e7a022419691d903aa143c2e9922682bf07840af828f212612c4924415f8962078492480ed2126082c85f8667096219840af8817056613d4129831501062ca2105c4b1212607840f5c0030c8601da076c0ed091e07ac2588b5e83d71a1462140ed8d0a03b462141018ece080a027c011009e310a03ec2c50171013e0018685041601f402781eb03c201dc0488107125204040f380a721264864320420b8416013c6368c430032085203ec20b009e01f210ac4af0cf9082e849820b042905668748202809f12c410a81eb188631b434285a503c2080c0da897d0436056432b804e843713aca2e9092842b078410180911885082e0f5897d0c460784105850b09625172105c1eb0006310c63686850b4a02e41c6829b0252078403e820321fa39342a18e3d05ee077a03ec38d07da000c6218c6d0d0a0e3414d81eb12fa04a41e4820b228612bc18d83490cfa0bec135801929fe01f2105c4992659082621b83ec840712f403b420180ee42fc25e41e183964fcc10a81e083eb22b429141e18d3a1df49f980190b4e07849c380b9000644742698185094e12940fa87e10a76117c1fd921b0dae19f463641f581060e040e541eb8006022a0f0c69d217e0ee4269818521d1072e00193f3011507169f984b6833b0e6425b41498e561c0c29a8f3904363e1a07cd0472a3e2dea03bc0b900ee03e41c08375039a000c0248083057624e4253951881f346f40e280f900ee000c00c80490292067425284b301b22934053888512b5067624f83ec82931a64117822d0aa615442c780030fc248dc37d83b922462d4c2b880d7033a0fbc45d40f9838a006403b80f90002035a07cc1c50b5201dc2a985510032163c00187e1009201a40a491bd061205ac11687d301f201e403f820906ba0674012414980ee071405e83b900d200640a486890392089c024837f0e5641c48de816b06c608b43e9860b1e4a4bf480f41c580920714034816b00921f4c02488cb031a02f4307880e838b035c3d78077237a08b490080bd078e232c0e28607087a0d8a0e2c30906220aec1c08a4880ef01dc0e580d680ef07140f080bd039655a4001804911b6022c03b8ac5127246f43e982d3036a)) (q (ReplayFast.packedGroup 6 0x6220eac0031335073e001955e839b000c89441c9800620ba0e0c41b104506fe001911c837b106c4e941b98006304a0dbc00311b506ae0018a96834f106c3a441a3883616220d0c0031215065e20d8894831b000c226418b883618b20aec41b02b905ee001827e82db000ca00415388361d120a8c003179d053620d885481fb000c12140f9800606fa016c41b0059037e001893c81bb000c49a40cb8836140a064c00312c1012e001896e8083000c4ba403d800625e201bc003122900d6001894a8067000c49840218006256a00dc00312f500364b9800381fa000a005cc0902a22dfa001c0c9007a003401980030196262400d8041006e05345c486a301720374005857b006a13e43ae80f916a215bc1d586190e9a1ca41f9400b8016000c0a68021081a00f415d803315a62be49a59181078100d601e8041000600dc0a6857b00160374206801b0d4600cc0648b890a820aec01a881b158d00d60068041006e000c3688035004202e411380c90066032c8c0957515f640446f7804b1e5d00d6005803d000600dc01080b90036032415d80332a2e460401a40dd803600f402080370d4600cc0648b89000605342a082bb055a2b3440d8b06806f003401b84f9007a05ec06f826b057e00cc0648b890082150400d80030d0a03742fd851d02a605b20bdc03700360d2400d800d016e048a01bc041057e00dc28e80dc826707b46fb40dd807a0034a4e803300060bb41758397050e037a01bc03d0082003401982ed01be006c13580c901ba00841df8b890a82032c0b68415026615bc01b874c82db00f401982ed05760034001951b0bf607fc0cd81a71449037601e801b019200cc00180dd05da0bac13580df050e475c0a9c1530a5607fa0a9c00d0372032c11189a081f300f4006801b1312000c4a3867116a10376010800d077e1054099801b01961d743a6834904d600dc2b74041801a00f402080df050e006c4c480dd03821a1401083c50a7a0d1c9e7899681bb008401e804101be00cc2fd801b01920aec1838035001a00cc55b40bb824607e433d401b81ba03e4006949d007a00cc00180b9149e0d0405d8c15050e054c5a98685000e0bac2fd816d0aba314c1cb82130a3a006c141416d82a61a1405c80f916a6001c06484af00160034001951702d75454111882c82a700f405c80f90176293c019823905d60a9429f410389763d8207cc00d131200f401985948043000c01080f881bb037c020402181ba128c010849301b900865c586950696040c01e82bb0066054c5e5816b01662f0c5df81ab0042186c2c1871d0e3e52d42d9879d065a20043008bc882d7040c00184dc82a70374161803c826b0a349644103894a037601e82bb001600cc0018103140e2e340d594b70e4a1e0406e840d0016000c07e8a7b006622a43f9926281bb040c06e800b095e12f2099c56f02623d8207ec00d02d903760818bd10b0600f415d800300162e340198a07035652dc39187a10d2a04d42d085410006002c5c68b1f065a00cc50381ab23b22f8400584bd000612c454c8b8d0066281c06e8b2d069203f206ec03d001a037452d813302931a14a8a4103801a00cc6bb8b8902a62e441d2810317da04d48ec863117c1040e0208153001a35dc00185970fda040c0a441538d2600346bb803d0066000c02080dd062202e400383c906be05241068c79083246448cb872504ae1e0438d824926ea10745aa4149800600f42ae80dd057600cc1b48317014215c410985fb02920cec5104149800600f42ae800d006617ec56b41338016000c5ba412d8926172a058c42b1911022e1448cd880cb0034045405980320ee402c8065009e1572032c7bb08b202c41dc85312a1e4e1c07380650eb9039e2ae85a905ce35c417a813f23ae0c1405c40b1877200342468531052617e40f8855d1ae209a412583030815016621f83b91ee9010e09180b108aa010c33d80b51fb606847d240438cf602d4006850d1fb6010c1bf872b0e5a41c435280591e1a51e429486ab24c21674135827304823df411381d92155016605a8fdb001a077402c8f7d0a8604a45d392e90eb902c622a867b024602d47f980e70a1a3f6c021837f0e561cb438186a50cf614340588f0d28f21aac2ce83e8816302d47ed800d025a3f841de80b1091a0c7c7be412da19e41a40cb8f7c81cf115433d8ff301ce3e9428681f70cf1048e6c482231ba503c600c8106811b023445940d381e225b2008c01100ee000c2ee401181a6004434c90bf0246230c38741238d3242fc2168629003255a425783e7004630ea07fc5b7085100460d7801106c2034c314862b0cde1a6485f80190e4a1c6c07f8123025a09e45958b1b08b64ffa096c699217e006406980ff023618ac337841729960ada091c699217e006406980ff0c5619bc6b8812305c61042091c699217e00640d7801106c2034c07f86290c56186433787250e36000c05c8007018e0f245a980eb26be43dc20e847902d22caa07fc66f0b1a14fa069c699217e00642c6857f01a6147407f85fd023a0b9c50281a2823b1a6485f8019184a0cec20b40ff8d3242fc2c68d71003215fc28e842d01fe55a4257835709364efc94a40ff8006236c246889881e32f2c24c8bcb035e00441b087250e362fcc2ce84ff00062f9c07f8bed01e214dc3ea88f5128a20942588a85025a) (q (ReplayFast.packedGroup 6 0x3640a7955880a32b140728ba30c9a01a45c580e5094e0364028802127e613b45d086c5173103960108b8b173e03a407240ef813608f2074c9c900260882054c0a902a90176834805c81cb01dc07e4015802a37d2048c4bf0041017e2d3805e80a713a413b404b8afa03d401391d3093a03d402583390622004c8628109079a0b8c01382bb094e059c903805303aa0be2029c83f05122d6402987730d6e0622029c00b0e32238c5fc404b814603d2013c0fd0b52169c07a8115079a040c171804d004e0ccc14780e9235e0242013c0b901ea040c03b85a90b4e154c0098551022a0f34171804d0a820aec25381b502520c441438339023a230c1ce8141218a43d48d7819704720424047802516a6009c0ec8053009612c40c481ab059a2634124404b869a09ac02580e5096206240d588270e4a0a2435b81af17f20fd4005817e809709ac0b384b103aa06240d588270e421bf40778223090e0fc402586b717f103be82d80fb01de07ec16a8d9281f7534c2da813306d63872029c26b02ce03ec093826b02ce014a07dc5170a2640aa072cdd71e2e04ec80d405389b6416c0a280fb00a618f4948836b01ca3e120a2c4d509ae0fc496a83f1239e4d4c1ca84431b59049e26d905b0af208fc00292910d8e51bc39b8daf1bb64d4c6ef411d85a603d208ac0f5009a0452081c0f5009a040c08ac765000203f2081d0c305cd03d607e80e181ba038419c82e3094e12c420b820281c312c40da80dd02e20b9c30f84a706e6080a06ec0b7094e12c410182e30172127432b40b7896202da05fc267052209540a884f3058502de05b81b523f6454c0ba8a9f017e016c173957301ba03848548169164903860da8a7510b20ec4278833081bb10e4995885906c902fe0ba88ed094e080c5298a9f02ea02dc25381b509ee55a40c88201079a467c11440b7894e080c2c68175081102460da82e30abe0a4a019c18d036600cc13f40858b9e291c55c401d803a154c00980770bae035c0f083b90b52169c90d8277051e07a406b802f03c201dc849808501b206e45fc80411886029c83e833c810b31cc621401d8aa6175c06b8079077224cc90c821b01e202e405f8cbd01a5004e04280130b1a00744278699030e092c05c80190b36145400380c70772230c06e90f5080a238402388d50e9e0f7424181e3029a03d40164085802602dc042809081bb051400940858026037404283b90d4d021600980dd0172145484980c7020e1634017807f003a13d41b6834706921324312808481bb004c03f858d003a02e4063823d034e13d205bc0130b1a0074070807f01ba086408a80b706e6096a05bc70f0b1a038406e80b70026007403f821900460edc1f6800107a60ff40e1875c816f163400e801300fe0864011806912fa00bc87483b7077202dca4b81f4816f25f40428349016e010c636867b07420b3c33640dd802603849f9810312fa00bc3b380dd04c2034a06ec02301c2004c081897d21d20ee405c858d0b56041c64887670c4600bc03f801d023a11f49e780dd14d504761a48ae518d9040e070858d002601fc9f9801d027e04f414083730a12096c25b40e1802602460a280e107020242070c2d3078d02460098145235e43a446193f70b1a00743b3809121ea32441c383850b5603745a8875c81bb02845a992e5224600b40a6825f0862189c2194091870e46bc24e826925ca41a407540858c4609649e78256806f20fc03880dd0415004e01b8013020e16344278091078e02145b79093005e16747b084f50d0a19f41a48c67051609ac159827500e10216009958306e24924009958303620dc42c6884f03fe066c2b587250d861b6c19681a1006e02441e3802f01f20ef41cf8069020e01dc1f6840107a606fc06f8085188631b43428c170cfa0d241c185e709f5037e0be82c08123004c1b8958301be0edc048810281bf035c01bc013002e0f141c883c70576560c1b880770b3a0bb4135905b070200dc20a8982806f492441f80bd00e200dc06ec0cf044637ba01bc03701ba049c06f401385a2175c2c680d7037e004c0f083b9005e16a400c95890a762264141921b033a42ec08e84351646038422e42d380320002168c01901720ecc28a42838aa60a3c14183d311860fb2167d2e92a8500ce0d7803281a7106c5fe40038006034a166c00312a903b600180ec8597000c18d42c988360bfa0f3c00303cd030e20d80c283c7000c0f142c5883616ea09cc0030271087e001821e8587000c4a2429988360a6215fc00306410af600182fa856b000c20941e9800607a2156c41b05690a5e20d881e852b000c20d84ce83a7000c0e94291800648aa147c41b07f50a26001868e8507106c343428188360dea13fc0030cb5033600180cc84fb000c2f8427b8006245a13bc41b0b910846001821084eb000c1664269883616ba132c00309c5069620d81a484c7000c49c425b883612a212bc41b04e90276001809c84ab000c34042538006190a124c003188d03ae00180ea848f000c3204243883629da120c003091908ee20d844880f7106c03d41b1800606c2118c00312e1061e20d81868443000c2b1421b883611ca10cc41b14f9030620d80c0842b000c1314213800643f2106c0031055082e00188c883fb106c2ab41f780060bca0eec0031251076620d849083af000c41d41898006) (ReplayFast.packedGroup 6 0x3401082bb269600b45e2402f80822ba458a8b632a8a2fe40098bc4805b1a74012401d805a007411a402d8166003415d8021005a4d2c108402d801a005c25c402580361df200ec167003600342ce801705da09ac7b08685088a416c1318070803700c400e83870036129400684d303024fcc2d4855305d6230c21b802f030a060c1eb8551009a02e40128075119e0694097402580ce22d4012802c80630034169801daad2021c00d85a9001a0aec02f84a727e642040dd809d05d606143b3801d05be008405981cf0062312c252824f015900c61a580c917922efc5e08095022204da00ec01b0b5242040c28183001a4fcc6b895690a3a10842bf8493094a0a642de80ea8037007421b80530062004c03b8189003a0ed42a8851d0036169c006804d0a820aec02f808121ea009c0d581bd006607141a5809511ce14fc39283110bd64e8c36d81890512036435b817d180630240a7817f02de112c22380cf1bb10206018801300ee06240ea801d0a82003415d84bb016606ac124869126964cec6014053801a00c400e83b5023e169c2d48053070e154428e801b00be02048d792190382079405c8025052d02060068031003a0ed40cf403180be039200ec01b00ee169c006804d00be011c00e81d304060abc65e8088805f0bac01882ec803b0b4c006401b801a013405b8086801b0204009807700be020c010834b01ae01a40f0802f05be00cc00e800d0166509c00a88c103121a4404a801b17f201040578137166a043408580a4803706e4849400d803a041c06b81e1005e00cc02f808305be01a40108081002601dc03f807904a6062400a809511821c84392875f0e221c6c1de839121260ddc395873120ee1d4c3b4800d220a0a24a3a86b7235a213c5fc8c03059a515c60780af0226485c42e842708ad003609481070042004c03b844121ee0b149f78475083a023c068840f001a220c519801a81a32fdc0a78620803b020400980d703c207ac010807703121a4401780690106007484982890d6e017c16f8bf9015e49ca046c0132b0616344278107010e54cca2e87ab27de0f340e2408b81de034a040c08701ad017e045805f0102028483e8b530a9e211c0098ad51b4e20b4a8a82251b524bc411483390425020602f808b0eba13e41b48081002642fc56a87eb03e602e41a8923714d6433c2cf828d05c601440e6408180be022c03b80810fd6272c0ea408180be1d743be86990102127452d408180be1d7405c836900ee1ebc0c4877d0d3203441f0405f811a03a43ae805f01e6080c040956907c103ce079805f01d202343ae80b90b4e022c2a9855105d61e0c013824b235e43d411c8b5111c2126c7a940f380be03a4046875d0172169c2d4808b04de020410185530aa2062c12580751ec217f411c91af2491020624b849514b5017e074808d0eba169c05c874f14d60a8c2b780c70b52004c91b81210bfa02042178555088201d404584f9009a3d8484581fd00be1414631874d06fe1cc43b481310c9605cc23a84cb078503a6046804d20fa302c009853119ce0c2a046c0d7011701dc043801320fa022c3b280191ec202340708c4303c2182c0c440e18002021a045c087002641f43ae807706d2022c00b813f017204f49f9877d084a1a640c483e501a304d4028408b810e004c03b8c4303c2094a043c04f01a2021c02281b7048201940e582030b1a03a40708401047a03cc026884f22a213bc27383db0ae204d4964808b022e0592079caf5078610fc6b28459025503860db8087008a03a4070806501a2072c101858d0576213c08384c724325172074c1cb01cb197c10140e1aad201346b24087810e01540b681cb02b1034603280e1005d030643f80ea816f1d9400040b181c20bb2056c2a1025a092a04ccc4b18990226060876680c307241bc840f0161016625b800102ba4972028c08d0c0e3d8201fc16904f209ac00b803f00a210fc3b280b5008a016403c8bd30902018441883e880b3005c09f817700aa0a741a980ea80a305a413c801704d6016402893f307d1016607990a90b9a005c09e813f26164c040b180990112051c069802d04ca05dc44c865e80a309e41f4827904d605a42fa838d00b2148400b90a90b9a2194000847b016e06dc1e18049046e4e0a024c23b0c6631cc5ef403f8bc209e200ac0f701ae005401f8051009102461d382c880a310f43b282230109012600a80d7009201441118e5080a30114028809100261a2a048c1e105220e040c4405181220fac0284091871a09ea028c08318222ee401e4049871a0f2407e81e1010656241c08290807f088c024401581ae1d9400a829504ba10f42834015853610f401f812901ae1d947ea850d002a0d541428d61086e3f2a010c0511742039401093f3016501462ce80fc804303942538129284e03640108091173202bc562806b058200840288b9b158a01ac0d486bf0da64e4c5d14091804201445cd8ac51716004c5d095931745014602880e52116107404880d90042124c2528b9d174a053ca4a87750dba5562048c4a701c90146072849301ea014435e86d9094e2e945ce80e900410146072823500a202cc562866100422d3408780e5092602440d48b9d015a2c3405380d0815b0d3c05684a701b2053c2e081610e021c440e840d1804203440578657173103d625280e481d3)))) (q (q (ReplayFast.packedGroup 6 0xf2424c84af16de0b2c0378003003e01741ea83d314d648dc06381df00524f24024802f006e54ec60b823c805f01bc09c85b109fa1c9436d86c30c76029ca8480de805b002400284b11586083451e8add09a2126456d402b921e0d1a014c01d001a01342d489df05ca10fa00fc15104aa13040f3401d803a01dc00682e303e20024002801f050e094414e82a1053e093c25884af042a00a41c5807d16a60824044846503ba49346e74029800a0fb40238b5300f9007e00e8077001a0b8c15d8009000a007c90d802907da12bc24c84b107922884165806b019e264a014c0290d0a007c00682e3001251947b04029800a0e2c1c48029048602ac5778106805300141c58389001a0b8c004801f28ca01dc0f893630632077441f8d710b522bbc2bf8193005202840754029800a068c25784990b79007e0028099003e00a41c588c3020e0ae4121819307aa1d9a014c009001a0b8c04c801f03e200141f684b107aa100407c91d7000a011c12185f701e20a9a00fc00d03e2001415182a51102467c29e912f07aa0f4c00f80cb032a0e24023401d801a07c425c800d05c607c4004800528ca49342fe81252116007c8978209003a31242c6888707a60ea410c83450195007600681f1000a0a1c12784af024612c4191400d800a009c25882e7003a0a9400680b90b1e1c5a013c04f01ad007600e804f01ae0076006800905ce00740158025004e0d22010c46b19cd007600680b114660d22006c005005a00742c6884f00120034010802b0036041c08c82b9235a02e40149197027e0afa015c2ed0f3600aa016c009056a01da015c20f18c90086016802b00ee0024002802107d603140b482668043007441880770012008400e8521000a0fb44188107001a00241e9803105da037418e802e80633dac8e19097056100be15d82ed005e486c0b480fe805f08ec8cf402d803a041c006819922aa05e4016858d0812467c092806c805b00740cc807700120014148826703ba0b5c16182550652126405f402b803a01dc0068009053a0aa4015802d0522099c0ee82d718d900b6083858d109e45540bc840900da036a015c0570056002403b870f04cd00ae006829d04f1007600e8057003a14c4006802b00ca4aac9c195730b4a0464073402b803a230c06b8025000a0fb42d485a7001a102ca1c82ed16a6048c013802b057a07b40074025895e0012010c26700120a4416185d508a5007603b8009017248dc15a401b89620012006c2e7009e0b9c06b400b83ba01da004c4a30009000e5f98b970d22000a002c025005a001404391af00be1a7408040058016001401693f3001a002400d805f009643d49fb804128d5002e002801b078d00160068009005a0b8c0028a5f001a00b4010800905c6001494682330152036411e832b00f201fc05a8041034d0016006802d00420d2c9f98013003a0024171800500360aec02f802f071a01dc08393f703120b3490c8c9905121adc60181af279e2fe40898095015e1c8438e85bf0e221bfc0a5921703a208f40de824503ae08bc187800a805f00b40068009005e028c14680e0805f0104006802d27e6006c9fb807900fe017c02c401d95aa0074016c005006200b40174031803602e43d78009001a005c27c86850c0a00142fd9248805f02cc1088471264601ac01e400980120bb40064009805e10f4004402f817200ec043807900fe003409e813f001200bc05483a3018611b4049823306862a94173402f801a00ec03480210012001400d802f0062033419280430ca60ff2018c02f001a00c4094801b1d4639e470481ef0a86388c9af8e46805f003401d808727e600cc06c801300d2008401882bb044600bc19583590e4a1b0c06a81c7006900be0e3802e807700c4004800d0036017c05c803f00765454116807b0eba43141fe8213228a041201fc0b9007e00c400d81f903da088c1b4822d1c4100fe018801b09f209c40a4403195aa007600682bb00264fcc0ea951880134fcc03b8009001a006c15d888f011a006c006820303aa0f14017801d00622cc48678ebc806300340fc8d9d03de433c6da401d805e06240ea80d9003a0082017c8dd00690076002860700360c9c75e80bb26320da2004c00d000a006c15d805f010e04f400993f3003a0e3403b810704fa06ac23382e703121a441188009035e1adc01f809517f2300c39087b7005e181c1428edd07e23b5a017c5ed0576056c309802f07e23adc0f7829d1e3900be80e81ef04e6110c79185d90c5e40c200ec08700020032002c00d003a0aec9f98249003a003415d80210062004c9f9805300ce2ba4002811b0036041c017922901460bc40498f60805f003415d801d004200c400993f300a6019c5748005003606bc04a871d0dfe1a648d382ad005d019e00682bb26960082029cc0d0312025a002c00d003a00840d7803127e6004c15d8691012a1c943c08005035a300a002c00d003a00840d782bb012a1c943c087210f6e1a4401893f3002617b430b85450a8e001407680418d320092002c00d003a00840d782bb012a1c843db86910bda185c925803127e615e4094928b0ba6010406c8005093a028c36383112696236460487870aee4762020c71d0dfe1c9436187210e22007401893f30026003401082bb0b3a4f645fc8b39015e0b8c0178b63044e17cc20382c08063) (ReplayFast.packedGroup 4 0x18a005c00500060fb4009849900150036001800500ee004c00c83810946000424c91b100c2002e9968c428013000c02684050009001e00183810009000e0138005003a0bac25880030172001c0db8241031e04fc0bb804500aa03ac0bd80090056243c43d4009800e00142588003004a01bc05a4007800a12c4006800713660024012800b0526013415f400b800e0094004875d1366001400e84b1000609b401082be8013001c3ae80b9045e00148a189b30c0a002400781ed0015001e00284b1000e126c1a38a5b003a0cdc003800505d646bc8a18003001218d403b81dd004205aa003c01f27ee01dc006801106760c440048005003a0bac2588033057643d45a88029000e0b0c12a81dd0522054430d83ff0c0e1112003c0b9000a000c1f580068053004405c8005003a0bac258800d0676007c9fb90f516a2081c102833700ee000c0048073005205ac0ee809129d100a6006801d05d646bc87a82870006001491b932d07160824071401f801a004419d828d0172163c00e82eb000655a46b8842119ce16a4297824d055646bc0754011862202e42c78009000a007417584b10066000c1a3869900ee16ac0ef825505221504ab4851d0d22087c00894810c3a091a001c02d0172163c002801d05d612c400682bb04d600242ce807707da)) (q (ReplayFast.packedGroup 3 0x1841e38017188500060028003000e0fb403b8013001a02f40008499265a0074030800900a208aa00ec0050006001c1f68499001a00248e9807f00f20ef4007802307b2004489e852102a5006610e88e880230024002800300260cd4a19400f800600240838013058a4b02006c007000a000c00483ed020e004c24c8439265a003484590f70c122342006c0030026001c0028009078e0ef421c8c0107da1264996805b2582026c075400b800601dc0098b6d03ee103c0ab40098012000c0028381000a000c1f6801309324cb4257800d0036002c0078119028606040ed875c801f000c00693f300ee004c60f81f7081e) (q (ReplayFast.packedGroup 2 0x2c08c91c3056e3004882875908721104163830d09b251ec19788eb08aa00e44f587f5042d004600180050012474c1f680690252004c24c932d002a0a6c849815f0e621da400b8011088211dc1aa80190109005e0048003000a0fb41de801309324cb4060400d800a000c00383ed00261264996800900ee) (ReplayFast.packedGroup 1 0x1fa00142578005094600040028003000e0fb400493f7020e006c0098499265a003409491d300fe01e41de800f0046027c04d808b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32835 : (runProg 6 (evenMask 217) (s32835,get4 s32835 0) p32835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h70 h74 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s32835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4072,(R Z7736 u108 108),(R u1 Z3 1)⟩,⟨(R u22 Z1027 22),(R Z5013 u36 36),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2016,(R Z5802 u38 38),Z2016,Z2016⟩,⟨Z3073,(R (R Z6892 u70 70) u74 74),Z3073,Z3073⟩⟩,⟨⟨Z185,Z4422,Z185,Z185⟩,⟨(R u18 Z1305 18),(R Z5154 u36 36),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2321,(R Z6079 u70 70),Z2321,Z2321⟩,⟨(R u127 Z3263 127),(R Z7006 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4706,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1490,(R (R Z5305 u84 84) u124 124),Z1490,Z1490⟩,⟨(R u113 Z2539 113),Z6452,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3540,Z7340,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z742 79),Z4891,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1749 106),(R Z5679 u38 38),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u63 Z2811 63),(R Z6715 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3762,(R Z7603 u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4130,(R (R Z7780 u104 104) u118 118),(R u65 Z27 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z5042,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R Z2104 u42 42),Z5834,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3138 63),(R Z6929 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4498,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,(R (R Z5212 u36 36) u84 84),Z1371,Z1371⟩,⟨(R u110 Z2383 110),(R Z6124 u74 74),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3317,(R (R Z7030 u70 70) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z555 79),Z4746,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1509 22),(R (R Z5540 u96 96) u124 124),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6528 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3616,(R Z7375 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z759 15),(R Z4923 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1798,(R (R Z5722 u38 38) u96 96),Z1798,Z1798⟩,⟨(R Z2881 u24 24),(R (R Z6746 u74 74) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3829,(R Z7638 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4210 u84 84) u96 96),(R (R Z7826 u104 104) u108 108),(R u1 Z44 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5070 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨(R Z3200 u46 46),(R (R Z6964 u70 70) u104 104),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4568 u36 36),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1398,(R Z5257 u84 84),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6248,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,(R Z7106 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4781 u84 84),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5579 u124 124),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2647,(R Z6596 u118 118),Z2647,Z2647⟩,⟨Z3651,(R Z7429 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4968 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1867 u104 104),(R (R Z5755 u36 36) u38 38),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2946 113),Z6818,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3866,(R (R Z7668 u104 104) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4252 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1282,Z5130,Z1282,Z1282⟩,⟨(R Z2236 u108 108),(R Z6040 u70 70),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3244 63),(R Z6983 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4614 u38 38) u124 124),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1414,(R (R (R Z5275 u36 36) u84 84) u124 124),Z1414,Z1414⟩,⟨(R u49 Z2518 49),Z6304,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3462,(R (R (R Z7153 u74 74) u104 104) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4859 u36 36) u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),(R Z5617 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2700,Z6663,Z2700,Z2700⟩,⟨Z3722,(R (R Z7481 u108 108) u118 118),Z3722,Z3722⟩⟩,⟨⟨Z961,(R Z4991 u96 96),Z961,Z961⟩,⟨Z1918,(R Z5779 u36 36),Z1918,Z1918⟩,⟨(R u106 Z3008 106),(R Z6861 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨(R Z4010 u36 36),(R Z7703 u118 118),(R Z4010 u36 36),(R Z4010 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4086 u38 38),(R (R Z7752 u104 104) u118 118),(R u1 Z8 1)⟩,⟨Z1065,(R Z5018 u36 36),Z1065,Z1065⟩,⟨(R Z2028 u104 104),(R Z5807 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3086,(R (R (R Z6899 u70 70) u74 74) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R Z191 u84 84),Z4438,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1318,(R Z5159 u38 38),Z1318,Z1318⟩,⟨(R u110 Z2329 110),(R (R Z6084 u70 70) u108 108),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3267 63),(R (R Z7011 u70 70) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z512,Z4718,Z512,Z512⟩,⟨Z1495,(R (R Z5310 u84 84) u124 124),Z1495,Z1495⟩,⟨(R u49 Z2543 49),(R Z6468 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3559,(R Z7348 u108 108),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z746 79),(R Z4899 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z1755 106),Z5704,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u127 Z2834 127),(R Z6720 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3771,(R Z7617 u104 104),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4152 u36 36),(R Z7794 u118 118),(R u65 Z31 65)⟩,⟨(R Z1153 u24 24),Z5046,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2110 106),(R Z5858 u124 124),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3153 127),(R Z6935 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4520 u38 38) u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1381,(R (R Z5225 u36 36) u84 84),Z1381,Z1381⟩,⟨(R u110 Z2388 110),(R Z6140 u74 74),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3324,(R (R Z7061 u74 74) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z565,Z4756,Z565,Z565⟩,⟨Z1513,(R Z5545 u36 36),Z1513,Z1513⟩,⟨(R u49 Z2598 49),(R Z6552 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3620,(R (R Z7381 u104 104) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4927 u36 36) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1809,(R Z5728 u96 96),Z1809,Z1809⟩,⟨(R u88 Z2903 88),Z6768,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3842,Z7643,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4216 u36 36) u84 84),(R Z7834 u108 108),Z88⟩,⟨(R Z1257 u17 17),(R Z5104 u96 96),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2197,Z5992,Z2197,Z2197⟩,⟨Z3210,(R Z6970 u70 70),Z3210,Z3210⟩⟩,⟨⟨Z349,(R Z4580 u36 36),Z349,Z349⟩,⟨Z1402,(R (R Z5262 u84 84) u96 96),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6264,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3413,(R Z7117 u74 74),Z3413,Z3413⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4816 u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5587 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2665,Z6608,Z2665,Z2665⟩,⟨Z3690,Z7434,Z3690,Z3690⟩⟩,⟨⟨(R u22 (R u18 Z876 18) 22),Z4973,(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨Z1871,(R (R (R Z5759 u36 36) u38 38) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2955 113),(R Z6827 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3875,Z7675,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,(R Z4334 u38 38),Z141,Z141⟩,⟨Z1287,Z5137,Z1287,Z1287⟩,⟨Z2241,(R Z6052 u70 70),Z2241,Z2241⟩,⟨(R u127 Z3250 127),(R (R Z6987 u70 70) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4628,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5281 u38 38) u84 84),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u113 Z2527 113),(R Z6343 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,(R (R (R Z7165 u74 74) u108 108) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z676,(R Z4864 u36 36),Z676,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5639,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6679 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3729,(R Z7488 u118 118),Z3729,Z3729⟩⟩,⟨⟨(R Z967 u84 84),(R Z5000 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,(R Z5783 u36 36),Z1923,Z1923⟩,⟨(R Z3013 u124 124),(R Z6868 u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩,⟨Z4026,(R (R Z7713 u104 104) u108 108),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4100,(R (R Z7761 u108 108) u118 118),(R u65 Z19 65)⟩,⟨(R Z1072 u86 86),(R Z5023 u38 38),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2040,(R (R Z5814 u38 38) u124 124),Z2040,Z2040⟩,⟨Z3092,(R Z6920 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z200 1),Z4454,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z5163 u38 38) u124 124),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2347,(R (R Z6095 u70 70) u118 118),Z2347,Z2347⟩,⟨(R u63 Z3271 63),(R (R Z7016 u70 70) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4732 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1500,(R Z5467 u36 36),Z1500,Z1500⟩,⟨(R u49 Z2547 49),(R Z6486 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3575,(R Z7355 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z750 79),(R Z4910 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,(R (R Z5713 u36 36) u96 96),Z1765,Z1765⟩,⟨(R u127 Z2846 127),(R (R Z6724 u70 70) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3794,(R Z7630 u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4168,Z7807,(R u1 Z36 1)⟩,⟨(R u88 Z1159 88),(R Z5052 u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2116 106),(R Z5869 u124 124),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3164 127),(R (R Z6939 u70 70) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4542 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1388,(R (R Z5237 u36 36) u84 84),Z1388,Z1388⟩,⟨(R u110 (R u106 Z2392 106) 110),(R (R Z6152 u74 74) u108 108),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨Z3351,(R (R Z7080 u74 74) u118 118),Z3351,Z3351⟩⟩,⟨⟨Z580,Z4764,Z580,Z580⟩,⟨(R u22 Z1517 22),(R (R Z5549 u36 36) u124 124),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2623 113),Z6567,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3637,(R Z7391 u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z767 15),(R Z4932 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1815,(R Z5743 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2920 49),Z6776,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3849,Z7649,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4234 u84 84),(R (R Z7846 u108 108) u118 118),(R u1 Z103 1)⟩,⟨Z1264,(R Z5113 u124 124),Z1264,Z1264⟩,⟨Z2211,Z6019,Z2211,Z2211⟩,⟨(R u110 Z3219 110),(R Z6974 u70 70),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4592 u38 38),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1406,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1406,Z1406⟩,⟨Z2479,Z6283,Z2479,Z2479⟩,⟨Z3432,(R (R Z7126 u74 74) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z634 15),(R Z4827 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5604 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2679,Z6628,Z2679,Z2679⟩,⟨Z3696,(R Z7448 u108 108),Z3696,Z3696⟩⟩,⟨⟨Z922,Z4978,Z922,Z922⟩,⟨Z1899,(R Z5764 u36 36),Z1899,Z1899⟩,⟨Z2965,Z6836,Z2965,Z2965⟩,⟨Z3881,(R (R Z7680 u108 108) u118 118),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4356,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u18 Z1293 18),(R Z5144 u96 96),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2261,(R Z6060 u70 70),Z2261,Z2261⟩,⟨(R u127 Z3254 127),(R Z6992 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4678,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1468,(R Z5286 u84 84),Z1468,Z1468⟩,⟨(R u113 Z2531 113),Z6412,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R (R Z7172 u74 74) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u110 Z707 110),(R Z4870 u38 38),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5654 u38 38) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6687 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3737,(R Z7573 u108 108),Z3737,Z3737⟩⟩,⟨⟨Z978,(R Z5004 u96 96),Z978,Z978⟩,⟨Z1978,(R Z5787 u36 36),Z1978,Z1978⟩,⟨(R u63 Z3030 63),(R Z6881 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨(R Z4042 u124 124),(R Z7718 u108 108),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4116 u124 124),(R Z7768 u118 118),(R u65 Z23 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R (R Z5027 u38 38) u124 124),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5825,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3124,(R Z6924 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z232 65),Z4466,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,(R Z5181 u124 124),Z1364,Z1364⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z6100 u70 70),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3292 127),(R (R Z7021 u70 70) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4738,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1504,(R Z5521 u96 96),Z1504,Z1504⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6500,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3596,(R Z7365 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z754 79),Z4916,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),(R (R Z5717 u38 38) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2852 127),(R (R Z6729 u70 70) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3813,Z7634,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4184 u124 124),(R Z7817 u118 118),(R u1 Z40 1)⟩,⟨Z1181,(R Z5061 u84 84),Z1181,Z1181⟩,⟨(R u110 (R u106 Z2168 106) 110),Z5902,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3177,(R (R Z6944 u70 70) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4554 u36 36) u38 38),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1393,(R (R Z5245 u84 84) u124 124),Z1393,Z1393⟩,⟨Z2401,(R Z6167 u74 74),Z2401,Z2401⟩,⟨Z3359,(R (R Z7100 u74 74) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z588,(R (R Z4775 u38 38) u84 84),Z588,Z588⟩,⟨Z1532,(R Z5555 u38 38),Z1532,Z1532⟩,⟨(R u113 Z2634 113),Z6580,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3644,(R Z7416 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z789 79),(R Z4936 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1854,(R Z5749 u96 96),Z1854,Z1854⟩,⟨(R u49 Z2930 49),(R Z6791 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3861,(R Z7658 u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4242 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1271,(R Z5125 u124 124),Z1271,Z1271⟩,⟨Z2229,Z6028,Z2229,Z2229⟩,⟨(R u63 Z3238 63),(R Z6979 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4607 u38 38),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1410,(R (R Z5271 u36 36) u84 84),Z1410,Z1410⟩,⟨(R u49 Z2511 49),(R Z6288 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,(R (R Z7143 u74 74) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4849 u36 36) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1627 u24 24),(R Z5611 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2696 u84 84),(R (R Z6648 u104 104) u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3704,(R (R Z7472 u104 104) u118 118),Z3704,Z3704⟩⟩,⟨⟨(R Z939 u17 17),Z4983,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1907,(R Z5775 u36 36),Z1907,Z1907⟩,⟨(R Z2990 u42 42),Z6850,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3980,(R Z7692 u108 108),Z3980,Z3980⟩⟩⟩,⟨⟨⟨Z176,(R Z4384 u36 36),Z176,Z176⟩,⟨(R u18 Z1299 18),(R (R Z5148 u36 36) u38 38),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2316 u46 46),(R Z6068 u70 70),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3258 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z465,Z4694,Z465,Z465⟩,⟨Z1479,(R Z5291 u84 84),Z1479,Z1479⟩,⟨(R u113 Z2535 113),Z6428,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,Z7332,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4874 u38 38) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5661 u96 96) u124 124),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u22 Z2766 22),Z6707,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3758,(R Z7581 u104 104),Z3758,Z3758⟩⟩,⟨⟨(R u18 Z986 18),(R Z5009 u96 96),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1984,(R Z5792 u38 38),Z1984,Z1984⟩,⟨(R u127 Z3061 127),(R (R Z6886 u70 70) u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4056 u84 84),(R Z7726 u108 108),(R Z4056 u84 84),(R Z4056 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4078 u96 96),(R Z7739 u118 118),(R u1 Z4 1)⟩,⟨(R u22 Z1032 22),(R Z5015 u36 36),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z2024 u104 104),(R Z5803 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3074,(R (R (R Z6894 u70 70) u74 74) u104 104),Z3074,Z3074⟩⟩,⟨⟨(R Z188 u84 84),(R Z4426 u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u18 Z1306 18),(R (R Z5155 u36 36) u124 124),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u110 Z2326 110),(R Z6080 u70 70),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3264,(R (R Z7007 u70 70) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R Z483 u42 42),Z4712,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1491,(R Z5307 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2540 113),Z6456,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3553,(R Z7341 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z743 79),(R Z4892 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1750,Z5694,Z1750,Z1750⟩,⟨(R u63 Z2814 63),(R Z6716 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3763,Z7604,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4138,(R Z7785 u118 118),(R u65 Z28 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),Z5043,(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R Z2105 u42 42),Z5853,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3140 63),(R (R Z6930 u70 70) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z244 u70 70),Z4500,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1375,(R (R Z5213 u38 38) u84 84),Z1375,Z1375⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z6128 u74 74),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨Z3318,(R (R Z7034 u70 70) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z556 79),Z4747,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,(R Z5541 u96 96),Z1510,Z1510⟩,⟨Z2594,Z6536,Z2594,Z2594⟩,⟨Z3617,Z7376,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z760 15),(R Z4924 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1799,(R (R (R Z5723 u38 38) u96 96) u124 124),Z1799,Z1799⟩,⟨(R Z2883 u24 24),(R Z6747 u74 74),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3830,Z7640,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4211 u84 84) u96 96),(R (R Z7830 u104 104) u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5071 u84 84) u124 124),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2191,Z5980,Z2191,Z2191⟩,⟨(R Z3201 u46 46),(R (R Z6966 u70 70) u108 108),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4574 u36 36),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1399,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6252,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3397,(R Z7107 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4782 u84 84) u124 124),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5581,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2654,Z6599,Z2654,Z2654⟩,⟨Z3661,Z7431,Z3661,Z3661⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4969 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1868 u108 108),(R (R Z5756 u36 36) u38 38),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2947 113),(R Z6822 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3868,(R Z7670 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4314,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1283,Z5134,Z1283,Z1283⟩,⟨(R Z2237 u108 108),(R Z6042 u70 70),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3247 63),(R Z6984 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z406,(R (R Z4616 u38 38) u124 124),Z406,Z406⟩,⟨Z1423,(R (R Z5276 u36 36) u84 84),Z1423,Z1423⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6328,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3463,(R (R (R Z7156 u74 74) u104 104) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z660 79),(R Z4860 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1659,(R Z5621 u38 38),Z1659,Z1659⟩,⟨(R u49 Z2706 49),(R Z6668 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3724,(R Z7482 u108 108),Z3724,Z3724⟩⟩,⟨⟨(R Z964 u84 84),(R Z4993 u38 38),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,(R Z5780 u36 36),Z1919,Z1919⟩,⟨Z3009,(R (R Z6864 u104 104) u108 108),Z3009,Z3009⟩,⟨(R Z4012 u36 36),Z7706,(R Z4012 u36 36),(R Z4012 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4088 u38 38),(R Z7753 u104 104),(R u1 Z9 1)⟩,⟨Z1069,(R (R Z5019 u36 36) u124 124),Z1069,Z1069⟩,⟨Z2029,(R Z5811 u38 38),Z2029,Z2029⟩,⟨Z3087,(R (R Z6900 u70 70) u74 74),Z3087,Z3087⟩⟩,⟨⟨(R Z192 u84 84),Z4440,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1321,(R Z5160 u38 38),Z1321,Z1321⟩,⟨(R u110 Z2330 110),(R Z6091 u70 70),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3268 63),(R Z7013 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4720,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1496,(R (R Z5312 u84 84) u124 124),Z1496,Z1496⟩,⟨(R u49 Z2544 49),Z6472,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3560,Z7350,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z747 79),(R Z4904 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z1756 106),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u127 Z2837 127),(R Z6721 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3773,(R Z7618 u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4154 u38 38),(R Z7796 u118 118),(R u65 Z32 65)⟩,⟨(R Z1154 u24 24),Z5047,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2112 106),Z5859,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3154 127),(R Z6936 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z300,(R Z4522 u96 96),Z300,Z300⟩,⟨Z1382,(R (R Z5226 u38 38) u84 84),Z1382,Z1382⟩,⟨(R u110 Z2389 110),(R (R Z6144 u74 74) u104 104),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3325,(R (R Z7063 u74 74) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z569,(R Z4757 u96 96),Z569,Z569⟩,⟨(R u22 Z1514 22),(R Z5546 u36 36),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2610 49),(R Z6562 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3632,(R Z7382 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4928 u38 38) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1812,(R (R Z5730 u96 96) u124 124),Z1812,Z1812⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6772 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3843,(R Z7645 u104 104),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4220 u38 38) u84 84),(R (R Z7835 u108 108) u118 118),(R u1 Z91 1)⟩,⟨(R Z1259 u17 17),(R Z5105 u36 36),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2198,Z5996,Z2198,Z2198⟩,⟨(R u110 Z3213 110),(R Z6971 u70 70),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z353,(R (R Z4584 u36 36) u124 124),Z353,Z353⟩,⟨Z1403,(R (R Z5263 u84 84) u96 96),Z1403,Z1403⟩,⟨Z2454,(R Z6268 u104 104),Z2454,Z2454⟩,⟨Z3417,(R Z7118 u74 74),Z3417,Z3417⟩⟩,⟨⟨Z618,(R Z4817 u38 38),Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5598 u36 36) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2668 u36 36),(R Z6612 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3691,(R Z7437 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u22 (R u18 Z877 18) 22),Z4974,(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1886,(R (R Z5760 u36 36) u38 38),Z1886,Z1886⟩,⟨(R u113 Z2956 113),Z6829,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3878,(R Z7676 u118 118),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z158,(R Z4336 u38 38),Z158,Z158⟩,⟨Z1288,(R (R Z5138 u36 36) u96 96),Z1288,Z1288⟩,⟨Z2248,(R Z6054 u70 70),Z2248,Z2248⟩,⟨(R u127 Z3251 127),(R Z6989 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4634,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5282 u38 38) u84 84),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2528 113),(R Z6344 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R (R Z7166 u74 74) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z688,(R (R Z4866 u36 36) u124 124),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5641 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R (R Z6682 u108 108) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3732,Z7567,Z3732,Z3732⟩⟩,⟨⟨(R u18 Z972 18),Z5001,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u110 Z1955 110),(R (R Z5784 u36 36) u124 124),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3018,(R Z6869 u108 108),Z3018,Z3018⟩,⟨Z4028,(R Z7715 u104 104),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4106,(R Z7762 u108 108),(R u65 Z20 65)⟩,⟨(R Z1074 u86 86),(R Z5024 u38 38),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2050,(R (R Z5816 u38 38) u124 124),Z2050,Z2050⟩,⟨Z3093,(R Z6921 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z201 1),Z4456,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1339 u74 74) u82 82),(R Z5164 u38 38),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R (R Z6096 u70 70) u118 118),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u63 Z3272 63),(R (R (R Z7017 u70 70) u104 104) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4733,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1501,(R Z5473 u38 38),Z1501,Z1501⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6488 u118 118),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3589,(R Z7357 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z751 79),(R Z4911 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1782,(R (R Z5714 u36 36) u96 96),Z1782,Z1782⟩,⟨(R u127 Z2847 127),(R Z6725 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3797,Z7631,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4174,(R (R Z7810 u108 108) u118 118),(R u1 Z37 1)⟩,⟨(R u88 Z1161 88),Z5053,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2119 106),(R Z5871 u124 124),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3165 127),(R Z6940 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4546 u96 96) u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1389,(R (R Z5238 u38 38) u84 84),Z1389,Z1389⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6159 u74 74),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3352,(R Z7095 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z581,(R Z4771 u84 84),Z581,Z581⟩,⟨(R u22 Z1518 22),(R Z5550 u36 36),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2624 113),Z6568,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3639,(R Z7395 u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z768 15),(R Z4933 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1817,(R (R Z5745 u96 96) u124 124),Z1817,Z1817⟩,⟨(R u49 Z2921 49),(R Z6777 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3854,(R Z7650 u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4236 u84 84),(R Z7847 u108 108),(R u1 Z104 1)⟩,⟨Z1265,Z5114,Z1265,Z1265⟩,⟨Z2212,(R Z6023 u118 118),Z2212,Z2212⟩,⟨(R u110 Z3222 110),(R (R Z6975 u70 70) u104 104),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨Z375,(R Z4600 u38 38),Z375,Z375⟩,⟨Z1407,(R (R Z5267 u84 84) u96 96),Z1407,Z1407⟩,⟨(R (R Z2505 u104 104) u108 108),Z6284,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3434,(R Z7127 u74 74),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z645 79),(R Z4828 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5606 u96 96) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2685,(R Z6632 u104 104),Z2685,Z2685⟩,⟨Z3697,(R Z7451 u118 118),Z3697,Z3697⟩⟩,⟨⟨Z925,(R Z4980 u96 96),Z925,Z925⟩,⟨Z1900,(R (R Z5766 u36 36) u124 124),Z1900,Z1900⟩,⟨Z2966,(R Z6837 u118 118),Z2966,Z2966⟩,⟨Z3882,(R Z7681 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4366,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u18 Z1296 18),(R Z5145 u96 96),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6062 u70 70),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3255 127),(R (R Z6994 u70 70) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4680,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,(R Z5288 u84 84),Z1470,Z1470⟩,⟨(R u113 Z2532 113),Z6416,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,Z7295,Z3496,Z3496⟩⟩,⟨⟨(R u110 Z713 110),(R Z4871 u38 38),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5655 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2750 u118 118),(R Z6688 u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3739,(R Z7576 u118 118),Z3739,Z3739⟩⟩,⟨⟨Z980,(R Z5006 u96 96),Z980,Z980⟩,⟨Z1980,(R (R Z5788 u36 36) u124 124),Z1980,Z1980⟩,⟨(R u63 Z3037 63),Z6882,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4048,(R Z7721 u118 118),Z4048,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R Z7774 u118 118),(R u65 Z24 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z5028 u38 38),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5826 u124 124),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3127 63),(R (R Z6925 u70 70) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4468,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1366,Z5183,Z1366,Z1366⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z6108 u74 74),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3293 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4740 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1506,(R Z5522 u36 36),Z1506,Z1506⟩,⟨(R u113 Z2569 113),Z6512,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3613,(R Z7368 u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z755 79),Z4917,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),(R (R Z5719 u38 38) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2855,(R Z6730 u70 70),Z2855,Z2855⟩,⟨Z3816,Z7635,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4186,(R (R Z7821 u104 104) u118 118),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 Z1218 88),(R (R Z5062 u84 84) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2170 106),Z5918,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3188,(R Z6945 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4556 u36 36) u38 38),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1394,(R (R Z5247 u84 84) u96 96),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6168 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3380,(R (R Z7102 u74 74) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z590,(R Z4776 u84 84),Z590,Z590⟩,⟨Z1533,(R (R Z5557 u38 38) u124 124),Z1533,Z1533⟩,⟨(R u113 Z2635 113),(R Z6584 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3645,(R Z7421 u118 118),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z791 79),(R Z4955 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1860,(R (R Z5750 u96 96) u124 124),Z1860,Z1860⟩,⟨(R u49 Z2932 49),(R Z6811 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3862,Z7659,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4246 u84 84) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1273,(R Z5127 u96 96),Z1273,Z1273⟩,⟨Z2230,(R (R Z6030 u70 70) u74 74),Z2230,Z2230⟩,⟨(R u63 Z3239 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4608 u38 38),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1411,(R (R Z5272 u36 36) u84 84),Z1411,Z1411⟩,⟨(R u49 Z2512 49),Z6291,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3456,(R Z7144 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4850 u38 38) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),(R Z5613 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6652 u104 104),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3706,(R Z7473 u104 104),Z3706,Z3706⟩⟩,⟨⟨(R Z940 u17 17),Z4985,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1911,(R Z5776 u36 36),Z1911,Z1911⟩,⟨(R u106 Z2997 106),(R Z6851 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨(R Z3982 u84 84),(R Z7695 u118 118),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨Z178,(R Z4388 u38 38),Z178,Z178⟩,⟨(R u18 Z1302 18),(R Z5149 u36 36),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2317 u46 46),(R Z6070 u70 70),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3259 127),(R Z7001 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z470,Z4696,Z470,Z470⟩,⟨Z1480,(R Z5299 u84 84),Z1480,Z1480⟩,⟨(R u113 Z2536 113),(R Z6432 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3506,Z7333,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z730 15),(R Z4875 u38 38),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5662 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u22 Z2768 22),(R Z6711 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3759,Z7582,Z3759,Z3759⟩⟩,⟨⟨(R Z995 u24 24),(R (R Z5010 u96 96) u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1989,(R Z5793 u38 38),Z1989,Z1989⟩,⟨(R u127 Z3062 127),(R (R Z6889 u70 70) u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z4066,(R Z7730 u118 118),Z4066,Z4066⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4080 u96 96),(R Z7743 u108 108),(R u1 Z5 1)⟩,⟨Z1063,(R Z5016 u36 36),Z1063,Z1063⟩,⟨(R Z2025 u104 104),(R Z5804 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3079,(R (R (R Z6896 u70 70) u74 74) u108 108),Z3079,Z3079⟩⟩,⟨⟨Z189,(R Z4430 u36 36),Z189,Z189⟩,⟨(R u18 Z1308 18),(R Z5156 u36 36),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u110 Z2327 110),(R (R Z6082 u70 70) u108 108),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3265 63),(R Z7008 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4714 u124 124),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1492,(R (R Z5308 u84 84) u124 124),Z1492,Z1492⟩,⟨Z2541,Z6460,Z2541,Z2541⟩,⟨Z3555,Z7343,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z744 79),Z4894,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1752 106),(R Z5696 u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2815 63),(R Z6718 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3764,Z7606,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4142,(R (R Z7789 u108 108) u118 118),(R u65 Z29 65)⟩,⟨(R u22 Z1096 22),Z5044,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2107 u42 42),(R Z5855 u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3151 127),(R Z6933 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z249,Z4510,Z249,Z249⟩,⟨Z1376,(R Z5222 u84 84),Z1376,Z1376⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z6132 u74 74),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨Z3320,(R Z7035 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z557 79),(R Z4749 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1511 22),(R (R Z5542 u36 36) u38 38),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2596 49),Z6548,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3618,(R (R Z7378 u104 104) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z761 15),(R Z4925 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1800,(R (R Z5724 u38 38) u96 96),Z1800,Z1800⟩,⟨(R Z2884 u24 24),Z6764,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3831,(R Z7641 u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4212 u84 84) u96 96),(R Z7831 u104 104),(R u65 Z65 65)⟩,⟨Z1235,(R Z5072 u84 84),Z1235,Z1235⟩,⟨Z2192,Z5984,Z2192,Z2192⟩,⟨(R Z3203 u46 46),(R Z6968 u70 70),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4576 u36 36),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1400,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6256,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3399,(R (R Z7111 u74 74) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4783 u84 84),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1549 u96 96),Z5583,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2656,Z6600,Z2656,Z2656⟩,⟨Z3663,(R Z7432 u118 118),Z3663,Z3663⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4970 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5757 u36 36) u38 38),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2952 113),(R Z6824 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3873,(R (R Z7671 u104 104) u118 118),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4322,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1285,Z5135,Z1285,Z1285⟩,⟨(R Z2238 u108 108),(R Z6044 u70 70),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3248 127),(R (R Z6985 u70 70) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4620 u38 38),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5277 u38 38) u84 84),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2525 113),(R Z6332 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3464,(R (R Z7157 u74 74) u104 104),Z3464,Z3464⟩⟩,⟨⟨Z669,(R Z4862 u36 36),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5623 u38 38) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z6671,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3725,(R Z7486 u118 118),Z3725,Z3725⟩⟩,⟨⟨(R Z965 u84 84),Z4996,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1920,(R (R Z5781 u36 36) u124 124),Z1920,Z1920⟩,⟨(R u106 Z3010 106),(R Z6866 u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨(R Z4014 u38 38),(R Z7707 u108 108),(R Z4014 u38 38),(R Z4014 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4090,(R Z7754 u108 108),(R u1 Z12 1)⟩,⟨(R Z1070 u86 86),(R Z5020 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2038,(R (R Z5812 u38 38) u124 124),Z2038,Z2038⟩,⟨Z3088,(R Z6917 u70 70),Z3088,Z3088⟩⟩,⟨⟨(R Z193 u84 84),Z4446,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1327,(R Z5161 u38 38),Z1327,Z1327⟩,⟨Z2339,(R Z6092 u70 70),Z2339,Z2339⟩,⟨(R u63 Z3269 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4724 u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1497,(R (R Z5455 u38 38) u96 96),Z1497,Z1497⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6474 u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3561,(R Z7351 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z748 79),Z4908,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1758 106),(R (R Z5709 u36 36) u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u127 Z2840 127),(R Z6722 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3774,(R Z7624 u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4156 u38 38),(R (R Z7801 u104 104) u118 118),(R u65 Z34 65)⟩,⟨(R u88 Z1156 88),(R Z5049 u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2113 106),(R Z5860 u124 124),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3162 127),(R Z6937 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4530 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1383,(R Z5231 u84 84),Z1383,Z1383⟩,⟨(R u110 Z2390 110),(R Z6147 u74 74),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3327,(R Z7070 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z578,(R Z4758 u36 36),Z578,Z578⟩,⟨(R u22 Z1515 22),(R Z5547 u36 36),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2621 113),(R Z6563 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3633,(R Z7389 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z765 15),(R Z4929 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1813,(R Z5739 u96 96),Z1813,Z1813⟩,⟨Z2912,Z6773,Z2912,Z2912⟩,⟨Z3847,Z7646,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4222 u84 84),(R Z7836 u108 108),(R u1 Z92 1)⟩,⟨(R Z1260 u17 17),(R Z5106 u38 38),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2199,Z6008,Z2199,Z2199⟩,⟨(R u110 Z3215 110),(R Z6972 u70 70),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z357,(R Z4588 u36 36),Z357,Z357⟩,⟨Z1404,(R (R Z5264 u84 84) u96 96),Z1404,Z1404⟩,⟨(R Z2477 u46 46),Z6272,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3418,(R (R Z7121 u74 74) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z621 15),Z4820,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5599 u38 38) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2670 u36 36),(R Z6623 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3692,(R Z7439 u108 108),Z3692,Z3692⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4975,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1893 u38 38),(R Z5762 u36 36),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2958 113),(R Z6832 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3879,Z7677,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4350,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u18 Z1290 18),(R (R Z5139 u38 38) u96 96),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2249,(R Z6056 u70 70),Z2249,Z2249⟩,⟨(R u127 Z3252 127),(R (R Z6990 u70 70) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4636,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z5283 u38 38) u84 84) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2529 113),Z6348,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R (R Z7170 u74 74) u118 118),Z3489,Z3489⟩⟩,⟨⟨(R Z694 u46 46),(R Z4867 u36 36),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5648 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),(R (R Z6683 u108 108) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3733,Z7568,Z3733,Z3733⟩⟩,⟨⟨(R u18 Z973 18),(R (R Z5002 u36 36) u96 96),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5785 u36 36),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z3024 63),(R Z6875 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4034,(R (R Z7716 u104 104) u118 118),Z4034,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4108,(R Z7766 u118 118),(R u65 Z21 65)⟩,⟨Z1075,(R Z5025 u38 38),Z1075,Z1075⟩,⟨(R (R Z2051 u36 36) u38 38),Z5823,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3094,(R Z6922 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z206 1),(R Z4462 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1340 u74 74) u82 82),Z5168,(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R u110 Z2377 110),(R Z6098 u70 70),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3273 63),(R (R Z7019 u70 70) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4734 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u22 Z1502 22),(R Z5477 u38 38),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2549 49),Z6492,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3591,Z7359,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z752 79),(R Z4912 u38 38),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5715 u36 36) u96 96) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2849 127),(R (R Z6726 u70 70) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3799,(R Z7632 u118 118),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4176,(R Z7811 u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 Z1162 88),(R Z5054 u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,Z5874,Z2135,Z2135⟩,⟨(R u127 Z3166 127),(R (R Z6941 u70 70) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4548 u96 96) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,(R Z5239 u84 84),Z1390,Z1390⟩,⟨(R u110 Z2394 110),(R (R Z6163 u74 74) u118 118),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3355,(R Z7096 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z585,(R (R Z4773 u84 84) u96 96),Z585,Z585⟩,⟨Z1519,(R Z5551 u38 38),Z1519,Z1519⟩,⟨(R u113 Z2632 113),Z6572,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3641,Z7396,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z785 79),(R Z4934 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1847,(R Z5747 u96 96),Z1847,Z1847⟩,⟨(R u49 Z2926 49),Z6778,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3858,(R Z7655 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4238 u84 84),(R (R Z7848 u108 108) u118 118),(R u65 Z115 65)⟩,⟨Z1267,(R Z5116 u96 96),Z1267,Z1267⟩,⟨Z2214,(R Z6024 u118 118),Z2214,Z2214⟩,⟨(R Z3225 u118 118),(R Z6976 u70 70),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4604 u38 38),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1408,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1408,Z1408⟩,⟨(R u49 Z2509 49),(R Z6286 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3437,(R (R Z7132 u74 74) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z646 79),(R Z4829 u38 38),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5608 u36 36) u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2694 u124 124),(R (R Z6636 u104 104) u108 108),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3699,(R Z7459 u118 118),Z3699,Z3699⟩⟩,⟨⟨Z926,(R Z4981 u36 36),Z926,Z926⟩,⟨Z1901,(R Z5767 u36 36),Z1901,Z1901⟩,⟨Z2978,(R Z6846 u118 118),Z2978,Z2978⟩,⟨Z3885,(R Z7685 u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z172,Z4370,Z172,Z172⟩,⟨(R u18 Z1297 18),(R (R Z5146 u96 96) u124 124),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6063 u70 70),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3256 127),(R (R Z6996 u70 70) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4686 u124 124),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1471,(R Z5289 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2533 113),Z6420,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,(R Z7305 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R Z4872 u38 38),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1712,(R Z5659 u96 96),Z1712,Z1712⟩,⟨(R u22 Z2757 22),(R Z6703 u118 118),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3741,Z7577,Z3741,Z3741⟩⟩,⟨⟨(R u18 Z984 18),(R Z5007 u96 96),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1981,(R Z5790 u38 38),Z1981,Z1981⟩,⟨(R u127 Z3056 127),(R Z6883 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4052,(R Z7724 u108 108),Z4052,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4122 u84 84),Z7775,(R u65 Z25 65)⟩,⟨(R u22 Z1086 22),Z5030,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨(R u63 Z3128 63),(R Z6926 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4470 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1369,(R Z5188 u124 124),Z1369,Z1369⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6112 u74 74),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3298 127),(R (R Z7028 u70 70) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4742 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1507,(R (R Z5532 u36 36) u96 96),Z1507,Z1507⟩,⟨(R u113 Z2570 113),(R Z6516 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3614,Z7369,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z757 79),(R Z4919 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1796,(R (R Z5720 u38 38) u96 96),Z1796,Z1796⟩,⟨Z2859,(R Z6735 u74 74),Z2859,Z2859⟩,⟨Z3823,(R Z7636 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4200 u84 84),(R (R Z7824 u104 104) u108 108),(R u1 Z42 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5063 u36 36) u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z5956 u70 70),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3195,(R Z6959 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z335 79),(R Z4558 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1395,(R (R Z5248 u36 36) u84 84),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6236,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3393,(R Z7104 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z599,(R Z4778 u84 84),Z599,Z599⟩,⟨Z1536,(R Z5558 u38 38),Z1536,Z1536⟩,⟨(R u113 Z2636 113),Z6591,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3647,Z7424,Z3647,Z3647⟩⟩,⟨⟨(R u79 Z793 79),(R Z4957 u38 38),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5752 u96 96) u124 124),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2940 113),(R Z6816 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3863,(R Z7662 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4248 u84 84) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1274,(R Z5128 u36 36),Z1274,Z1274⟩,⟨Z2231,(R (R Z6032 u70 70) u74 74),Z2231,Z2231⟩,⟨(R u63 Z3241 63),(R Z6981 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4610 u38 38),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1412,(R (R Z5273 u36 36) u84 84),Z1412,Z1412⟩,⟨(R u49 Z2515 49),Z6292,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,(R Z7149 u74 74),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z657 79),(R Z4855 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1629,(R Z5614 u36 36),Z1629,Z1629⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6655 u108 108),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3716,(R Z7474 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R Z941 u17 17),Z4987,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1912,(R (R Z5777 u36 36) u124 124),Z1912,Z1912⟩,⟨Z2998,(R Z6854 u118 118),Z2998,Z2998⟩,⟨Z3998,Z7699,Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z180,Z4390,Z180,Z180⟩,⟨(R u18 Z1303 18),(R Z5151 u36 36),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2318 u46 46),(R (R Z6075 u70 70) u104 104),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3260 127),(R (R Z7002 u70 70) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z471,Z4698,Z471,Z471⟩,⟨Z1481,(R (R Z5301 u84 84) u124 124),Z1481,Z1481⟩,⟨(R u113 Z2537 113),(R Z6444 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3510,(R Z7336 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z732 15),Z4877,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5671 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2774 u38 38),(R Z6712 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3760,(R Z7586 u118 118),Z3760,Z3760⟩⟩,⟨⟨Z1023,(R Z5011 u96 96),Z1023,Z1023⟩,⟨Z1990,(R (R Z5794 u38 38) u124 124),Z1990,Z1990⟩,⟨(R u127 Z3063 127),(R (R Z6890 u70 70) u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4068,Z7731,Z4068,Z4068⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4084 u36 36),(R (R Z7749 u104 104) u108 108),(R u1 Z7 1)⟩,⟨Z1064,(R Z5017 u36 36),Z1064,Z1064⟩,⟨(R Z2027 u104 104),(R (R Z5805 u38 38) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3085,(R (R Z6898 u70 70) u74 74),Z3085,Z3085⟩⟩,⟨⟨(R Z190 u84 84),(R Z4436 u38 38),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1315,(R Z5157 u38 38),Z1315,Z1315⟩,⟨(R u110 Z2328 110),(R (R Z6083 u70 70) u108 108),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3266 63),(R (R Z7009 u70 70) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4716 u124 124),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1494,(R Z5309 u84 84),Z1494,Z1494⟩,⟨(R u49 Z2542 49),Z6464,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3557,(R Z7346 u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z745 79),(R Z4896 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 Z1753 106),(R Z5703 u124 124),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u63 Z2826 63),(R Z6719 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3765,(R (R Z7616 u104 104) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4146 u96 96),(R Z7790 u108 108),(R u65 Z30 65)⟩,⟨Z1129,(R Z5045 u124 124),Z1129,Z1129⟩,⟨(R Z2108 u42 42),Z5857,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3152 127),(R Z6934 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4518 u38 38) u96 96),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1377,(R (R Z5224 u84 84) u96 96),Z1377,Z1377⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6136 u74 74),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3323,(R (R Z7036 u70 70) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z562,(R Z4751 u84 84),Z562,Z562⟩,⟨Z1512,(R Z5543 u36 36),Z1512,Z1512⟩,⟨(R u49 Z2597 49),(R Z6551 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3619,(R Z7380 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4926 u84 84) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,(R Z5726 u96 96),Z1808,Z1808⟩,⟨(R u88 Z2892 88),Z6767,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3832,Z7642,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),(R (R Z4214 u36 36) u84 84),(R (R Z7832 u104 104) u118 118),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨Z1238,Z5103,Z1238,Z1238⟩,⟨Z2193,Z5988,Z2193,Z2193⟩,⟨(R u110 Z3209 110),(R (R Z6969 u70 70) u118 118),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4578 u36 36),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,(R (R Z5260 u84 84) u96 96),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6260,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3412,(R (R Z7116 u74 74) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R Z616 u108 108),(R Z4804 u38 38),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5586 u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2662,(R Z6604 u104 104),Z2662,Z2662⟩,⟨Z3689,Z7433,Z3689,Z3689⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),Z4971,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5758 u36 36) u38 38),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2953 113),Z6826,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3874,(R Z7672 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z139,(R Z4326 u96 96),Z139,Z139⟩,⟨Z1286,(R Z5136 u124 124),Z1286,Z1286⟩,⟨(R Z2240 u108 108),(R Z6050 u70 70),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3249 127),(R Z6986 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4626,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5279 u38 38) u84 84),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2526 113),(R Z6342 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R (R Z7164 u74 74) u108 108),Z3465,Z3465⟩⟩,⟨⟨Z671,(R Z4863 u36 36),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5630 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z6672,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3726,Z7487,Z3726,Z3726⟩⟩,⟨⟨(R Z966 u84 84),Z4998,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,(R Z5782 u36 36),Z1922,Z1922⟩,⟨(R u106 Z3011 106),(R (R Z6867 u104 104) u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨(R Z4016 u38 38),(R Z7710 u118 118),(R Z4016 u38 38),(R Z4016 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4098,(R Z7760 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1071 u86 86),(R Z5021 u38 38),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2039,(R Z5813 u38 38),Z2039,Z2039⟩,⟨Z3091,(R Z6919 u70 70),Z3091,Z3091⟩⟩,⟨⟨Z194,Z4450,Z194,Z194⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z5162 u38 38),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2341,(R (R Z6094 u70 70) u118 118),Z2341,Z2341⟩,⟨(R u63 Z3270 63),(R Z7015 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4726,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1499,(R (R Z5464 u36 36) u38 38),Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R Z6476 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3572,Z7352,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z749 79),Z4909,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1761,(R (R Z5711 u36 36) u96 96),Z1761,Z1761⟩,⟨(R u127 Z2841 127),(R Z6723 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3793,(R Z7626 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z35,Z4158,(R Z7806 u118 118),Z35⟩,⟨(R u88 Z1158 88),Z5051,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2115 106),(R Z5862 u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3163 127),(R Z6938 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4538 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1387,(R (R Z5236 u84 84) u96 96),Z1387,Z1387⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z6148 u74 74),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨Z3328,(R (R Z7075 u74 74) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z579,(R Z4759 u38 38),Z579,Z579⟩,⟨Z1516,(R Z5548 u36 36),Z1516,Z1516⟩,⟨(R u113 Z2622 113),(R Z6564 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3635,(R (R Z7390 u108 108) u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z766 15),(R Z4931 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1814,(R (R Z5741 u96 96) u124 124),Z1814,Z1814⟩,⟨(R u49 Z2914 49),(R Z6774 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3848,(R Z7647 u108 108),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4232 u84 84),(R Z7842 u118 118),(R u1 Z100 1)⟩,⟨Z1262,Z5109,Z1262,Z1262⟩,⟨Z2204,(R Z6012 u108 108),Z2204,Z2204⟩,⟨Z3216,(R Z6973 u70 70),Z3216,Z3216⟩⟩,⟨⟨Z366,(R Z4590 u38 38),Z366,Z366⟩,⟨Z1405,(R (R Z5265 u84 84) u96 96),Z1405,Z1405⟩,⟨(R Z2478 u46 46),(R Z6276 u108 108),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3420,(R (R Z7123 u74 74) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z622 15),Z4822,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5600 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2671 u36 36),(R Z6624 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3694,(R Z7442 u118 118),Z3694,Z3694⟩⟩,⟨⟨Z917,Z4976,Z917,Z917⟩,⟨(R Z1894 u38 38),(R Z5763 u36 36),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2961,(R Z6834 u108 108),Z2961,Z2961⟩,⟨Z3880,(R Z7679 u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4354,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1291,(R Z5140 u96 96),Z1291,Z1291⟩,⟨Z2252,(R Z6058 u70 70),Z2252,Z2252⟩,⟨(R u127 Z3253 127),(R Z6991 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4642 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,(R (R Z5284 u38 38) u84 84),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6404,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R Z7171 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R Z695 u46 46),(R Z4868 u38 38),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5653 u36 36) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3735,(R Z7571 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R u18 Z974 18),(R (R Z5003 u38 38) u96 96),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1977,(R (R Z5786 u36 36) u124 124),Z1977,Z1977⟩,⟨(R u63 Z3025 63),(R (R Z6876 u108 108) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4036,(R Z7717 u104 104),Z4036,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4114 u124 124),Z7767,(R u65 Z22 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z5026 u38 38),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5824,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3096,(R Z6923 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z213 1),(R Z4464 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,Z5179,Z1341,Z1341⟩,⟨(R u110 Z2378 110),(R Z6099 u70 70),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3274 63),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4737,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1503,(R Z5510 u96 96),Z1503,Z1503⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6496,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3595,Z7362,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z753 79),Z4915,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),(R (R Z5716 u36 36) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2850 127),(R Z6728 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3800,Z7633,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4178,(R Z7815 u118 118),(R u1 Z39 1)⟩,⟨Z1171,(R Z5056 u124 124),Z1171,Z1171⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5890,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3175,(R Z6943 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z328 79),(R Z4550 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1392,(R Z5243 u84 84),Z1392,Z1392⟩,⟨(R u110 Z2398 110),(R (R Z6164 u74 74) u118 118),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3357,(R Z7098 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z586,(R (R Z4774 u36 36) u84 84),Z586,Z586⟩,⟨(R u22 Z1520 22),(R Z5553 u38 38),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2633 113),(R Z6576 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3642,(R Z7397 u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4935 u84 84) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1848,(R (R Z5748 u96 96) u124 124),Z1848,Z1848⟩,⟨(R u49 Z2929 49),Z6781,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3860,Z7657,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4240 u84 84),(R Z7852 u118 118),(R u65 Z116 65)⟩,⟨Z1268,(R Z5118 u38 38),Z1268,Z1268⟩,⟨Z2215,Z6027,Z2215,Z2215⟩,⟨(R u63 Z3235 63),(R (R Z6977 u70 70) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4606 u38 38),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1409,(R (R Z5269 u36 36) u84 84),Z1409,Z1409⟩,⟨(R u49 Z2510 49),(R Z6287 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,(R Z7142 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z647 79),(R Z4836 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5609 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6647 u104 104) u118 118),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3703,(R Z7471 u104 104),Z3703,Z3703⟩⟩,⟨⟨(R Z938 u17 17),(R Z4982 u38 38),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1906,(R Z5774 u36 36),Z1906,Z1906⟩,⟨(R Z2989 u42 42),Z6848,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3974,(R Z7687 u118 118),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z174,(R Z4378 u96 96),Z174,Z174⟩,⟨Z1298,(R Z5147 u96 96),Z1298,Z1298⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6064 u70 70),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3257 127),(R Z6998 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z460,Z4692,Z460,Z460⟩,⟨Z1478,(R (R Z5290 u84 84) u124 124),Z1478,Z1478⟩,⟨(R u113 Z2534 113),(R Z6424 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,(R Z7325 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z726 15),(R Z4873 u38 38),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5660 u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u22 Z2762 22),(R Z6704 u118 118),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3756,Z7578,Z3756,Z3756⟩⟩,⟨⟨(R u18 Z985 18),(R Z5008 u96 96),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1983,(R Z5791 u38 38),Z1983,Z1983⟩,⟨(R u127 Z3057 127),(R (R Z6885 u70 70) u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4054 u84 84),(R (R Z7725 u108 108) u118 118),(R Z4054 u84 84),(R Z4054 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4124 u84 84),(R (R Z7777 u104 104) u108 108),(R u65 Z26 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z5034 u124 124),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2095,(R Z5830 u124 124),Z2095,Z2095⟩,⟨(R u63 Z3136 63),(R (R Z6927 u70 70) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4478 u38 38),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1370,Z5189,Z1370,Z1370⟩,⟨(R u110 Z2382 110),(R Z6120 u74 74),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R (R Z7029 u70 70) u108 108) u118 118),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4745,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1508 22),(R (R Z5533 u38 38) u96 96),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2575 113),(R Z6526 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3615,(R Z7372 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z758,Z4920,Z758,Z758⟩,⟨Z1797,(R (R Z5721 u38 38) u96 96),Z1797,Z1797⟩,⟨Z2871,(R (R Z6741 u74 74) u104 104),Z2871,Z2871⟩,⟨Z3826,Z7637,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4202 u84 84),(R (R (R Z7825 u104 104) u108 108) u118 118),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5064 u38 38) u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z5960 u74 74),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3199,(R Z6962 u70 70),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z340 79),(R Z4560 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1396,(R (R Z5256 u84 84) u124 124),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6244,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3394,(R (R Z7105 u74 74) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z608,(R Z4780 u84 84),Z608,Z608⟩,⟨Z1545,Z5573,Z1545,Z1545⟩,⟨Z2645,(R Z6595 u118 118),Z2645,Z2645⟩,⟨Z3649,(R Z7427 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R Z810 u96 96),(R Z4964 u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5753 u36 36) u38 38),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2943 113),Z6817,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3864,(R Z7665 u118 118),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4250 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1280,(R Z5129 u38 38),Z1280,Z1280⟩,⟨Z2235,(R Z6038 u70 70),Z2235,Z2235⟩,⟨(R u63 Z3242 63),(R Z6982 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4612 u38 38),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1413,(R (R Z5274 u36 36) u84 84),Z1413,Z1413⟩,⟨(R u49 Z2516 49),Z6300,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3460,(R (R Z7150 u74 74) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4857 u96 96) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),(R (R Z5615 u36 36) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6656 u108 108),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3719,(R Z7480 u108 108),Z3719,Z3719⟩⟩,⟨⟨Z960,(R Z4989 u124 124),Z960,Z960⟩,⟨Z1917,(R Z5778 u36 36),Z1917,Z1917⟩,⟨(R u106 Z3001 106),(R Z6858 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨(R Z4006 u96 96),(R Z7700 u108 108),(R Z4006 u96 96),(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨Z182,Z4406,Z182,Z182⟩,⟨Z1304,(R Z5153 u36 36),Z1304,Z1304⟩,⟨(R Z2319 u46 46),(R (R Z6076 u70 70) u104 104),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3261 127),(R (R Z7004 u70 70) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4704 u124 124),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1482,(R Z5302 u84 84),Z1482,Z1482⟩,⟨(R u113 Z2538 113),Z6448,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3536,(R Z7338 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z741 15),Z4890,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5676 u38 38),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2806,(R (R Z6713 u70 70) u74 74),Z2806,Z2806⟩,⟨Z3761,Z7587,Z3761,Z3761⟩⟩,⟨⟨(R u22 Z1025 22),(R (R Z5012 u36 36) u38 38),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2015,(R Z5795 u38 38),Z2015,Z2015⟩,⟨(R Z3068 u124 124),(R (R Z6891 u70 70) u74 74),(R Z3068 u124 124),(R Z3068 u124 124)⟩,⟨Z4070,(R Z7732 u118 118),Z4070,Z4070⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32835 ok32835)
